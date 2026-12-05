import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Integration

/-!
# Gaussian approximation for the bounded triangular arrays of GW §6

Compare each characteristic-function factor to a Gaussian factor with matching variance.
The factors have norm at most one, so the accumulated error is the sum of the local errors.
-/

open scoped BigOperators NNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace GW.LEANFCLT

private theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hai := ha i (Finset.mem_insert_self i s)
    have hbs := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have hbprod : ‖∏ j ∈ s, b j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun j _ => norm_nonneg _) hbs
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      _ = ‖(a i - b i) * (∏ j ∈ s, b j) +
          a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hbprod)
          ((mul_le_of_le_one_left (norm_nonneg _) hai).trans
            (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) hbs)))

private theorem norm_phase_taylor (x b : ℝ) (hx : |x| ≤ b) (hb : b ≤ 1) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
        (1 + (x : ℂ) * Complex.I - (x ^ 2 : ℝ) / 2)‖ ≤
      (Real.exp 1 * b) * x ^ 2 := by
  let z := (x : ℂ) * Complex.I
  have hz : ‖z‖ = |x| := by simp [z, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hpoly : (∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) =
      1 + (x : ℂ) * Complex.I - (x ^ 2 : ℝ) / 2 := by
    norm_num [Finset.sum_range_succ, z, mul_pow, Complex.I_sq, Complex.ofReal_pow]; ring
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
  rw [hpoly, hz] at h
  refine h.trans ?_
  calc
    |x| ^ 3 * Real.exp |x| ≤ |x| ^ 3 * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hx.trans hb)) (by positivity)
    _ = Real.exp 1 * |x| * x ^ 2 := by
      rw [show |x| ^ 3 = |x| * x ^ 2 by rw [← sq_abs x]; ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le) (sq_nonneg _)

private theorem norm_integral_phase_sub_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {b : ℝ}
    (hm : Measurable X) (hmean : ∫ ω, X ω ∂P = 0)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hX : ∀ᵐ ω ∂P, |X ω| ≤ b) :
    ‖(∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂P) -
        Complex.exp (-(∫ ω, X ω ^ 2 ∂P : ℝ) / 2)‖ ≤
      (Real.exp 1 + 1) * b * (∫ ω, X ω ^ 2 ∂P) := by
  let v : ℝ := ∫ ω, X ω ^ 2 ∂P
  have hi : Integrable X P := ⟨hm.aestronglyMeasurable,
    hasFiniteIntegral_of_bounded (by simpa [Real.norm_eq_abs] using hX)⟩
  have hs : Integrable (fun ω => X ω ^ 2) P := by
    refine ⟨(hm.pow_const _).aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := b ^ 2) ?_⟩
    filter_upwards [hX] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (X ω)), ← sq_abs (X ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) hω _
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have hvb : v ≤ b ^ 2 := by
    calc
      v ≤ ∫ _ : Ω, b ^ 2 ∂P := integral_mono_ae hs (integrable_const _) (by
        filter_upwards [hX] with ω hω
        nlinarith [sq_abs (X ω), mul_nonneg (sub_nonneg.mpr hω) (add_nonneg hb (abs_nonneg (X ω)))])
      _ = _ := by simp
  let phase : Ω → ℂ := fun ω => Complex.exp ((X ω : ℂ) * Complex.I)
  let poly : Ω → ℂ := fun ω => 1 + (X ω : ℂ) * Complex.I - (X ω ^ 2 : ℝ) / 2
  have hp : Integrable phase P := ⟨(by fun_prop : Measurable phase).aestronglyMeasurable,
    hasFiniteIntegral_of_bounded (C := 1) (ae_of_all _ fun ω => by
      simp [phase, Complex.norm_exp_ofReal_mul_I])⟩
  have hlinear : Integrable (fun ω => (X ω : ℂ) * Complex.I) P := hi.ofReal.mul_const _
  have hquad : Integrable (fun ω => (X ω ^ 2 : ℝ) / (2 : ℂ)) P :=
    hs.ofReal.div_const _
  have hpoly : Integrable poly P := ((integrable_const _).add hlinear).sub hquad
  have hpoly_int : ∫ ω, poly ω ∂P = 1 - (v : ℂ) / 2 := by
    have hconst : Integrable (fun _ : Ω => (1 : ℂ)) P := integrable_const _
    dsimp only [poly]
    rw [integral_sub (f := fun ω => 1 + (X ω : ℂ) * Complex.I)
      (hconst.add hlinear) hquad,
      integral_add hconst hlinear, integral_mul_const, integral_div,
      integral_complex_ofReal, integral_complex_ofReal, hmean]
    simp [v]
  have hfirst : ‖(∫ ω, phase ω ∂P) - (1 - (v : ℂ) / 2)‖ ≤ Real.exp 1 * b * v := by
    rw [← hpoly_int, ← integral_sub hp hpoly, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hs.const_mul _)
    filter_upwards [hX] with ω hω
    exact norm_phase_taylor (X ω) b hω hb₁
  have hvhalf : ‖(-(v : ℂ) / 2)‖ ≤ 1 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
    norm_num
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hb₁)]
  have hsecond : ‖(1 - (v : ℂ) / 2) - Complex.exp (-(v : ℂ) / 2)‖ ≤ b * v := by
    have h := Complex.norm_exp_sub_one_sub_id_le hvhalf
    have heq : (1 - (v : ℂ) / 2) - Complex.exp (-(v : ℂ) / 2) =
        -(Complex.exp (-(v : ℂ) / 2) - 1 - (-(v : ℂ) / 2)) := by ring
    rw [heq, norm_neg]
    refine h.trans ?_
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
    norm_num
    have h₁ : v ≤ b := hvb.trans (by nlinarith [mul_nonneg hb (sub_nonneg.mpr hb₁)])
    nlinarith [mul_nonneg hv (sub_nonneg.mpr h₁)]
  change ‖(∫ ω, phase ω ∂P) - Complex.exp (-(v : ℂ) / 2)‖ ≤ _
  calc
    _ = ‖((∫ ω, phase ω ∂P) - (1 - (v : ℂ) / 2)) +
        ((1 - (v : ℂ) / 2) - Complex.exp (-(v : ℂ) / 2))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))

private theorem integral_complex_mul_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℂ} (hind : IndepFun f g P)
    (hf : Integrable f P) (hg : Integrable g P) :
    (∫ ω, f ω * g ω ∂P) = (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P := by
  have hrr : IndepFun (fun ω => (f ω).re) (fun ω => (g ω).re) P :=
    hind.comp Complex.continuous_re.measurable Complex.continuous_re.measurable
  have hri : IndepFun (fun ω => (f ω).re) (fun ω => (g ω).im) P :=
    hind.comp Complex.continuous_re.measurable Complex.continuous_im.measurable
  have hir : IndepFun (fun ω => (f ω).im) (fun ω => (g ω).re) P :=
    hind.comp Complex.continuous_im.measurable Complex.continuous_re.measurable
  have hii : IndepFun (fun ω => (f ω).im) (fun ω => (g ω).im) P :=
    hind.comp Complex.continuous_im.measurable Complex.continuous_im.measurable
  have hrr_int : Integrable (fun ω => (f ω).re * (g ω).re) P :=
    hrr.integrable_mul hf.re hg.re
  have hri_int : Integrable (fun ω => (f ω).re * (g ω).im) P :=
    hri.integrable_mul hf.re hg.im
  have hir_int : Integrable (fun ω => (f ω).im * (g ω).re) P :=
    hir.integrable_mul hf.im hg.re
  have hii_int : Integrable (fun ω => (f ω).im * (g ω).im) P :=
    hii.integrable_mul hf.im hg.im
  have hfg : Integrable (fun ω => f ω * g ω) P := hind.integrable_mul hf hg
  have re_int (F : Ω → ℂ) (hF : Integrable F P) :
      (∫ ω, F ω ∂P).re = ∫ ω, (F ω).re ∂P := (integral_re hF).symm
  have im_int (F : Ω → ℂ) (hF : Integrable F P) :
      (∫ ω, F ω ∂P).im = ∫ ω, (F ω).im ∂P := (integral_im hF).symm
  apply Complex.ext
  · simp only [re_int _ hfg, Complex.mul_re, re_int _ hf, re_int _ hg,
      im_int _ hf, im_int _ hg]
    rw [integral_sub hrr_int hii_int,
      hrr.integral_mul' hf.re.aestronglyMeasurable hg.re.aestronglyMeasurable,
      hii.integral_mul' hf.im.aestronglyMeasurable hg.im.aestronglyMeasurable]
  · simp only [im_int _ hfg, Complex.mul_im, re_int _ hf, re_int _ hg,
      im_int _ hf, im_int _ hg]
    rw [integral_add hri_int hir_int,
      hri.integral_mul' hf.re.aestronglyMeasurable hg.im.aestronglyMeasurable,
      hir.integral_mul' hf.im.aestronglyMeasurable hg.re.aestronglyMeasurable]

private theorem integral_phase_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P) :
    (∫ ω, Complex.exp (((∑ i ∈ s, X i ω : ℝ) : ℂ) * Complex.I) ∂P) =
      ∏ i ∈ s, ∫ ω, Complex.exp ((X i ω : ℂ) * Complex.I) ∂P := by
  let φ : ℝ → ℂ := fun x => Complex.exp ((x : ℂ) * Complex.I)
  have hφ : Measurable φ := by fun_prop
  let Y : ι → Ω → ℂ := fun i => φ ∘ X i
  have hY : ∀ i, Measurable (Y i) := fun i => hφ.comp (hm i)
  have hYi : iIndepFun Y P := hind.comp (fun _ => φ) (fun _ => hφ)
  have hnorm (i : ι) (ω : Ω) : ‖Y i ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hint (i : ι) : Integrable (Y i) P := ⟨(hY i).aestronglyMeasurable,
    hasFiniteIntegral_of_bounded (C := 1) (ae_of_all _ fun ω => (hnorm i ω).le)⟩
  have hprod (s : Finset ι) :
      (∫ ω, (∏ i ∈ s, Y i) ω ∂P) = ∏ i ∈ s, ∫ ω, Y i ω ∂P := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hp : Measurable (∏ j ∈ s, Y j) := by
        simpa only [← Finset.prod_apply] using s.measurable_prod (fun j _ => hY j)
      have hind_prod : IndepFun (Y i) (∏ j ∈ s, Y j) P :=
        (hYi.indepFun_finset_prod_of_not_mem hY hi).symm
      have hp_int : Integrable (∏ j ∈ s, Y j) P := ⟨hp.aestronglyMeasurable,
        hasFiniteIntegral_of_bounded (C := 1) (ae_of_all _ fun ω => by
          rw [Finset.prod_apply, norm_prod]
          simp only [hnorm, Finset.prod_const_one, le_refl])⟩
      calc
        _ = (∫ ω, Y i ω ∂P) * (∫ ω, (∏ j ∈ s, Y j) ω ∂P) :=
          integral_complex_mul_of_indep hind_prod (hint i) hp_int
        _ = _ := by rw [ih]
  simp_rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simpa only [Finset.prod_apply] using hprod s

/-- A row of independent centered bounded variables can be compared with independent
Gaussian variables having the same individual variances. -/
theorem norm_charFun_row_sub_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ} {b : ℝ}
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hX : ∀ i ∈ s, ∀ᵐ ω ∂P, |X i ω| ≤ b) :
    ‖charFun (P.map (fun ω => ∑ i ∈ s, X i ω)) 1 -
        Complex.exp (-((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P : ℝ) : ℂ) / 2)‖ ≤
      (Real.exp 1 + 1) * b * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P := by
  let v : ι → ℝ := fun i => ∫ ω, X i ω ^ 2 ∂P
  let a : ι → ℂ := fun i => ∫ ω, Complex.exp ((X i ω : ℂ) * Complex.I) ∂P
  let g : ι → ℂ := fun i => Complex.exp (-(v i : ℂ) / 2)
  have hphase (t : ℝ) : Continuous (fun x : ℝ => Complex.exp ((t : ℂ) * x * Complex.I)) :=
    by fun_prop
  rw [charFun_apply_real, integral_map (Finset.measurable_sum _ fun i _ => hm i).aemeasurable
    (hphase 1).aestronglyMeasurable]
  simp only [Complex.ofReal_one, one_mul]
  rw [integral_phase_sum s hm hind, Complex.ofReal_sum, ← Finset.sum_neg_distrib,
    Finset.sum_div, Complex.exp_sum]
  change ‖(∏ i ∈ s, a i) - ∏ i ∈ s, g i‖ ≤ _
  have ha (i : ι) : ‖a i‖ ≤ 1 := by
    calc
      _ ≤ ∫ ω, ‖Complex.exp ((X i ω : ℂ) * Complex.I)‖ ∂P := norm_integral_le_integral_norm _
      _ = _ := by simp [Complex.norm_exp_ofReal_mul_I]
  have hg (i : ι) : ‖g i‖ ≤ 1 := by
    have hv : 0 ≤ v i := integral_nonneg fun _ => sq_nonneg _
    change ‖Complex.exp (-(v i : ℂ) / 2)‖ ≤ 1
    rw [← Complex.ofReal_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      Complex.norm_exp_ofReal, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) (by norm_num)
  refine (norm_prod_sub_prod_le s a g (fun i _ => ha i) (fun i _ => hg i)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    norm_integral_phase_sub_gaussian (hm i) (hmean i hi) hb hb₁ (hX i hi)

/-- Pointwise characteristic-function convergence for the bounded infinitesimal arrays
used in §6. The observation space and the row size may both depend on the row. -/
theorem tendsto_charFun_bounded_array {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} (X : ∀ n, Fin (k n) → Ω n → ℝ)
    (hm : ∀ n i, Measurable (X n i)) (hind : ∀ n, iIndepFun (X n) (P n))
    (hmean : ∀ n i, ∫ ω, X n i ω ∂P n = 0)
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hb₀ : Tendsto b atTop (𝓝 0))
    (hX : ∀ n i, ∀ᵐ ω ∂P n, |X n i ω| ≤ b n)
    (v : ℝ≥0) (hv : Tendsto (fun n => ∑ i, ∫ ω, X n i ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (t : ℝ) :
    Tendsto (fun n => charFun ((P n).map (fun ω => ∑ i, X n i ω)) t)
      atTop (𝓝 (charFun (gaussianReal 0 v) t)) := by
  let Y : ∀ n, Fin (k n) → Ω n → ℝ := fun n i ω => t * X n i ω
  let V : ℕ → ℝ := fun n => ∑ i, ∫ ω, X n i ω ^ 2 ∂P n
  let c : ℕ → ℝ := fun n => |t| * b n
  have hc : Tendsto c atTop (𝓝 0) := by simpa [c] using hb₀.const_mul |t|
  have hmY (n : ℕ) (i : Fin (k n)) : Measurable (Y n i) := measurable_const.mul (hm n i)
  have hiY (n : ℕ) : iIndepFun (Y n) (P n) :=
    (hind n).comp (fun _ x => t * x) (fun _ => by fun_prop)
  have hmeanY (n : ℕ) (i : Fin (k n)) : ∫ ω, Y n i ω ∂P n = 0 := by
    simp [Y, integral_const_mul, hmean]
  have hvar (n : ℕ) : (∑ i, ∫ ω, Y n i ω ^ 2 ∂P n) = t ^ 2 * V n := by
    simp [Y, V, mul_pow, integral_const_mul, Finset.mul_sum]
  have hcompare (n : ℕ) :
      charFun ((P n).map (fun ω => ∑ i, Y n i ω)) 1 =
        charFun ((P n).map (fun ω => ∑ i, X n i ω)) t := by
    have hphase (u : ℝ) : Continuous (fun x : ℝ => Complex.exp ((u : ℂ) * x * Complex.I)) :=
      by fun_prop
    rw [charFun_apply_real, charFun_apply_real,
      integral_map (Finset.measurable_sum _ fun i _ => hmY n i).aemeasurable
        (hphase 1).aestronglyMeasurable,
      integral_map (Finset.measurable_sum _ fun i _ => hm n i).aemeasurable
        (hphase t).aestronglyMeasurable]
    simp [Y, Finset.mul_sum]
  have hGaussian :
      Tendsto (fun n => Complex.exp (-((t ^ 2 * V n : ℝ) : ℂ) / 2)) atTop
        (𝓝 (charFun (gaussianReal 0 v) t)) := by
    have heq : charFun (gaussianReal 0 v) t = Complex.exp (-((t ^ 2 * (v : ℝ) : ℝ) : ℂ) / 2) := by
      rw [charFun_gaussianReal]
      push_cast
      congr 1
      ring
    rw [heq]
    have hcont : Continuous (fun z : ℝ => Complex.exp (-((t ^ 2 * z : ℝ) : ℂ) / 2)) := by
      fun_prop
    exact hcont.continuousAt.tendsto.comp hv
  have hdist : Tendsto (fun n => ‖charFun ((P n).map (fun ω => ∑ i, X n i ω)) t -
        Complex.exp (-((t ^ 2 * V n : ℝ) : ℂ) / 2)‖) atTop (𝓝 0) := by
    have hbound : Tendsto (fun n => (Real.exp 1 + 1) * c n * (t ^ 2 * V n)) atTop (𝓝 0) := by
      simpa using (hc.const_mul (Real.exp 1 + 1)).mul (hv.const_mul (t ^ 2))
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hbound
    filter_upwards [(tendsto_order.1 hc).2 (1 : ℝ) (by norm_num)] with n hn
    have he := norm_charFun_row_sub_gaussian Finset.univ (hmY n) (hiY n)
      (fun i _ => hmeanY n i) (mul_nonneg (abs_nonneg t) (hb n)) hn.le
      (fun i _ => (hX n i).mono fun ω hω => by
        exact (abs_mul t (X n i ω)).le.trans (mul_le_mul_of_nonneg_left hω (abs_nonneg t)))
    rwa [hcompare, hvar] at he
  have herr : Tendsto (fun n => charFun ((P n).map (fun ω => ∑ i, X n i ω)) t -
        Complex.exp (-((t ^ 2 * V n : ℝ) : ℂ) / 2)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hdist
  simpa using herr.add hGaussian

/-- Joint characteristic-function convergence for finitely many centered increments.
The coordinates of a subject may be dependent. The covariance of the whole row
converges to the diagonal matrix with entries `v`. -/
theorem tendsto_charFun_increment_array {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {d : ℕ} (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} (X : ∀ n, Fin (k n) → Ω n → Fin d → ℝ)
    (hm : ∀ n i, Measurable (X n i)) (hind : ∀ n, iIndepFun (X n) (P n))
    (hmean : ∀ n i j, ∫ ω, X n i ω j ∂P n = 0)
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hb₀ : Tendsto b atTop (𝓝 0))
    (hX : ∀ n i j, ∀ᵐ ω ∂P n, |X n i ω j| ≤ b n)
    (v : Fin d → ℝ≥0)
    (hcov : ∀ j l, Tendsto (fun n => ∑ i, ∫ ω, X n i ω j * X n i ω l ∂P n)
      atTop (𝓝 (if j = l then (v j : ℝ) else 0)))
    (t : Fin d → ℝ) :
    Tendsto (fun n => charFun ((P n).map (fun ω => ∑ i, ∑ j, t j * X n i ω j)) 1)
      atTop (𝓝 (∏ j, charFun (gaussianReal 0 (v j)) (t j))) := by
  let φ : (Fin d → ℝ) → ℝ := fun x => ∑ j, t j * x j
  let Z : ∀ n, Fin (k n) → Ω n → ℝ := fun n i => φ ∘ X n i
  let C : ℝ := ∑ j, |t j|
  let V : ℝ≥0 := ∑ j, ⟨(t j) ^ 2, sq_nonneg _⟩ * v j
  have hφ : Measurable φ := Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (measurable_pi_apply j)
  have hcoord (n : ℕ) (i : Fin (k n)) (j : Fin d) :
      Measurable (fun ω => X n i ω j) := (measurable_pi_apply j).comp (hm n i)
  have hInt (n : ℕ) (i : Fin (k n)) (j : Fin d) : Integrable (fun ω => X n i ω j) (P n) :=
    ⟨(hcoord n i j).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (by simpa only [Real.norm_eq_abs] using hX n i j)⟩
  have hprod (n : ℕ) (i : Fin (k n)) (j l : Fin d) :
      Integrable (fun ω => X n i ω j * X n i ω l) (P n) := by
    refine ⟨((hcoord n i j).mul (hcoord n i l)).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (C := b n * b n) ?_⟩
    filter_upwards [hX n i j, hX n i l] with ω hj hl
    simpa only [Real.norm_eq_abs, abs_mul] using
      mul_le_mul hj hl (abs_nonneg (X n i ω l)) (hb n)
  have hZmean (n : ℕ) (i : Fin (k n)) : ∫ ω, Z n i ω ∂P n = 0 := by
    change (∫ ω, ∑ j, t j * X n i ω j ∂P n) = 0
    rw [integral_finset_sum _ fun j _ => (hInt n i j).const_mul _]
    simp [integral_const_mul, hmean]
  have hZbound (n : ℕ) (i : Fin (k n)) : ∀ᵐ ω ∂P n, |Z n i ω| ≤ C * b n := by
    filter_upwards [ae_all_iff.2 (hX n i)] with ω hω
    change |∑ j, t j * X n i ω j| ≤ (∑ j, |t j|) * b n
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hω j) (abs_nonneg _))
  have hsquare (n : ℕ) (i : Fin (k n)) :
      (∫ ω, Z n i ω ^ 2 ∂P n) =
        ∑ j, ∑ l, (t j * t l) * ∫ ω, X n i ω j * X n i ω l ∂P n := by
    have hexpand (ω : Ω n) :
        Z n i ω ^ 2 = ∑ j, ∑ l, (t j * t l) * (X n i ω j * X n i ω l) := by
      change (∑ j, t j * X n i ω j) ^ 2 = _
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hexpand]
    rw [integral_finset_sum _ fun j _ =>
      integrable_finset_sum _ fun l _ => (hprod n i j l).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by
      rw [integral_finset_sum _ fun l _ => (hprod n i j l).const_mul _]
      simp only [integral_const_mul]
  have hZvar :
      Tendsto (fun n => ∑ i, ∫ ω, Z n i ω ^ 2 ∂P n) atTop (𝓝 (V : ℝ)) := by
    have hreorder (n : ℕ) :
        (∑ i, ∫ ω, Z n i ω ^ 2 ∂P n) =
          ∑ j, ∑ l, (t j * t l) * ∑ i, ∫ ω, X n i ω j * X n i ω l ∂P n := by
      simp_rw [hsquare]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    simp_rw [hreorder]
    have hv :
        (∑ j, ∑ l, (t j * t l) * (if j = l then (v j : ℝ) else 0)) = (V : ℝ) := by
      simp [V, mul_ite, pow_two]
    rw [← hv]
    exact tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun l _ =>
      (hcov j l).const_mul (t j * t l)
  have hlimit := tendsto_charFun_bounded_array P Z
    (fun n i => hφ.comp (hm n i)) (fun n => (hind n).comp (fun _ => φ) (fun _ => hφ))
    hZmean (fun n => mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg (t j)) (hb n))
    (by simpa only [mul_zero] using hb₀.const_mul C) hZbound V hZvar 1
  have hGauss : charFun (gaussianReal 0 V) 1 = ∏ j, charFun (gaussianReal 0 (v j)) (t j) := by
    simp only [charFun_gaussianReal, NNReal.coe_zero, Complex.ofReal_zero, mul_zero,
      zero_mul, zero_sub, Complex.ofReal_one, one_pow, mul_one, V, NNReal.coe_sum,
      NNReal.coe_mul, NNReal.coe_mk, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [Finset.sum_div, ← Finset.sum_neg_distrib, Complex.exp_sum]
    exact Finset.prod_congr rfl fun j _ => by congr 1; ring
  rw [hGauss] at hlimit
  exact hlimit

/-- Removing the mean subtracts exactly the product of the two first moments
from a subject's contribution to the increment covariance matrix. -/
theorem integral_centered_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P)
    (hfg : Integrable (fun ω => f ω * g ω) P) :
    (∫ ω, (f ω - ∫ x, f x ∂P) * (g ω - ∫ x, g x ∂P) ∂P) =
      (∫ ω, f ω * g ω ∂P) - (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) := by
  let a := ∫ x, f x ∂P
  let b := ∫ x, g x ∂P
  have hfb : Integrable (fun ω => f ω * b) P := hf.mul_const b
  have hag : Integrable (fun ω => a * g ω) P := hg.const_mul a
  have hab : Integrable (fun _ : Ω => a * b) P := integrable_const _
  have h₁ : Integrable (fun ω => f ω * g ω - f ω * b) P := hfg.sub hfb
  have h₂ : Integrable (fun ω => f ω * g ω - f ω * b - a * g ω) P := h₁.sub hag
  change (∫ ω, (f ω - a) * (g ω - b) ∂P) = _ - a * b
  simp_rw [show ∀ ω, (f ω - a) * (g ω - b) =
    f ω * g ω - f ω * b - a * g ω + a * b from fun ω => by ring]
  rw [integral_add h₂ hab, integral_sub h₁ hag, integral_sub hfg hfb,
    integral_mul_const, integral_const_mul, integral_const]
  simp [a, b]

/-- Fourier limit for the one-mark-per-subject structure in §6. The inputs
are the uncentered second moments and a vanishing row sum of products of
means. The conclusion describes the joint Fourier transform of the centered
increment vector at every frequency. -/
theorem tendsto_charFun_exclusive_mark_array {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {d : ℕ} (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} (Y : ∀ n, Fin (k n) → Ω n → Fin d → ℝ)
    (hm : ∀ n i, Measurable (Y n i)) (hind : ∀ n, iIndepFun (Y n) (P n))
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hb₀ : Tendsto b atTop (𝓝 0))
    (hY : ∀ n i j, ∀ᵐ ω ∂P n, |Y n i ω j| ≤ b n)
    (hexclusive : ∀ n i j l, j ≠ l → ∀ᵐ ω ∂P n, Y n i ω j * Y n i ω l = 0)
    (v : Fin d → ℝ≥0)
    (hvar : ∀ j, Tendsto (fun n => ∑ i, ∫ ω, (Y n i ω j) ^ 2 ∂P n)
      atTop (𝓝 (v j : ℝ)))
    (hmeancov : ∀ j l, Tendsto (fun n => ∑ i,
      (∫ ω, Y n i ω j ∂P n) * (∫ ω, Y n i ω l ∂P n)) atTop (𝓝 0))
    (t : Fin d → ℝ) :
    Tendsto (fun n => charFun ((P n).map (fun ω =>
      ∑ i, ∑ j, t j * (Y n i ω j - ∫ x, Y n i x j ∂P n))) 1)
      atTop (𝓝 (∏ j, charFun (gaussianReal 0 (v j)) (t j))) := by
  let m : ∀ n, Fin (k n) → Fin d → ℝ := fun n i j => ∫ ω, Y n i ω j ∂P n
  let center (n : ℕ) (i : Fin (k n)) (y : Fin d → ℝ) : Fin d → ℝ :=
    fun j => y j - m n i j
  let X : ∀ n, Fin (k n) → Ω n → Fin d → ℝ := fun n i => center n i ∘ Y n i
  have hmcenter (n : ℕ) (i : Fin (k n)) : Measurable (center n i) :=
    measurable_pi_lambda _ fun j => (measurable_pi_apply j).sub measurable_const
  have hcoord (n : ℕ) (i : Fin (k n)) (j : Fin d) :
      Measurable (fun ω => Y n i ω j) := (measurable_pi_apply j).comp (hm n i)
  have hInt (n : ℕ) (i : Fin (k n)) (j : Fin d) : Integrable (fun ω => Y n i ω j) (P n) :=
    ⟨(hcoord n i j).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (by simpa only [Real.norm_eq_abs] using hY n i j)⟩
  have hmabs (n : ℕ) (i : Fin (k n)) (j : Fin d) : |m n i j| ≤ b n := by
    change |∫ ω, Y n i ω j ∂P n| ≤ b n
    rw [← Real.norm_eq_abs]
    have h : ∀ᵐ ω ∂P n, ‖Y n i ω j‖ ≤ b n := by
      simpa only [Real.norm_eq_abs] using hY n i j
    simpa using norm_integral_le_of_norm_le (integrable_const (b n)) h
  have hmean (n : ℕ) (i : Fin (k n)) (j : Fin d) : ∫ ω, X n i ω j ∂P n = 0 := by
    change (∫ ω, Y n i ω j - m n i j ∂P n) = 0
    rw [integral_sub (hInt n i j) (integrable_const (m n i j))]
    simp [m]
  have hX (n : ℕ) (i : Fin (k n)) (j : Fin d) : ∀ᵐ ω ∂P n, |X n i ω j| ≤ 2 * b n := by
    filter_upwards [hY n i j] with ω hω
    change |Y n i ω j - m n i j| ≤ 2 * b n
    exact (abs_sub _ _).trans (by linarith [hmabs n i j])
  have hraw (j l : Fin d) :
      Tendsto (fun n => ∑ i, ∫ ω, Y n i ω j * Y n i ω l ∂P n)
        atTop (𝓝 (if j = l then (v j : ℝ) else 0)) := by
    by_cases heq : j = l
    · subst l
      simpa only [if_pos rfl, pow_two] using hvar j
    · have hzero (n : ℕ) (i : Fin (k n)) :
          ∫ ω, Y n i ω j * Y n i ω l ∂P n = 0 := by
        rw [integral_congr_ae (hexclusive n i j l heq)]
        simp
      simpa only [if_neg heq, hzero, Finset.sum_const_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hcov (j l : Fin d) :
      Tendsto (fun n => ∑ i, ∫ ω, X n i ω j * X n i ω l ∂P n)
        atTop (𝓝 (if j = l then (v j : ℝ) else 0)) := by
    have hexp (n : ℕ) (i : Fin (k n)) :
        (∫ ω, X n i ω j * X n i ω l ∂P n) =
          (∫ ω, Y n i ω j * Y n i ω l ∂P n) - m n i j * m n i l := by
      apply integral_centered_mul (hInt n i j) (hInt n i l)
      refine ⟨((hcoord n i j).mul (hcoord n i l)).aestronglyMeasurable,
        hasFiniteIntegral_of_bounded (C := b n * b n) ?_⟩
      filter_upwards [hY n i j, hY n i l] with ω hj hl
      simpa only [Real.norm_eq_abs, abs_mul] using mul_le_mul hj hl (abs_nonneg _) (hb n)
    simp_rw [hexp, Finset.sum_sub_distrib]
    simpa only [m, sub_zero] using (hraw j l).sub (hmeancov j l)
  exact tendsto_charFun_increment_array P X
    (fun n i => (hmcenter n i).comp (hm n i)) (fun n => (hind n).comp (center n) (hmcenter n))
    hmean (fun n => mul_nonneg (by norm_num) (hb n))
    (by simpa only [mul_zero] using hb₀.const_mul 2) hX v hcov t

#print axioms norm_charFun_row_sub_gaussian
#print axioms tendsto_charFun_bounded_array
#print axioms tendsto_charFun_increment_array
#print axioms integral_centered_mul
#print axioms tendsto_charFun_exclusive_mark_array

end GW.LEANFCLT
