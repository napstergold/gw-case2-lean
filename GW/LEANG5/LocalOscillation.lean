import GW.LEANG5.Chernoff
import Mathlib.Probability.BorelCantelli

/-! A sparse grid gives local oscillation without a reflection principle or a Brownian LIL. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace GW.LEANG5

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def radius : ℕ → ℝ
  | 0 => 1
  | n + 1 => radius n / (4 * ((n : ℝ) + 1)^2)

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  induction n with
  | zero => norm_num [radius]
  | succ n ih => exact div_pos ih (by positivity)

private theorem radius_step (n : ℕ) : radius (n + 1) ≤ radius n / 4 := by
  rw [radius]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact div_le_div_of_nonneg_left (radius_pos n).le (by norm_num) (by nlinarith)

private theorem radius_tendsto : Tendsto radius atTop (𝓝 0) := by
  have h (n : ℕ) : radius n ≤ (1 / 4 : ℝ)^n := by
    induction n with
    | zero => simp [radius]
    | succ n ih =>
      calc
        radius (n + 1) ≤ radius n / 4 := radius_step n
        _ ≤ (1 / 4 : ℝ)^n / 4 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = (1 / 4 : ℝ)^(n + 1) := by rw [pow_succ, div_eq_mul_inv, one_div]
  exact squeeze_zero (fun n => (radius_pos n).le) h
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

omit [IsProbabilityMeasure P] in
private theorem standardize {X : Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (h : P.map X = gaussianReal 0 (Real.toNNReal v)) :
    P.map (fun ω => (Real.sqrt v)⁻¹ * X ω) = gaussianReal 0 1 := by
  let c : ℝ≥0 := ⟨(Real.sqrt v)⁻¹ ^ 2, sq_nonneg _⟩
  have hvar : c * Real.toNNReal v = 1 := by
    apply NNReal.eq
    simp only [c, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal v hv.le, NNReal.coe_one]
    rw [inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  have hXm : AEMeasurable X P := aemeasurable_of_map_neZero (by rw [h]; infer_instance)
  have hm : Measurable (fun y : ℝ => (Real.sqrt v)⁻¹ * y) := measurable_id.const_mul _
  rw [show (fun ω => (Real.sqrt v)⁻¹ * X ω) = (fun y => (Real.sqrt v)⁻¹ * y) ∘ X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hXm, h,
    gaussianReal_map_const_mul, mul_zero]
  exact congrArg (gaussianReal 0) hvar

private theorem normal_upper_tail {X : Ω → ℝ} (hX : P.map X = gaussianReal 0 1) (n : ℕ) :
    P {ω | (n : ℝ) + 1 ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  have hint : Integrable (fun ω => Real.exp (1 * X ω)) P := by
    by_contra hn
    have h := mgf_gaussianReal hX 1
    unfold mgf at h
    rw [integral_undef hn] at h
    exact (Real.exp_pos _).ne' h.symm
  have h := measure_ge_le_exp_cgf ((n : ℝ) + 1) (show (0 : ℝ) ≤ 1 by norm_num) hint
  rw [cgf_gaussianReal hX] at h
  have hr : P.real {ω | (n : ℝ) + 1 ≤ X ω} ≤ Real.exp (-(n : ℝ)) :=
    h.trans (Real.exp_le_exp.mpr (by norm_num; linarith))
  simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)] using
    ENNReal.ofReal_le_ofReal hr

private theorem normal_lower_crossings {X : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (hl : ∀ n, P.map (X n) = gaussianReal 0 1) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, X n ω < -2 := by
  let E (n : ℕ) : Set Ω := X n ⁻¹' Iio (-2)
  have he (n : ℕ) : MeasurableSet (E n) := hm n measurableSet_Iio
  have hiE : iIndepSet E P := by
    apply (iIndepSet_iff_meas_biInter he).mpr
    intro S
    exact hi.measure_inter_preimage_eq_mul S (fun _ _ => measurableSet_Iio)
  have hmass (n : ℕ) : P (E n) = gaussianReal 0 1 (Iio (-2)) := by
    rw [← hl n, Measure.map_apply (hm n) measurableSet_Iio]
  have hpos : gaussianReal 0 1 (Iio (-2)) ≠ 0 := by
    intro h
    have hv := gaussianReal_absolutelyContinuous' (0 : ℝ) (v := 1) one_ne_zero h
    have hz := (measure_mono (Ioo_subset_Iio_self (a := (-3 : ℝ)) (b := -2))).trans_eq hv
    rw [Real.volume_Ioo] at hz
    exact (not_le_of_gt (ENNReal.ofReal_pos.2 (by norm_num))) hz
  have hsum : (∑' n, P (E n)) = ∞ := by
    simp_rw [hmass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
  have h : limsup E atTop ∈ ae P :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup he)).2
      (measure_limsup_eq_one he hiE hsum)
  refine mem_of_superset h fun ω hω => ?_
  change ∃ᶠ n in atTop, ω ∈ E n
  exact mem_limsup_iff_frequently_mem.mp hω

/-- At any fixed time, there is almost surely a left excursion beating any
prescribed linear slope, in every neighborhood. -/
theorem left_excursion {W : ℝ → Ω → ℝ} (hm : ∀ t, Measurable (W t))
    (hi : LEANBM2.IndependentIncrements W P)
    (hl : ∀ a b : ℝ, a ≤ b →
      P.map (fun ω => W b ω - W a ω) = gaussianReal 0 (Real.toNNReal (b - a)))
    (x K : ℝ) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ h ∈ Ioo 0 ε, W x ω + K * h < W (x - h) ω := by
  let t (n : ℕ) := x - radius n
  let d (n : ℕ) := t (n + 1) - t n
  have hmono : Monotone t := by
    apply monotone_nat_of_le_succ
    intro n
    dsimp [t]
    linarith [radius_step n, radius_pos n]
  have hd (n : ℕ) : 0 < d n := by
    dsimp [d, t]
    linarith [radius_step n, radius_pos n]
  let D (n : ℕ) (ω : Ω) := (Real.sqrt (d n))⁻¹ * (W (t (n + 1)) ω - W (t n) ω)
  let R (n : ℕ) (ω : Ω) := (Real.sqrt (radius (n + 1)))⁻¹ * (W x ω - W (t (n + 1)) ω)
  have hD := normal_lower_crossings (X := D)
    (fun n => ((hm _).sub (hm _)).const_mul _)
    ((hi t hmono).comp (fun n (y : ℝ) => (Real.sqrt (d n))⁻¹ * y)
      (fun _ => measurable_id.const_mul _))
    (fun n => standardize (hd n) (hl _ _ (hmono n.le_succ)))
  have hR (n : ℕ) : P.map (R n) = gaussianReal 0 1 := by
    apply standardize (radius_pos _)
    have ht : t (n + 1) ≤ x := by dsimp [t]; linarith [radius_pos (n + 1)]
    simpa only [t, sub_sub_cancel] using hl _ _ ht
  have hbound : (∑' n : ℕ, P {ω | (n : ℝ) + 1 ≤ R n ω}) ≠ ∞ := by
    let f (n : ℕ) : ℝ≥0 := ⟨Real.exp (-(n : ℝ)), (Real.exp_pos _).le⟩
    apply ne_top_of_le_ne_top (b := ∑' n, (f n : ℝ≥0∞))
    · exact ENNReal.tsum_coe_ne_top_iff_summable.mpr
        (NNReal.summable_coe.mp Real.summable_exp_neg_nat)
    · exact ENNReal.tsum_le_tsum fun n => by
        exact (normal_upper_tail (hR n) n).trans_eq
          (ENNReal.ofReal_eq_coe_nnreal (f n).coe_nonneg)
  have hR' : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, R n ω < (n : ℝ) + 1 := by
    simpa only [mem_setOf_eq, not_le] using ae_eventually_not_mem hbound
  filter_upwards [hD, hR'] with ω hωD hωR
  intro ε hε
  have hsmall : ∀ᶠ n in atTop, radius n < ε := radius_tendsto.eventually (gt_mem_nhds hε)
  have hsqrt : Tendsto (fun n => Real.sqrt (radius n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp radius_tendsto
  have hlin : ∀ᶠ n in atTop, K * Real.sqrt (radius n) < 1 := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hsqrt).eventually
      (gt_mem_nhds (show K * 0 < 1 by norm_num))
  obtain ⟨n, hnD, hnR, hnsmall, hnlin⟩ := (hωD.and_eventually (hωR.and (hsmall.and hlin))).exists
  have ha : 0 < Real.sqrt (radius n) := Real.sqrt_pos.2 (radius_pos n)
  have hb : 0 < Real.sqrt (d n) := Real.sqrt_pos.2 (hd n)
  have hgap : Real.sqrt (radius n) ≤ Real.sqrt (d n) + Real.sqrt (d n) -
      Real.sqrt (radius n) / 2 := by
    have h : (3 / 4 : ℝ) * radius n ≤ d n := by dsimp [d, t]; linarith [radius_step n]
    have hs := Real.sq_sqrt (hd n).le
    have hr := Real.sq_sqrt (radius_pos n).le
    have hcmp : 3 / 4 * Real.sqrt (radius n) ≤ Real.sqrt (d n) := by
      apply (sq_le_sq₀ (by positivity) hb.le).mp
      rw [mul_pow, hs, hr]
      nlinarith [radius_pos n]
    linarith
  have hrat : 0 < (n : ℝ) + 1 := by positivity
  have hroot : ((n : ℝ) + 1) * Real.sqrt (radius (n + 1)) = Real.sqrt (radius n) / 2 := by
    rw [radius, Real.sqrt_div (radius_pos n).le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      Real.sqrt_sq hrat.le, show Real.sqrt (4 : ℝ) = 2 by convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) using 1; norm_num]
    field_simp
    ring
  have hnD' : W (t (n + 1)) ω - W (t n) ω < -2 * Real.sqrt (d n) := by
    exact (div_lt_iff₀ hb).1 (by simpa [D, div_eq_inv_mul] using hnD)
  have hnR' : W x ω - W (t (n + 1)) ω < Real.sqrt (radius n) / 2 := by
    rw [← hroot]
    exact (div_lt_iff₀ (Real.sqrt_pos.2 (radius_pos (n + 1)))).1
      (by simpa [R, div_eq_inv_mul] using hnR)
  have hnlin' : K * radius n < Real.sqrt (radius n) := by
    have h := mul_lt_mul_of_pos_right hnlin ha
    rw [mul_assoc, ← pow_two, Real.sq_sqrt (radius_pos n).le, one_mul] at h
    exact h
  exact ⟨radius n, ⟨radius_pos n, hnsmall⟩, by dsimp [t] at hnD'; linarith⟩

/-- A fixed point with space to its left cannot maximize Brownian motion plus
a quadratic tilt on the interval. -/
theorem quadratic_not_max_at {W : ℝ → Ω → ℝ}
    (hm : ∀ t, Measurable (W t)) (hi : LEANBM2.IndependentIncrements W P)
    (hl : ∀ a b : ℝ, a ≤ b →
      P.map (fun ω => W b ω - W a ω) = gaussianReal 0 (Real.toNNReal (b - a)))
    {u x a b c : ℝ} (hux : u < x) (hc : 0 < c) :
    ∀ᵐ ω ∂P, ∃ y ∈ Ioo u x,
      c * W x ω + a * x ^ 2 + b * x < c * W y ω + a * y ^ 2 + b * y := by
  filter_upwards [left_excursion hm hi hl x ((|2 * a * x + b| + |a|) / c)] with ω hω
  obtain ⟨h, ⟨hh, hsmall⟩, hw⟩ := hω (min 1 (x - u)) (lt_min zero_lt_one (sub_pos.mpr hux))
  have h1 := hsmall.trans_le (min_le_left _ _)
  have h2 := hsmall.trans_le (min_le_right _ _)
  refine ⟨x - h, ⟨by linarith, by linarith⟩, ?_⟩
  have hw' := mul_lt_mul_of_pos_left hw hc
  have hcancel : c * ((|2 * a * x + b| + |a|) / c * h) =
      (|2 * a * x + b| + |a|) * h := by rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']
  rw [mul_add, hcancel] at hw'
  have ha := mul_le_mul_of_nonneg_right (neg_abs_le a) (sq_nonneg h)
  have hab := mul_le_mul_of_nonneg_right (le_abs_self (2 * a * x + b)) hh.le
  have hhh := mul_nonneg (abs_nonneg a) (mul_nonneg hh.le (sub_nonneg.mpr h1.le))
  nlinarith

theorem chernoff_noAtoms {B : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (B t)) (hi : LEANBM2.FiniteIndependentIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    NoAtoms ((P.prod P).map (LEANBM.chernoff (LEANBM.twoSided B))) := by
  let W := LEANBM.twoSided B
  obtain ⟨hZ, hspec⟩ := LEANBM2.chernoff_spec_twoSided hm hcont hi hl
  refine ⟨fun x => ?_⟩
  rw [Measure.map_apply hZ (measurableSet_singleton x)]
  suffices hne : ∀ᵐ ω ∂(P.prod P), LEANBM.chernoff W ω ≠ x from by simpa [W, Set.preimage] using ae_iff.1 hne
  have hlocal := quadratic_not_max_at (W := W) (LEANBM.measurable_twoSided hm)
    (LEANBM2.independentIncrements_twoSided hm hi)
    (fun _ _ hab => LEANBM2.map_twoSided_sub hm hl hab)
    (u := x - 1) (a := -1) (b := 0) (c := 1) (by linarith) zero_lt_one
  filter_upwards [hspec, hlocal] with ω hω ⟨y, _, hy⟩
  intro heq
  have hmax := (hω x).2 heq.symm y
  exact (not_lt_of_ge hmax) (by simpa [W, LEANBM.objective, sub_eq_add_neg] using hy)

theorem oracle_sign {B : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (B t)) (hi : LEANBM2.FiniteIndependentIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) {J σ : ℝ}
    (hJ : 0 < J) (hσ : 0 < σ) (hvar : σ ^ 2 = 2 * J / 3) (z : ℝ) :
    (P.prod P).real {ω | 0 < LEANBM.argmax
      (fun s => -(σ * LEANBM.twoSided B s ω + σ ^ 2 / 2 * (s - z) ^ 2))} =
      (((P.prod P).map (LEANBM.chernoff (LEANBM.twoSided B))).map
        (fun x => LEANGAUSS.chernoffScale J * x)).real (Iic z) := by
  have hZ := (LEANBM2.chernoff_spec_twoSided hm hcont hi hl).1
  letI := isProbabilityMeasure_map hZ.aemeasurable (μ := P.prod P)
  letI := chernoff_noAtoms hm hi hl hcont
  refine LEANBP.chernoff_sign _ _ (LEANGAUSS.chernoffScale_pos hJ) ?_
    (oracle_reflected_law hm hi hl hcont hJ hσ hvar z)
  exact LEANBM.measurable_argmax fun q =>
    (((LEANBM.measurable_twoSided hm q).const_mul σ).add_const _).neg

#print axioms left_excursion
#print axioms quadratic_not_max_at
#print axioms chernoff_noAtoms
#print axioms oracle_sign

end GW.LEANG5
