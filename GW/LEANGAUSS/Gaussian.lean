import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import GW.LEANBM2.Grid
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite linear tests identify centered Gaussian process laws on the cylinder σ-algebra. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace GW.LEANGAUSS

/-- Covariance kernel of standard two-sided Brownian motion pinned at zero. -/
noncomputable def brownianCov (s t : ℝ) : ℝ :=
  (|s| + |t| - |s - t|) / 2

theorem brownianCov_eq_halves (s t : ℝ) :
    brownianCov s t = min (max s 0) (max t 0) + min (max (-s) 0) (max (-t) 0) := by
  unfold brownianCov
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht <;>
    rcases le_total s t with hst | hst <;>
    simp [abs_of_nonneg, abs_of_nonpos, max_eq_left, max_eq_right, min_eq_left, min_eq_right,
      hs, ht, hst, neg_nonneg.mpr, neg_nonpos.mpr, neg_le_neg_iff, sub_nonneg.mpr,
      sub_nonpos.mpr] <;> linarith

/-- Covariance after subtracting a common evaluation at the origin of the new clock. -/
theorem brownianCov_center (z s t : ℝ) :
    brownianCov (z + s) (z + t) - brownianCov (z + s) z -
      brownianCov z (z + t) + brownianCov z z = brownianCov s t := by
  unfold brownianCov
  have h₁ : z + s - (z + t) = s - t := by ring
  have h₂ : z + s - z = s := by ring
  have h₃ : z - (z + t) = -t := by ring
  rw [h₁, h₂, h₃, abs_neg, sub_self, abs_zero]
  ring

theorem brownianCov_scale {c : ℝ} (hc : 0 ≤ c) (s t : ℝ) :
    brownianCov (c * s) (c * t) = c * brownianCov s t := by
  unfold brownianCov
  rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc]
  ring

/-- Centering the one-sided window limit at time zero gives the restriction of the
two-sided kernel. The window starts at time `-R`. -/
theorem windowCov_center {R s t : ℝ} (hR : 0 ≤ R) (hs : -R ≤ s) (ht : -R ≤ t) :
    min (R + s) (R + t) - min (R + s) R - min R (R + t) + R = brownianCov s t := by
  have hmin (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : brownianCov x y = min x y := by
    rw [brownianCov_eq_halves, max_eq_left hx, max_eq_left hy, max_eq_right (neg_nonpos.mpr hx),
      max_eq_right (neg_nonpos.mpr hy), min_self, add_zero]
  simpa only [hmin _ _ (by linarith : 0 ≤ R + s) (by linarith : 0 ≤ R + t),
    hmin _ _ (by linarith : 0 ≤ R + s) hR,
    hmin _ _ hR (by linarith : 0 ≤ R + t), hmin R R hR hR, min_self]
    using brownianCov_center R s t

section Laws

variable {Ω Ω' : Type*} {T U : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The centered Gaussian characteristic-function formula for all finite linear
combinations of evaluations. Repeated time points are allowed. -/
def HasGaussianKernel (P : Measure Ω) (X : T → Ω → ℝ) (K : T → T → ℝ) : Prop :=
  (∀ t, Measurable (X t)) ∧
    ∀ (ι : Type) [Fintype ι] (t : ι → T) (a : ι → ℝ),
      charFun (P.map (fun ω => ∑ i, a i * X (t i) ω)) 1 =
        Complex.exp (-(↑(∑ i, ∑ j, a i * a j * K (t i) (t j)) : ℂ) / 2)

private theorem charFun_euclidean {ι : Type} [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (a : EuclideanSpace ℝ ι) :
    charFun (P.map (fun ω => (WithLp.equiv 2 _).symm (fun i => X i ω))) a =
      charFun (P.map (fun ω => ∑ i, a i * X i ω)) 1 := by
  have hm : Measurable (fun ω => (WithLp.equiv 2 (ι → ℝ)).symm (fun i => X i ω)) :=
    (PiLp.continuous_equiv_symm 2 _).measurable.comp (measurable_pi_lambda _ hX)
  have hs : Measurable (fun ω => ∑ i, a i * X i ω) :=
    Finset.measurable_sum _ fun i _ => (hX i).const_mul _
  have h₁ : Continuous (fun x : EuclideanSpace ℝ ι => Complex.exp ((↑(inner x a : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (by fun_prop)
  have h₂ : Continuous (fun x : ℝ => Complex.exp (↑(1 : ℝ) * ↑x * Complex.I)) :=
    Complex.continuous_exp.comp (by fun_prop)
  rw [charFun_apply, charFun_apply_real, integral_map hm.aemeasurable
    h₁.measurable.aestronglyMeasurable, integral_map hs.aemeasurable h₂.measurable.aestronglyMeasurable]
  congr 1
  funext ω
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- A Cramér–Wold argument using Mathlib's Euclidean characteristic-function uniqueness. -/
theorem gaussian_finite_law {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : T → Ω → ℝ} {Y : T → Ω' → ℝ} {K : T → T → ℝ}
    (hX : HasGaussianKernel P X K) (hY : HasGaussianKernel Q Y K)
    {ι : Type} [Fintype ι] (t : ι → T) :
    P.map (fun ω i => X (t i) ω) = Q.map (fun ω i => Y (t i) ω) := by
  let e := WithLp.equiv 2 (ι → ℝ)
  have hm : Measurable e := (PiLp.continuous_equiv 2 _).measurable
  have hP : Measurable (fun ω => e.symm (fun i => X (t i) ω)) :=
    (PiLp.continuous_equiv_symm 2 _).measurable.comp (measurable_pi_lambda _ fun i => hX.1 (t i))
  have hQ : Measurable (fun ω => e.symm (fun i => Y (t i) ω)) :=
    (PiLp.continuous_equiv_symm 2 _).measurable.comp (measurable_pi_lambda _ fun i => hY.1 (t i))
  letI : IsProbabilityMeasure (P.map (fun ω => e.symm (fun i => X (t i) ω))) :=
    isProbabilityMeasure_map hP.aemeasurable
  letI : IsProbabilityMeasure (Q.map (fun ω => e.symm (fun i => Y (t i) ω))) :=
    isProbabilityMeasure_map hQ.aemeasurable
  have h : P.map (fun ω => e.symm (fun i => X (t i) ω)) =
      Q.map (fun ω => e.symm (fun i => Y (t i) ω)) := by
    apply Measure.ext_of_charFun
    funext a
    change charFun (P.map (fun ω => (WithLp.equiv 2 _).symm (fun i => X (t i) ω))) a =
      charFun (Q.map (fun ω => (WithLp.equiv 2 _).symm (fun i => Y (t i) ω))) a
    rw [charFun_euclidean (fun i => hX.1 (t i)), charFun_euclidean (fun i => hY.1 (t i)),
      hX.2 ι t, hY.2 ι t]
  have h' := congrArg (Measure.map e) h
  rw [Measure.map_map hm hP, Measure.map_map hm hQ] at h'
  simpa [Function.comp_def] using h'

/-- Equality on every finite set upgrades to equality on the product σ-algebra. -/
theorem gaussian_process_law {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : T → Ω → ℝ} {Y : T → Ω' → ℝ} {K : T → T → ℝ}
    (hX : HasGaussianKernel P X K) (hY : HasGaussianKernel Q Y K) :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) := by
  let laws (I : Finset T) : Measure (I → ℝ) := P.map (fun ω i => X i ω)
  letI (I : Finset T) : IsProbabilityMeasure (laws I) :=
    isProbabilityMeasure_map (measurable_pi_lambda _ (fun i : I => hX.1 i)).aemeasurable
  have hrestrict (I : Finset T) : Measurable (I.restrict : (T → ℝ) → (I → ℝ)) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hP : IsProjectiveLimit (P.map (fun ω t => X t ω)) laws := by
    intro I
    rw [Measure.map_map (hrestrict I) (measurable_pi_lambda _ hX.1)]
    rfl
  have hQ : IsProjectiveLimit (Q.map (fun ω t => Y t ω)) laws := by
    intro I
    rw [Measure.map_map (hrestrict I) (measurable_pi_lambda _ hY.1)]
    exact (gaussian_finite_law hX hY (fun i : I => i.val)).symm
  exact hP.unique hQ

/-- A scaled process increment remains centered Gaussian. The four covariance
terms are obtained by applying the original law to a doubled finite index set. -/
theorem HasGaussianKernel.increment {P : Measure Ω} {X : T → Ω → ℝ} {K : T → T → ℝ}
    (hX : HasGaussianKernel P X K) (f g : U → T) (b : ℝ) :
    HasGaussianKernel P (fun t ω => b * (X (f t) ω - X (g t) ω))
      (fun s t => b ^ 2 * (K (f s) (f t) - K (f s) (g t) -
        K (g s) (f t) + K (g s) (g t))) := by
  refine ⟨fun t => ((hX.1 _).sub (hX.1 _)).const_mul _, ?_⟩
  intro ι _ t a
  have h := hX.2 (ι ⊕ ι) (Sum.elim (f ∘ t) (g ∘ t))
    (Sum.elim (fun i => b * a i) (fun i => -(b * a i)))
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at h
  simp only [← Finset.sum_add_distrib] at h
  have hsum (ω : Ω) :
      (∑ i, a i * (b * (X (f (t i)) ω - X (g (t i)) ω))) =
        ∑ i, (b * a i * X (f (t i)) ω + -(b * a i) * X (g (t i)) ω) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hsum]
  rw [h]
  congr 4
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Scalar multiplication multiplies the Gaussian kernel by the square. -/
theorem HasGaussianKernel.smul {P : Measure Ω} {X : T → Ω → ℝ} {K : T → T → ℝ}
    (hX : HasGaussianKernel P X K) (b : ℝ) :
    HasGaussianKernel P (fun t ω => b * X t ω) (fun s t => b ^ 2 * K s t) := by
  refine ⟨fun t => (hX.1 t).const_mul b, ?_⟩
  intro ι _ t a
  have h := hX.2 ι t (fun i => a i * b)
  simpa only [mul_assoc, ← mul_pow, pow_two, mul_left_comm, mul_comm] using h

/-- A fixed drift acts by a measurable translation of the entire cylinder law. -/
theorem gaussian_drift_law {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : T → Ω → ℝ} {Y : T → Ω' → ℝ} {K : T → T → ℝ}
    (hX : HasGaussianKernel P X K) (hY : HasGaussianKernel Q Y K) (d : T → ℝ) :
    P.map (fun ω t => X t ω + d t) = Q.map (fun ω t => Y t ω + d t) := by
  have hm : Measurable (fun (x : T → ℝ) t => x t + d t) :=
    measurable_pi_lambda _ fun t => (measurable_pi_apply t).add_const _
  have h := congrArg (Measure.map (fun (x : T → ℝ) t => x t + d t))
    (gaussian_process_law hX hY)
  rwa [Measure.map_map hm (measurable_pi_lambda _ hX.1),
    Measure.map_map hm (measurable_pi_lambda _ hY.1)] at h

/-- A Gaussian window starting at `-R`, recentered at 0, has the law of
`σ W` on that window, with the same deterministic drift on both sides. -/
theorem window_drift_law {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R σ : ℝ} (hR : 0 ≤ R) {X : Set.Icc (-R) R → Ω → ℝ} {W : ℝ → Ω' → ℝ}
    (hX : HasGaussianKernel P X (fun s t => σ ^ 2 * min (R + s) (R + t)))
    (hW : HasGaussianKernel Q W brownianCov) (d : Set.Icc (-R) R → ℝ) :
    P.map (fun ω t => X t ω - X ⟨0, by exact ⟨neg_nonpos.mpr hR, hR⟩⟩ ω + d t) =
      Q.map (fun ω (t : Set.Icc (-R) R) => σ * W t ω + d t) := by
  let z : Set.Icc (-R) R := ⟨0, neg_nonpos.mpr hR, hR⟩
  have hX' := hX.increment id (fun _ => z) 1
  have hk : (fun (s t : Set.Icc (-R) R) =>
      σ ^ 2 * min (R + s) (R + t) - σ ^ 2 * min (R + s) R -
        σ ^ 2 * min R (R + t) + σ ^ 2 * R) =
      fun (s t : Set.Icc (-R) R) => σ ^ 2 * brownianCov s t := by
    funext s t
    have h := congrArg (σ ^ 2 * ·) (windowCov_center hR s.property.1 t.property.1)
    simpa only [mul_add, mul_sub] using h
  simp only [id_eq, one_mul, one_pow, z, add_zero, min_self] at hX'
  rw [hk] at hX'
  have hW' : HasGaussianKernel Q (fun (t : Set.Icc (-R) R) ω => σ * W t ω)
      (fun s t => σ ^ 2 * brownianCov s t) :=
    ⟨fun t => (hW.1 t).const_mul _, fun ι _ t a =>
      (hW.smul σ).2 ι (fun i => (t i : ℝ)) a⟩
  exact gaussian_drift_law hX' hW' d

/-- Translation, recentering and positive Brownian time scaling preserve the
standard kernel. The sign of the noise can also be reversed. -/
theorem brownian_scaled_kernel {P : Measure Ω} {W : ℝ → Ω → ℝ}
    (hW : HasGaussianKernel P W brownianCov) (z : ℝ) {c b : ℝ}
    (hc : 0 ≤ c) (hb : b ^ 2 * c = 1) :
    HasGaussianKernel P (fun t ω => b * (W (z + c * t) ω - W z ω)) brownianCov := by
  have h := hW.increment (fun t => z + c * t) (fun _ => z) b
  simpa only [brownianCov_center, brownianCov_scale hc, ← mul_assoc, hb, one_mul] using h

/-- The characteristic function of a weighted sum of independent centered
Gaussian variables, including zero-variance increments. -/
private theorem charFun_gaussian_sum {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type} [Fintype ι] {D : ι → Ω → ℝ} {v : ι → NNReal}
    (hm : ∀ i, Measurable (D i)) (hi : iIndepFun D P)
    (hl : ∀ i, P.map (D i) = gaussianReal 0 (v i)) (b : ι → ℝ) :
    charFun (P.map (fun ω => ∑ i, b i * D i ω)) 1 =
      Complex.exp (-(↑(∑ i, b i ^ 2 * (v i : ℝ)) : ℂ) / 2) := by
  let F (x : ι → ℝ) := ∑ i, b i * x i
  have hF : Measurable F :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _
  have hD : Measurable (fun ω i => D i ω) := measurable_pi_lambda _ hm
  change charFun (P.map (F ∘ fun ω i => D i ω)) 1 = _
  rw [← Measure.map_map hF hD,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hi]
  simp_rw [hl]
  have hphase : Continuous (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (by fun_prop)
  simp only [charFun_apply_real, Complex.ofReal_one, one_mul,
    integral_map hF.aemeasurable hphase.measurable.aestronglyMeasurable]
  simp only [F, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, Complex.ofReal_mul]
  let m (i : ι) : MeasureSpace ℝ := ⟨gaussianReal 0 (v i)⟩
  have hp := @integral_fintype_prod_eq_prod ℂ _ ι _ (fun _ => ℝ)
    (fun i (x : ℝ) => Complex.exp ((b i : ℂ) * x * Complex.I)) m
    (fun i => inferInstanceAs (SigmaFinite (gaussianReal 0 (v i))))
  change (∫ x : ι → ℝ, ∏ i, Complex.exp ((b i : ℂ) * x i * Complex.I)
      ∂Measure.pi (fun i => gaussianReal 0 (v i))) =
    ∏ i, ∫ x : ℝ, Complex.exp ((b i : ℂ) * x * Complex.I) ∂gaussianReal 0 (v i) at hp
  rw [hp]
  simp only [← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.sum_div, ← Finset.sum_neg_distrib, mul_comm, neg_div]

set_option maxHeartbeats 1200000 in
/-- A half-line process with the LEANBM2 independent-increment interface
has the centered Brownian kernel after subtracting its initial value. -/
theorem halfLine_gaussian_kernel {P : Measure Ω} [IsProbabilityMeasure P]
    {B : NNReal → Ω → ℝ} (hm : ∀ t, Measurable (B t))
    (hi : LEANBM2.FiniteIndependentIncrements B P)
    (hl : ∀ s t : NNReal, s ≤ t → P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s)) :
    HasGaussianKernel P (fun t ω => B t ω - B 0 ω) (fun s t => min (s : ℝ) (t : ℝ)) := by
  refine ⟨fun t => (hm t).sub (hm 0), ?_⟩
  intro ι _ t a
  classical
  let S := insert 0 (Finset.univ.image t)
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨0, by simp [S]⟩
  let e := S.orderIsoOfFin rfl
  let n := S.card - 1
  let T (i : ℕ) : NNReal := e ⟨min i n, (min_le_right _ _).trans_lt (by dsimp [n]; omega)⟩
  have hT : Monotone T := fun i j hij => e.monotone (show min i n ≤ min j n from min_le_min_right _ hij)
  let idx (x : S) : ℕ := (e.symm x).val
  have hidx (x : S) : idx x ≤ n := by
    have := (e.symm x).isLt
    dsimp [n, idx]
    omega
  have hTidx (x : S) : T (idx x) = x := by
    simp only [T, min_eq_left (hidx x), idx, Fin.eta, OrderIso.apply_symm_apply]
  have hT0 : T 0 = 0 := by
    let x : S := ⟨0, by simp [S]⟩
    exact le_antisymm ((hT (Nat.zero_le (idx x))).trans_eq (hTidx x)) bot_le
  let k (i : ι) := idx ⟨t i, by simp [S]⟩
  have hk (i : ι) : k i ≤ n := hidx _
  have hTk (i : ι) : T (k i) = t i := hTidx _
  let D (j : Fin n) (ω : Ω) := B (T (j.val + 1)) ω - B (T j.val) ω
  let v (j : Fin n) := T (j.val + 1) - T j.val
  let A (i : ι) (j : Fin n) : ℝ := if j.val < k i then a i else 0
  let b (j : Fin n) := ∑ i, A i j
  have hrange (f : ℕ → ℝ) {m : ℕ} (hmn : m ≤ n) :
      (∑ j : Fin n, if j.val < m then f j.val else 0) = ∑ j ∈ Finset.range m, f j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then f j else 0) n, ← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have htrace (ω : Ω) :
      (∑ j, b j * D j ω) = ∑ i, a i * (B (t i) ω - B 0 ω) := by
    simp only [b, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [A, D, ite_mul, zero_mul]
    rw [hrange (fun j => a i * (B (T (j + 1)) ω - B (T j) ω)) (hk i),
      ← Finset.mul_sum, Finset.sum_range_sub (fun j => B (T j) ω), hTk, hT0]
  have hmin (i l : ι) : T (min (k i) (k l)) = min (t i) (t l) := by
    rcases le_total (k i) (k l) with h | h
    · rw [min_eq_left h, hTk, min_eq_left (by simpa only [hTk] using hT h)]
    · rw [min_eq_right h, hTk, min_eq_right (by simpa only [hTk] using hT h)]
  have hcov :
      (∑ j, b j ^ 2 * (v j : ℝ)) = ∑ i, ∑ l, a i * a l * min (t i : ℝ) (t l : ℝ) := by
    simp only [b, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp only [A, ite_mul, mul_ite, zero_mul, mul_zero, ← ite_and, ← lt_min_iff,
      v, NNReal.coe_sub (hT (Nat.le_succ _))]
    rw [hrange (fun j => a l * a i * ((T (j + 1) : ℝ) - T j))
      ((min_le_left _ _).trans (hk i)), ← Finset.mul_sum,
      Finset.sum_range_sub (fun j => (T j : ℝ)), hmin, hT0]
    simp [mul_comm]
  have hD : iIndepFun D P := hi n (fun i => T i.val) (fun _ _ hij => hT hij)
  have hmD (j : Fin n) : Measurable (D j) := (hm (T (j.val + 1))).sub (hm (T j.val))
  have hlD (j : Fin n) : P.map (D j) = gaussianReal 0 (v j) := hl _ _ (hT (Nat.le_succ j.val))
  have h := charFun_gaussian_sum (D := D) (v := v) hmD hD hlD b
  simp only [htrace, hcov] at h
  exact h

/-- Independent copies of a pinned half-line Gaussian process give the
two-sided kernel. The half-line Gaussian hypothesis allows any version of
the process before recentering at 0. -/
theorem twoSided_gaussian_kernel {P : Measure Ω} [IsProbabilityMeasure P]
    {B : NNReal → Ω → ℝ}
    (hB : HasGaussianKernel P (fun t ω => B t ω - B 0 ω)
      (fun s t => min (s : ℝ) (t : ℝ))) :
    HasGaussianKernel (P.prod P) (LEANBM.twoSided B) brownianCov := by
  refine ⟨fun t => ((hB.1 _).comp measurable_fst).add ((hB.1 _).comp measurable_snd), ?_⟩
  intro ι _ t a
  let u (i : ι) := Real.toNNReal (t i)
  let v (i : ι) := Real.toNNReal (-t i)
  let U (ω : Ω) := ∑ i, a i * (B (u i) ω - B 0 ω)
  let V (ω : Ω) := ∑ i, a i * (B (v i) ω - B 0 ω)
  have hU : Measurable U := Finset.measurable_sum _ fun i _ => (hB.1 (u i)).const_mul _
  have hV : Measurable V := Finset.measurable_sum _ fun i _ => (hB.1 (v i)).const_mul _
  have hsum (ω : Ω × Ω) : (∑ i, a i * LEANBM.twoSided B (t i) ω) = U ω.1 + V ω.2 := by
    simp only [LEANBM.twoSided, mul_add, Finset.sum_add_distrib, U, V, u, v]
  have hphase : Continuous (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (by fun_prop)
  simp_rw [hsum, charFun_apply_real, Complex.ofReal_one, one_mul]
  have hUV : Measurable (fun ω : Ω × Ω => U ω.1 + V ω.2) :=
    (hU.comp measurable_fst).add (hV.comp measurable_snd)
  rw [integral_map hUV.aemeasurable hphase.measurable.aestronglyMeasurable]
  simp_rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun ω => Complex.exp ((U ω : ℂ) * Complex.I))
    (fun ω => Complex.exp ((V ω : ℂ) * Complex.I))]
  have hchar {F : Ω → ℝ} (hm : Measurable F) :
      (∫ ω, Complex.exp ((F ω : ℂ) * Complex.I) ∂P) = charFun (P.map F) 1 := by
    simp only [charFun_apply_real, Complex.ofReal_one, one_mul,
      integral_map hm.aemeasurable hphase.measurable.aestronglyMeasurable]
  rw [hchar hU, hchar hV, hB.2 ι u a, hB.2 ι v a, ← Complex.exp_add]
  simp only [brownianCov_eq_halves, mul_add, Finset.sum_add_distrib, Complex.ofReal_add]
  simp only [u, v, Real.coe_toNNReal']
  congr 1
  ring

/-- The two-sided Brownian law on the product space, supplied directly by the
same half-line inputs as LEANBM2's Chernoff uniqueness theorem. -/
theorem twoSided_gaussian_kernel_of_increments {P : Measure Ω} [IsProbabilityMeasure P]
    {B : NNReal → Ω → ℝ} (hm : ∀ t, Measurable (B t))
    (hi : LEANBM2.FiniteIndependentIncrements B P)
    (hl : ∀ s t : NNReal, s ≤ t → P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s)) :
    HasGaussianKernel (P.prod P) (LEANBM.twoSided B) brownianCov :=
  twoSided_gaussian_kernel (halfLine_gaussian_kernel hm hi hl)

end Laws

noncomputable def chernoffScale (J : ℝ) : ℝ := (6 / J) ^ (1 / 3 : ℝ)

theorem chernoffScale_pos {J : ℝ} (hJ : 0 < J) : 0 < chernoffScale J :=
  Real.rpow_pos_of_pos (div_pos (by norm_num) hJ) _

theorem chernoffScale_cube {J : ℝ} (hJ : 0 < J) : chernoffScale J ^ 3 = 6 / J := by
  unfold chernoffScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (by norm_num) hJ.le)]
  norm_num

/-- The GW variance and the cube identity give a unit quadratic coefficient. -/
theorem chernoffScale_balance {J σ : ℝ} (hJ : 0 < J) (hσ : 0 < σ)
    (hvar : σ ^ 2 = 2 * J / 3) :
    σ * chernoffScale J ^ 2 / 2 = Real.sqrt (chernoffScale J) := by
  let c := chernoffScale J
  have hc : 0 < c := chernoffScale_pos hJ
  have hcube : c ^ 3 = 6 / J := chernoffScale_cube hJ
  have hprod : σ ^ 2 * c ^ 3 = 4 := by
    rw [hvar, hcube]
    field_simp
    ring
  change σ * c ^ 2 / 2 = Real.sqrt c
  have heq : (σ * c ^ 2 / 2) ^ 2 = (Real.sqrt c) ^ 2 := by
    rw [Real.sq_sqrt hc.le]
    linear_combination c / 4 * hprod
  nlinarith [Real.sqrt_pos.2 hc, show 0 < σ * c ^ 2 / 2 by positivity]

open Filter

/-- A positive affine clock carries the leftmost maximizer to the leftmost
maximizer of the original objective, including the case of ties. -/
private theorem argmax_affine {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : Tendsto f (cocompact ℝ) atBot) (z : ℝ) {c k : ℝ}
    (hc : 0 < c) (hk : 0 < k) (d : ℝ) :
    LEANBM.argmax f =
      z + c * LEANBM.argmax (fun t => k * f (z + c * t) + d) := by
  let g (t : ℝ) := k * f (z + c * t) + d
  have ht : Tendsto (fun t : ℝ => z + c * t) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.addLeft z).isClosedEmbedding.tendsto_cocompact.comp
      (tendsto_cocompact_mul_left₀ hc.ne')
  have hg : Continuous g :=
    (continuous_const.mul (hf.comp (show Continuous (fun t : ℝ => z + c * t) by fun_prop))).add
      continuous_const
  have hgt : Tendsto g (cocompact ℝ) atBot := by
    have hmul := (tendsto_const_mul_atBot_of_pos hk).2 (hcoer.comp ht)
    exact tendsto_atBot.2 fun b =>
      (tendsto_atBot.1 hmul (b - d)).mono fun _ h => le_sub_iff_add_le.mp h
  obtain ⟨hm, hl⟩ := LEANBM.argmax_spec hg hgt
  apply LEANBM.argmax_eq_leftmost hf hcoer
  · intro y
    have hy : z + c * ((y - z) / c) = y := by field_simp
    have h := hm ((y - z) / c)
    dsimp [g] at h
    rw [hy] at h
    exact le_of_mul_le_mul_left (le_of_add_le_add_right h) hk
  · intro y hy
    have hclock : z + c * ((y - z) / c) = y := by field_simp
    have h := hl ((y - z) / c) (by simp only [g, hclock, hy])
    calc
      z + c * LEANBM.argmax g ≤ z + c * ((y - z) / c) :=
        add_le_add_left (mul_le_mul_of_nonneg_left h hc.le) z
      _ = y := hclock

private theorem oracle_normalize (w : ℝ → ℝ) (z : ℝ) {c a σ : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hbal : σ * c ^ 2 / 2 = a) :
    (fun t => (σ * a)⁻¹ * (-(σ * w (z + c * t) + σ ^ 2 / 2 * (z + c * t - z) ^ 2))
      + a⁻¹ * w z) = fun t => (-a⁻¹) * (w (z + c * t) - w z) - t ^ 2 := by
  funext t
  have hpoly : -(σ * w (z + c * t) + σ ^ 2 / 2 * (z + c * t - z) ^ 2) =
      -(σ * w (z + c * t) + σ * (σ * c ^ 2 / 2) * t ^ 2) := by ring
  rw [hpoly, hbal]
  field_simp
  ring

/-- The GW whole-line minimizer has the translated and scaled Chernoff law.
The maximized path is the negative of the oracle objective. -/
theorem chernoff_argmin_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ → Ω → ℝ}
    (hW : HasGaussianKernel P W brownianCov) {J σ : ℝ}
    (hJ : 0 < J) (hσ : 0 < σ) (hvar : σ ^ 2 = 2 * J / 3) (z : ℝ)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hcoer : ∀ᵐ ω ∂P, Tendsto
      (fun s => -(σ * W s ω + σ ^ 2 / 2 * (s - z) ^ 2)) (cocompact ℝ) atBot) :
    P.map (fun ω => LEANBM.argmax (fun s => -(σ * W s ω + σ ^ 2 / 2 * (s - z) ^ 2))) =
      P.map (fun ω => z + chernoffScale J * LEANBM.chernoff W ω) := by
  let c := chernoffScale J
  let a := Real.sqrt c
  let V (t : ℝ) (ω : Ω) := (-a⁻¹) * (W (z + c * t) ω - W z ω)
  have hc : 0 < c := chernoffScale_pos hJ
  have ha : 0 < a := Real.sqrt_pos.2 hc
  have ha2 : a ^ 2 = c := Real.sq_sqrt hc.le
  have hb : (-a⁻¹) ^ 2 * c = 1 := by
    rw [← ha2]
    field_simp
  have hV := brownian_scaled_kernel hW z hc.le hb
  have h := gaussian_drift_law hV hW (fun t => -t ^ 2)
  have hm : Measurable (fun f : ℝ → ℝ => z + c * LEANBM.argmax f) :=
    (LEANBM.measurable_argmax fun _ => measurable_pi_apply _).const_mul c |>.const_add z
  have hV' := congrArg (Measure.map (fun f : ℝ → ℝ => z + c * LEANBM.argmax f)) h
  rw [Measure.map_map hm (measurable_pi_lambda _ fun t => (hV.1 t).add_const _),
    Measure.map_map hm (measurable_pi_lambda _ fun t => (hW.1 t).add_const _)] at hV'
  have hcanonical : P.map (fun ω => z + c * LEANBM.chernoff V ω) =
      P.map (fun ω => z + c * LEANBM.chernoff W ω) := by
    simpa only [Function.comp_def, LEANBM.chernoff, LEANBM.objective, sub_eq_add_neg] using hV'
  refine (Measure.map_congr ?_).trans hcanonical
  filter_upwards [hcont, hcoer] with ω hw hf
  let f (s : ℝ) := -(σ * W s ω + σ ^ 2 / 2 * (s - z) ^ 2)
  have hfc : Continuous f := by
    dsimp [f]
    fun_prop
  have hk : 0 < (σ * a)⁻¹ := inv_pos.mpr (mul_pos hσ ha)
  have hbal : σ * c ^ 2 / 2 = a := chernoffScale_balance hJ hσ hvar
  have hnorm := oracle_normalize (W · ω) z ha hσ hbal
  exact (argmax_affine hfc hf z hc hk (a⁻¹ * W z ω)).trans (by rw [hnorm]; rfl)

/-- From the same half-line Brownian inputs as LEANBM2, derive the GW argmin
law without an additional assumption on the growth of the oracle path. -/
theorem chernoff_argmin_law_of_increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : NNReal → Ω → ℝ}
    (hm : ∀ t, Measurable (B t)) (hi : LEANBM2.FiniteIndependentIncrements B P)
    (hl : ∀ s t : NNReal, s ≤ t → P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (hbcont : ∀ᵐ ω ∂P, Continuous (B · ω)) {J σ : ℝ}
    (hJ : 0 < J) (hσ : 0 < σ) (hvar : σ ^ 2 = 2 * J / 3) (z : ℝ) :
    (P.prod P).map (fun ω => LEANBM.argmax
      (fun s => -(σ * LEANBM.twoSided B s ω + σ ^ 2 / 2 * (s - z) ^ 2))) =
      (P.prod P).map (fun ω => z + chernoffScale J * LEANBM.chernoff (LEANBM.twoSided B) ω) := by
  let W := LEANBM.twoSided B
  let c := chernoffScale J
  let a := Real.sqrt c
  let V (t : ℝ) (ω : Ω × Ω) := (-a⁻¹) * (W (z + c * t) ω - W z ω)
  have hc : 0 < c := chernoffScale_pos hJ
  have ha : 0 < a := Real.sqrt_pos.2 hc
  have ha2 : a ^ 2 = c := Real.sq_sqrt hc.le
  have hb : (-a⁻¹) ^ 2 * c = 1 := by rw [← ha2]; field_simp
  have hW := twoSided_gaussian_kernel_of_increments hm hi hl
  have hV := brownian_scaled_kernel hW z hc.le hb
  have hWcont := LEANBM.ae_continuous_twoSided hbcont
  have hVcont : ∀ᵐ ω ∂(P.prod P), Continuous (V · ω) := by
    filter_upwards [hWcont] with ω hw
    exact continuous_const.mul
      ((hw.comp (show Continuous (fun t : ℝ => z + c * t) by fun_prop)).sub continuous_const)
  have hgrid (n : ℕ) (s : Finset ℚ) :
      (P.prod P) {ω | ∃ q ∈ s, |(q : ℝ)| < (n : ℝ) + 2 ∧
        (n : ℝ) ^ 2 / 2 < V q ω} ≤ LEANBM2.shellBound n := by
    classical
    let T := s.filter (fun q : ℚ => |(q : ℝ)| < (n : ℝ) + 2)
    let E : Set (ℝ → ℝ) := ⋃ q : T, {f | (n : ℝ) ^ 2 / 2 < f (q.val : ℝ)}
    have hE : MeasurableSet E :=
      MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (measurable_pi_apply _)
    have hset (F : ℝ → Ω × Ω → ℝ) :
        (fun ω t => F t ω) ⁻¹' E =
          {ω | ∃ q ∈ s, |(q : ℝ)| < (n : ℝ) + 2 ∧ (n : ℝ) ^ 2 / 2 < F q ω} := by
      ext ω
      simp [E, T, and_assoc]
    have he := congrArg (fun m : Measure (ℝ → ℝ) => m E) (gaussian_process_law hV hW)
    change ((P.prod P).map (fun ω t => V t ω)) E =
      ((P.prod P).map (fun ω t => W t ω)) E at he
    have hmV : Measurable (fun ω t => V t ω) := measurable_pi_lambda _ hV.1
    have hmW : Measurable (fun ω t => W t ω) := measurable_pi_lambda _ hW.1
    rw [Measure.map_apply hmV hE, Measure.map_apply hmW hE, hset, hset] at he
    exact he.trans_le (LEANBM2.measure_twoSided_grid hm hi hl n s)
  have hVcoer : ∀ᵐ ω ∂(P.prod P), Tendsto (LEANBM.objective V ω) (cocompact ℝ) atBot :=
    LEANBM.ae_coercive_of_shell_bound (ne_top_of_le_ne_top LEANBM2.summable_shellBound
      (ENNReal.tsum_le_tsum fun n =>
        LEANBM.measure_shellFailure_le_of_finset hVcont n (hgrid n)))
  apply chernoff_argmin_law hW hJ hσ hvar z hWcont
  filter_upwards [hVcoer] with ω hcoer
  have ht : Tendsto (fun s : ℝ => (s - z) / c) (cocompact ℝ) (cocompact ℝ) := by
    have ht' : Tendsto (fun s : ℝ => c⁻¹ * (-z + s)) (cocompact ℝ) (cocompact ℝ) :=
      (tendsto_cocompact_mul_left₀ (inv_ne_zero hc.ne')).comp
        (Homeomorph.addLeft (-z)).isClosedEmbedding.tendsto_cocompact
    simpa only [div_eq_inv_mul, sub_eq_add_neg, add_comm] using ht'
  have hbal : σ * c ^ 2 / 2 = a := chernoffScale_balance hJ hσ hvar
  have hn := oracle_normalize (W · ω) z ha hσ hbal
  have hclock (s : ℝ) : z + c * ((s - z) / c) = s := by field_simp
  change Tendsto (fun t => (-a⁻¹) * (W (z + c * t) ω - W z ω) - t ^ 2) _ _ at hcoer
  rw [← hn] at hcoer
  have h := hcoer.comp ht
  simp only [Function.comp_def, hclock] at h
  exact (tendsto_const_mul_atBot_of_pos (inv_pos.mpr (mul_pos hσ ha))).1
    (h.atBot_of_add_const (a⁻¹ * W z ω))

#print axioms chernoff_argmin_law_of_increments
#print axioms twoSided_gaussian_kernel_of_increments
#print axioms window_drift_law
#print axioms chernoff_argmin_law

end GW.LEANGAUSS
