import Mathlib.Probability.Moments.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bernstein concentration in the bounded form used for marked rectangles and oracle scores. -/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace GW.LEANEMP

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem integrable_exp_of_abs_bound [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {b : ℝ}
    (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ b) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X ω)) μ := by
  apply (integrable_const (Real.exp (|t| * b))).mono' (hX.const_mul t).exp.aestronglyMeasurable
  filter_upwards [hbound] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

private theorem mgf_le_of_centered [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) {b v t : ℝ}
    (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ b)
    (hcenter : ∫ ω, X ω ∂μ = 0) (hvar : (∫ ω, X ω ^ 2 ∂μ) ≤ v)
    (ht : |t| * b ≤ 1) :
    mgf X μ t ≤ Real.exp (t ^ 2 * v) := by
  have hi : Integrable X μ := (integrable_const b).mono' hX.aestronglyMeasurable
    (hbound.mono fun ω hω => by simpa [Real.norm_eq_abs] using hω)
  have hi2 : Integrable (fun ω => X ω ^ 2) μ :=
    (integrable_const (b ^ 2)).mono' (hX.pow_const 2).aestronglyMeasurable
      (hbound.mono fun ω hω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hlinear := hi.const_mul t
  have hquad := hi2.const_mul (t ^ 2)
  have hpoly : Integrable (fun ω => 1 + t * X ω + t ^ 2 * X ω ^ 2) μ :=
    ((integrable_const (1 : ℝ)).add hlinear).add hquad
  calc
    mgf X μ t ≤ ∫ ω, 1 + t * X ω + t ^ 2 * X ω ^ 2 ∂μ := by
      apply integral_mono_ae (integrable_exp_of_abs_bound hX hbound t) hpoly
      filter_upwards [hbound] with ω hω
      have hsmall : |t * X ω| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans ht
      have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hsmall)
      rw [mul_pow] at h
      linarith
    _ = 1 + t ^ 2 * (∫ ω, X ω ^ 2 ∂μ) := by
      calc
        _ = (∫ ω, 1 + t * X ω ∂μ) + (∫ ω, t ^ 2 * X ω ^ 2 ∂μ) :=
          integral_add (f := fun ω => 1 + t * X ω) ((integrable_const (1 : ℝ)).add hlinear) hquad
        _ = _ := by
          rw [integral_add (f := fun _ => (1 : ℝ)) (integrable_const _) hlinear]
          simp [integral_const_mul, hcenter]
    _ ≤ 1 + t ^ 2 * v := by gcongr
    _ ≤ Real.exp (t ^ 2 * v) := by simpa [add_comm] using Real.add_one_le_exp (t ^ 2 * v)

/-- Upper Bernstein tail with constants sufficient for the GW paper. -/
theorem bernstein_upper [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (s : Finset ι) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hcenter : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hvar : ∀ i ∈ s, (∫ ω, X i ω ^ 2 ∂μ) ≤ v i) :
    let V := ∑ i ∈ s, v i
    μ.real {ω | x ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (- x ^ 2 / (2 * (2 * V + b * x))) := by
  let V := ∑ i ∈ s, v i
  let D := 2 * V + b * x
  let t := x / D
  have hV : 0 ≤ V := sum_nonneg hv
  have hD : 0 < D := by dsimp [D]; positivity
  have ht : 0 < t := div_pos hx hD
  have htD : t * D = x := div_mul_cancel₀ _ hD.ne'
  have htb : |t| * b ≤ 1 := by
    rw [abs_of_pos ht, mul_comm, ← mul_div_assoc, div_le_iff₀ hD]
    dsimp [D]
    linarith
  have hhalf : t * V ≤ x / 2 := by
    have h := mul_nonneg ht.le (mul_nonneg hb.le hx.le)
    dsimp [D] at htD
    nlinarith
  have hexp : -t * x + t ^ 2 * V ≤ -x ^ 2 / (2 * D) := by
    have h := mul_le_mul_of_nonneg_left hhalf ht.le
    have heq : -x ^ 2 / (2 * D) = -t * x / 2 := by
      dsimp [t]
      field_simp <;> ring
    rw [heq]
    nlinarith
  have hM : mgf (∑ i ∈ s, X i) μ t ≤ Real.exp (t ^ 2 * V) := by
    rw [hind.mgf_sum hX, show t ^ 2 * V = ∑ i ∈ s, t ^ 2 * v i by simp [V, mul_sum],
      Real.exp_sum]
    exact prod_le_prod (fun _ _ => mgf_nonneg) fun i hi =>
      mgf_le_of_centered (hX i) (hbound i hi) (hcenter i hi) (hvar i hi) htb
  have hi := hind.integrable_exp_mul_sum (s := s) hX fun i hi =>
    integrable_exp_of_abs_bound (hX i) (hbound i hi) t
  calc
    μ.real {ω | x ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-t * x) * mgf (∑ i ∈ s, X i) μ t := by
      simpa only [sum_apply] using measure_ge_le_exp_mul_mgf x ht.le hi
    _ ≤ Real.exp (-t * x) * Real.exp (t ^ 2 * V) :=
      mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le
    _ ≤ Real.exp (-x ^ 2 / (2 * D)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp

/-- Two-sided Bernstein bound by applying the upper bound to the negated summands. -/
theorem bernstein [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (s : Finset ι) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hcenter : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hvar : ∀ i ∈ s, (∫ ω, X i ω ^ 2 ∂μ) ≤ v i) :
    μ.real {ω | x ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (- x ^ 2 / (2 * (2 * (∑ i ∈ s, v i) + b * x))) := by
  have hneg : iIndepFun (fun i ω => -X i ω) μ :=
    hind.comp (fun _ y => -y) (fun _ => measurable_neg)
  have hLower := bernstein_upper s (fun i => (hX i).neg) hneg hb hx v hv
    (fun i hi => by simpa only [abs_neg] using hbound i hi)
    (fun i hi => by simp [integral_neg, hcenter i hi])
    (fun i hi => by simpa only [neg_sq] using hvar i hi)
  have hUpper := bernstein_upper s hX hind hb hx v hv hbound hcenter hvar
  have heq : {ω | x ≤ |∑ i ∈ s, X i ω|} =
      {ω | x ≤ ∑ i ∈ s, X i ω} ∪ {ω | x ≤ ∑ i ∈ s, -X i ω} := by
    ext ω
    simp [abs_eq_max_neg, le_max_iff, Finset.sum_neg_distrib]
  rw [heq]
  calc
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by simpa only [two_mul] using add_le_add hUpper hLower

/-- The square-root-plus-linear threshold obtained from the two-sided bound. -/
theorem bernstein_sqrt [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (s : Finset ι) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    {b u : ℝ} (hb : 0 < b) (hu : 0 < u) (v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hcenter : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hvar : ∀ i ∈ s, (∫ ω, X i ω ^ 2 ∂μ) ≤ v i) :
    μ.real {ω | 2 * Real.sqrt ((∑ i ∈ s, v i) * u) + 2 * b * u ≤
      |∑ i ∈ s, X i ω|} ≤ 2 * Real.exp (-u) := by
  let V := ∑ i ∈ s, v i
  let x := 2 * Real.sqrt (V * u) + 2 * b * u
  have hV : 0 ≤ V := sum_nonneg hv
  have hx : 0 < x := by dsimp [x]; positivity
  have hD : 0 < 2 * (2 * V + b * x) := by positivity
  have hs := Real.sq_sqrt (mul_nonneg hV hu.le)
  have hcoef : 2 * u * (2 * V + b * x) ≤ x ^ 2 := by
    dsimp [x]
    nlinarith [mul_nonneg (mul_nonneg hb.le hu.le) (Real.sqrt_nonneg (V * u))]
  calc
    _ ≤ 2 * Real.exp (-x ^ 2 / (2 * (2 * V + b * x))) :=
      bernstein s hX hind hb hx v hv hbound hcenter hvar
    _ ≤ 2 * Real.exp (-u) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      apply (div_le_iff₀ hD).2
      nlinarith

/-- Concentration of an indicator count with a common success probability.
This is applied separately to each grid rectangle and mark. -/
theorem bernstein_count [IsProbabilityMeasure μ] {α : Type*} [MeasurableSpace α]
    {Z : ι → Ω → α} (s : Finset ι) (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    {A : Set α} (hA : MeasurableSet A) (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hp : ∀ i ∈ s, μ.real (Z i ⁻¹' A) = p)
    {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 2 * Real.sqrt ((s.card : ℝ) * p * u) + 2 * u ≤
      |(∑ i ∈ s, A.indicator (fun _ => (1 : ℝ)) (Z i ω)) - s.card * p|} ≤
      2 * Real.exp (-u) := by
  let f : α → ℝ := A.indicator (fun _ => 1)
  let Y : ι → Ω → ℝ := fun i ω => f (Z i ω)
  let X : ι → Ω → ℝ := fun i ω => Y i ω - p
  have hf : Measurable f := measurable_const.indicator hA
  have hY : ∀ i, Measurable (Y i) := fun i => hf.comp (hZ i)
  have hX : ∀ i, Measurable (X i) := fun i => (hY i).sub_const p
  have hXi : iIndepFun X μ :=
    hind.comp (fun _ z => f z - p) (fun _ => hf.sub_const p)
  have hpreimage (i : ι) : Y i = (Z i ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    exact (Set.indicator_comp_right (Z i)).symm
  have hI (i : ι) : Integrable (Y i) μ := by
    rw [hpreimage]
    exact (integrable_const _).indicator (hZ i hA)
  have hEY (i : ι) (hi : i ∈ s) : (∫ ω, Y i ω ∂μ) = p := by
    rw [hpreimage]
    exact (integral_indicator_one (μ := μ) (hZ i hA)).trans (hp i hi)
  have hB (i : ι) (ω : Ω) : |X i ω| ≤ 1 := by
    by_cases h : Z i ω ∈ A
    · rw [show X i ω = 1 - p by simp [X, Y, f, Set.indicator, h], abs_le]
      constructor <;> linarith
    · rw [show X i ω = -p by simp [X, Y, f, Set.indicator, h], abs_neg, abs_of_nonneg hp₀]
      exact hp₁
  have hC (i : ι) (hi : i ∈ s) : (∫ ω, X i ω ∂μ) = 0 := by
    dsimp [X]
    rw [integral_sub (hI i) (integrable_const p), hEY i hi]
    simp
  have hV (i : ι) (hi : i ∈ s) : (∫ ω, X i ω ^ 2 ∂μ) ≤ p := by
    have hI₂ : Integrable (fun ω => X i ω ^ 2) μ :=
      (integrable_const (1 : ℝ)).mono' ((hX i).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          simpa using pow_le_pow_left₀ (abs_nonneg _) (hB i ω) 2)
    have hpt (ω : Ω) : X i ω ^ 2 = (1 - 2 * p) * Y i ω + p ^ 2 := by
      by_cases h : Z i ω ∈ A <;> simp [X, Y, f, Set.indicator, h] <;> ring
    calc
      _ = ∫ ω, (1 - 2 * p) * Y i ω + p ^ 2 ∂μ := integral_congr_ae (ae_of_all _ hpt)
      _ = (1 - 2 * p) * p + p ^ 2 := by
        rw [integral_add ((hI i).const_mul (1 - 2 * p)) (integrable_const _),
          integral_const_mul, hEY i hi]
        simp
      _ ≤ p := by nlinarith [sq_nonneg p]
  have h := bernstein_sqrt s hX hXi (show (0 : ℝ) < 1 by norm_num) hu (fun _ => p)
    (fun _ _ => hp₀) (fun i _ => ae_of_all _ (hB i)) hC hV
  simpa [X, Y, f, sum_sub_distrib, nsmul_eq_mul] using h

/-- Finite simultaneous Bernstein bound for a family of mesh events.
The probabilities may vary with the rectangle. -/
theorem bernstein_mesh [IsProbabilityMeasure μ] {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] {Z : ι → Ω → α}
    (s : Finset ι) (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (A : κ → Set α) (hA : ∀ k, MeasurableSet (A k)) (p : κ → ℝ)
    (hp₀ : ∀ k, 0 ≤ p k) (hp₁ : ∀ k, p k ≤ 1)
    (hp : ∀ k, ∀ i ∈ s, μ.real (Z i ⁻¹' A k) = p k)
    {u : ℝ} (hu : 0 < u) :
    μ.real {ω | ∃ k, 2 * Real.sqrt ((s.card : ℝ) * p k * u) + 2 * u ≤
      |(∑ i ∈ s, (A k).indicator (fun _ => (1 : ℝ)) (Z i ω)) - s.card * p k|} ≤
      (Fintype.card κ : ℝ) * (2 * Real.exp (-u)) := by
  let bad (k : κ) : Set Ω := {ω | 2 * Real.sqrt ((s.card : ℝ) * p k * u) + 2 * u ≤
    |(∑ i ∈ s, (A k).indicator (fun _ => (1 : ℝ)) (Z i ω)) - s.card * p k|}
  change μ.real {ω | ∃ k, ω ∈ bad k} ≤ _
  rw [show {ω | ∃ k, ω ∈ bad k} = ⋃ k, bad k by ext; simp]
  exact (measureReal_iUnion_fintype_le bad).trans (by
    simpa [nsmul_eq_mul] using sum_le_sum (fun k (_ : k ∈ univ) =>
      bernstein_count s hZ hind (hA k) (p k) (hp₀ k) (hp₁ k) (hp k) hu))

/-- Extend the mesh inequality to an intervening count. The extra terms use
only the mass gap between the inward and outward rounds. -/
theorem rounded_count {n u δ lo p hi cLo c cHi : ℝ}
    (hn : 0 ≤ n) (hu : 0 ≤ u) (hlo : lo ≤ p) (hhi : p ≤ hi) (hδ : hi - lo ≤ δ)
    (hcLo : cLo ≤ c) (hcHi : c ≤ cHi)
    (hLo : |cLo - n * lo| ≤ 2 * Real.sqrt (n * lo * u) + 2 * u)
    (hHi : |cHi - n * hi| ≤ 2 * Real.sqrt (n * hi * u) + 2 * u)
    (hp : 0 ≤ p) :
    |c - n * p| ≤ 2 * Real.sqrt (n * p * u) + 2 * u + n * δ +
      2 * Real.sqrt (n * δ * u) := by
  have hδ₀ : 0 ≤ δ := by linarith
  have hnδ := mul_nonneg hn hδ₀
  have hsδ := Real.sqrt_nonneg (n * δ * u)
  have hsLo : Real.sqrt (n * lo * u) ≤ Real.sqrt (n * p * u) :=
    Real.sqrt_le_sqrt (by gcongr)
  have hsHi : Real.sqrt (n * hi * u) ≤ Real.sqrt (n * p * u) + Real.sqrt (n * δ * u) := by
    have hbound : n * hi * u ≤ n * p * u + n * δ * u := by
      have h := mul_le_mul_of_nonneg_left (show hi ≤ p + δ by linarith) hn
      have hh := mul_le_mul_of_nonneg_right h hu
      linarith
    refine (Real.sqrt_le_sqrt hbound).trans ?_
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ n * p * u by positivity),
      Real.sq_sqrt (show 0 ≤ n * δ * u by positivity),
      mul_nonneg (Real.sqrt_nonneg (n * p * u)) hsδ]
  have hmLo := mul_le_mul_of_nonneg_left (show p - lo ≤ δ by linarith) hn
  have hmHi := mul_le_mul_of_nonneg_left (show hi - p ≤ δ by linarith) hn
  rw [abs_le] at hLo hHi ⊢
  constructor <;> nlinarith

/-- Simultaneous concentration from a finite mesh and population brackets.
Once the expected count of each bracket gap is at most one, the rounding loss
is absorbed by the linear Bernstein term. -/
theorem bernstein_bracketed [IsProbabilityMeasure μ] {α κ η : Type*}
    [MeasurableSpace α] [Fintype κ] {Z : ι → Ω → α} (s : Finset ι)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (A : κ → Set α) (hA : ∀ k, MeasurableSet (A k)) (p : κ → ℝ)
    (hp₀ : ∀ k, 0 ≤ p k) (hp₁ : ∀ k, p k ≤ 1)
    (hp : ∀ k, ∀ i ∈ s, μ.real (Z i ⁻¹' A k) = p k)
    (R : η → Set α) (q : η → ℝ) (lo hi : η → κ)
    (hR : ∀ r, A (lo r) ⊆ R r ∧ R r ⊆ A (hi r))
    (hq : ∀ r, p (lo r) ≤ q r ∧ q r ≤ p (hi r))
    (hgap : ∀ r, (s.card : ℝ) * (p (hi r) - p (lo r)) ≤ 1)
    {u : ℝ} (hu : 1 ≤ u) :
    μ.real {ω | ∃ r, 2 * Real.sqrt ((s.card : ℝ) * q r * u) + 5 * u <
      |(∑ i ∈ s, (R r).indicator (fun _ => (1 : ℝ)) (Z i ω)) - s.card * q r|} ≤
      (Fintype.card κ : ℝ) * (2 * Real.exp (-u)) := by
  classical
  have hu₀ : 0 < u := lt_of_lt_of_le zero_lt_one hu
  let count (B : Set α) (ω : Ω) : ℝ :=
    ∑ i ∈ s, B.indicator (fun _ => (1 : ℝ)) (Z i ω)
  have hmono {B C : Set α} (hBC : B ⊆ C) (ω : Ω) : count B ω ≤ count C ω := by
    apply sum_le_sum
    intro i _
    by_cases hb : Z i ω ∈ B
    · simp [Set.indicator_of_mem hb, Set.indicator_of_mem (hBC hb)]
    · by_cases hc : Z i ω ∈ C <;> simp [Set.indicator, hb, hc]
  let bad : Set Ω := {ω | ∃ k, 2 * Real.sqrt ((s.card : ℝ) * p k * u) + 2 * u ≤
    |count (A k) ω - s.card * p k|}
  refine (measureReal_mono (μ := μ) (s₂ := bad) ?_).trans (bernstein_mesh s hZ hind A hA p hp₀ hp₁ hp hu₀)
  rintro ω ⟨r, hr⟩
  by_contra hbad
  have hm (k : κ) : |count (A k) ω - s.card * p k| ≤
      2 * Real.sqrt ((s.card : ℝ) * p k * u) + 2 * u :=
    le_of_lt (lt_of_not_ge (fun hk => hbad ⟨k, hk⟩))
  let δ := p (hi r) - p (lo r)
  have h := rounded_count (Nat.cast_nonneg (α := ℝ) s.card) hu₀.le
    (hq r).1 (hq r).2 (show p (hi r) - p (lo r) ≤ δ by rfl)
    (hmono (hR r).1 ω) (hmono (hR r).2 ω) (hm (lo r)) (hm (hi r))
    ((hp₀ (lo r)).trans (hq r).1)
  have hδ : (s.card : ℝ) * δ ≤ 1 := hgap r
  have hsqrt : Real.sqrt ((s.card : ℝ) * δ * u) ≤ u := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hu₀.le, by nlinarith [mul_le_mul_of_nonneg_right hδ hu₀.le,
      mul_le_mul_of_nonneg_right hu hu₀.le]⟩
  change _ < |count (R r) ω - s.card * q r| at hr
  linarith

end GW.LEANEMP
