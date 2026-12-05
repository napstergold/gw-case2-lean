import GW.LEANC3.Smoothing
import GW.LEANANCH.Scales

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace GW.LEANANCH

open GW.LEANANC (anchorBeta anchorOperator infoOnProduct lowerMass upperMass rowMeasure)
open GW (q)

abbrev I := Icc (0 : ℝ) 1

/-- The signed forcing at center `y`, with the lower cutoff rescaled by `s`. -/
noncomputable def cutoffForcing (J : ℝ → ℝ → ℝ) (χ ω : ℝ → ℝ)
    (y s x : ℝ) : ℝ :=
  J y x / |x - y| * χ (|x - y| / s) * ω |x - y|

/-- The forcing is supported in the positive-row neighborhood and can be
bounded against the multiplication coefficient even when other rows vanish. -/
theorem cutoff_forcing_bounds
    {J : ℝ → ℝ → ℝ} {β m χ ω : ℝ → ℝ} {y s D b M : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hM : 0 ≤ M)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I)
    (hχ0 : ∀ d ∈ I, χ d = 0) (hω0 : ∀ d, 2 * D ≤ d → ω d = 0)
    (hJ : ∀ x ∈ I, |J y x| ≤ M)
    (hβ : ∀ x ∈ I, 0 ≤ β x) (hβm : ∀ x ∈ I, β x ≤ m x)
    (hlocal : ∀ x ∈ I, |x - y| ≤ 2 * D → b ≤ β x) :
    (∀ x ∈ I, |cutoffForcing J χ ω y s x| ≤ (M / b / s) * β x) ∧
      ∀ r ≤ b, ∀ x ∈ I, m x < r → cutoffForcing J χ ω y s x = 0 := by
  have hnear (x : ℝ) (hx : |x - y| ≤ s) : cutoffForcing J χ ω y s x = 0 := by
    rw [cutoffForcing, hχ0 _ ⟨by positivity, (div_le_iff₀ hs).mpr (by simpa using hx)⟩]
    ring
  have hfar (x : ℝ) (hx : 2 * D ≤ |x - y|) : cutoffForcing J χ ω y s x = 0 := by
    simp [cutoffForcing, hω0 _ hx]
  constructor
  · intro x hx
    by_cases hn : |x - y| ≤ s
    · rw [hnear x hn, abs_zero]
      exact mul_nonneg (by positivity) (hβ x hx)
    by_cases hf : 2 * D ≤ |x - y|
    · rw [hfar x hf, abs_zero]
      exact mul_nonneg (by positivity) (hβ x hx)
    have hχn := (hχ (|x - y| / s)).1
    rw [cutoffForcing, abs_mul, abs_mul, abs_div, abs_abs,
      abs_of_nonneg (hχ _).1, abs_of_nonneg (hω _).1]
    calc
      _ ≤ (|J y x| / |x - y|) * χ (|x - y| / s) :=
        mul_le_of_le_one_right (by positivity) (hω _).2
      _ ≤ |J y x| / |x - y| := mul_le_of_le_one_right (by positivity) (hχ _).2
      _ ≤ M / s := div_le_div₀ hM (hJ x hx) hs (le_of_not_ge hn)
      _ = (M / b / s) * b := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlocal x hx (le_of_not_ge hf)) (by positivity)
  · intro r hr x hx hm
    exact hfar x (le_of_not_ge fun hd => not_lt_of_ge
      (hr.trans ((hlocal x hx hd).trans (hβm x hx))) hm)

/-- Uniform coefficient data for the regularized anchor. The two weighted
row bounds are the manuscript's equation (2) applied to the jump kernel. -/
structure AnchorRows (J : ℝ → ℝ → ℝ) (s₀ s₁ m : ℝ → ℝ)
    (dw : ℝ → ℝ → ℝ) (β' : ℝ → ℝ) (A L B : ℝ≥0) (P C W : ℝ) : Prop where
  beta_nonneg : ∀ x ∈ I, 0 ≤ anchorBeta J s₀ s₁ x
  beta_deriv : ∀ x ∈ I, HasDerivWithinAt (anchorBeta J s₀ s₁) (β' x) I x
  beta_deriv_cont : ContinuousOn β' I
  beta_deriv_bound : ∀ x ∈ I, |β' x| ≤ P
  mass_nonneg : ∀ x ∈ I, 0 ≤ m x
  row_cont : ∀ x ∈ I, ContinuousOn (J x) I
  balance : ∀ x ∈ I, s₀ x + lowerMass J x = s₁ x + upperMass J x
  beta_mass : ∀ x ∈ I, |anchorBeta J s₀ s₁ x| ≤ m x
  beta_weighted : ∀ x ∈ I, |anchorBeta J s₀ s₁ x| ≤ W * Real.sqrt (m x)
  jump_range : ∀ x ∈ I, ∀ v ∈ I, J x v * q v ∈ Icc (0 : ℝ) A
  jump_lipschitz : ∀ v ∈ I, LipschitzOnWith L (fun x => J x v * q v) I
  jump_deriv : ∀ x ∈ I, ∀ v ∈ I, v ≠ x →
    HasDerivWithinAt (fun y => J y v * q v) (dw x v) I x
  jump_deriv_measurable : ∀ x ∈ I, AEStronglyMeasurable (dw x) rowMeasure
  jump_deriv_bound : ∀ x ∈ I, ∀ v ∈ I, v ≠ x → |dw x v| ≤ (B : ℝ)
  jump_deriv_cont : ∀ x ∈ I, ∀ v ∈ I, v ≠ x →
    ContinuousWithinAt (fun y => dw y v) I x
  jump_weighted : ∀ x ∈ I, ∀ v ∈ I, |J x v * q v| ≤ C * Real.sqrt (m x)
  jump_small_row : ∀ x ∈ I, ∀ v ∈ I, |J x v * q v| ≤ C * (m x) ^ (2 / 3 : ℝ)

/-- Solve the regularized problem at the manuscript scales and feed the
solution directly into the quantitative smoothing theorem. -/
theorem quantitative_anchor_witness :
    ∃ H : ℝ, 0 ≤ H ∧ ∀
    {J dw : ℝ → ℝ → ℝ} {s₀ s₁ m β' g g' : ℝ → ℝ} {A L B : ℝ≥0}
    {P C W G F s : ℝ},
    AnchorRows J s₀ s₁ m dw β' A L B P C W →
    0 ≤ P → 0 ≤ C → 0 ≤ W → 0 ≤ G → 0 ≤ F →
    0 < s → s ≤ 1 → s * Real.log (2 / s ^ 60) ≤ 1 →
    (∀ x ∈ I, HasDerivWithinAt g (g' x) I x) →
    ContinuousOn g' I →
    (∀ x ∈ I, |g' x| ≤ G / s ^ 2) →
    (∀ x ∈ I, |g x| ≤ (F / s) * anchorBeta J s₀ s₁ x) →
    (∀ x ∈ I, m x < s ^ 24 → g x = 0) →
    ∃ u : ℝ → ℝ, ContDiff ℝ 3 (fun x => q x * u x) ∧
      q 0 * u 0 = 0 ∧ q 1 * u 1 = 0 ∧
      (∀ j ≤ 3, ∀ x ∈ I, |iteratedDeriv j (fun x => q x * u x) x| ≤ H * F / s ^ 181) ∧
      ∀ x ∈ I, |infoOnProduct J s₀ s₁ u x - g x| ≤
        (F * s ^ 11 + 4 * C * F * s ^ 3 * Real.log (2 / s ^ 60) +
          (G + P * F + 4 * B * F) * s ^ 34 * (W + 6 * C * Real.log (2 / s ^ 60))) *
        Real.sqrt (m x) := by
  obtain ⟨H, hH, hsmooth⟩ := LEANC3.exists_quantitative_weighted_anchor_test
  refine ⟨H, hH, ?_⟩
  intro J dw s₀ s₁ m β' g g' A L B P C W G F s rows hP hC hW hG hF hs hs1 hlog
    hg' hgc hgb hg hsmall
  let K : ℝ≥0 := ⟨(G + P * F + 4 * B * F) / s ^ 26, by positivity⟩
  have hlip : (G / s ^ 2 + P * (F / s) + 4 * B * (F / s) * Real.log (2 / s ^ 60)) /
      s ^ 24 ≤ K := by
    change _ ≤ (G + P * F + 4 * B * F) / s ^ 26
    rw [show s ^ 26 = s ^ 2 * s ^ 24 by ring, ← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (le_div_iff₀ (by positivity : 0 < s ^ 2)).mpr
    have hsplit : (G / s ^ 2 + P * (F / s) + 4 * B * (F / s) * Real.log (2 / s ^ 60)) * s ^ 2 =
        G + P * F * s + (4 * B * F) * (s * Real.log (2 / s ^ 60)) := by
      field_simp [hs.ne']
      ring
    rw [hsplit]
    exact add_le_add
      (add_le_add_left (mul_le_of_le_one_right (mul_nonneg hP hF) hs1) G)
      (mul_le_of_le_one_right (by positivity) hlog)
  have hj (x : ℝ) (hx : x ∈ I) :
      ContinuousOn (fun v => J x v * q v) I :=
    (rows.row_cont x hx).mul (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨f, hf, hfb, heq⟩ := LEANTILT2.exists_bounded_lipschitz_ridge_solution
    (pow_pos hs 60) (pow_le_one₀ hs.le hs1) (pow_pos hs 24) (div_nonneg hF hs.le)
    rows.beta_nonneg rows.beta_deriv hg' rows.beta_deriv_cont hgc hj rows.jump_range
    rows.jump_lipschitz rows.jump_deriv rows.jump_deriv_measurable rows.jump_deriv_bound
    rows.jump_deriv_cont hg rows.beta_deriv_bound hgb hlip
  obtain ⟨u, huc, hu0, hu1, hub, hur⟩ := hsmooth hs hs1 (pow_pos hs 24)
    (div_nonneg hF hs.le) hC hW hf rows.mass_nonneg hfb rows.row_cont rows.balance
    rows.beta_mass rows.beta_weighted rows.jump_weighted rows.jump_small_row hsmall
    (fun x hx => by rw [heq x hx]; unfold anchorOperator; ring)
  refine ⟨u, huc, hu0, hu1, ?_, ?_⟩
  · intro j hj x hx
    exact (hub j hj x hx).trans_eq (by rw [← mul_div_assoc, div_div, show s ^ 181 = s * s ^ 180 by ring])
  · intro x hx
    refine (hur x hx).trans_eq ?_
    rw [(anchor_ridge_powers hs).1, (anchor_ridge_powers hs).2]
    dsimp [K]
    field_simp [hs.ne']
    ring

#print axioms cutoff_forcing_bounds
#print axioms quantitative_anchor_witness

end GW.LEANANCH
