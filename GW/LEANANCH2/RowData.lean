import GW.LEANANCH2.SmallRows

open MeasureTheory Set
open scoped NNReal

namespace GW.LEANANCH2

open LEANANC LEANANCH LEANQR LEANUNIF

open private ordered_mem ordered_dist from GW.LEANUNIF.Energy

private abbrev I := Icc (0 : ℝ) 1

/-- Assemble the anchor's weighted rows from the compact density, upper
curvature on its two half-rows, and closed-interval derivative data. -/
theorem anchor_rows_of_derivatives {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hJ₀ : ∀ p, 0 ≤ J p) {K : ℝ≥0} (hK : 0 < (K : ℝ))
    (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    {C P : ℝ} (hC : 0 ≤ C)
    (hcurv : ∀ x ∈ I,
      ConcaveOn ℝ (Icc 0 x) (fun t => symmetricRow J x t-C*t^2) ∧
      ConcaveOn ℝ (Icc x 1) (fun t => symmetricRow J x t-C*t^2))
    {β' : ℝ → ℝ}
    (hb : ∀ x ∈ I, HasDerivWithinAt
      (anchorBeta (symmetricRow J) (upperMass (symmetricRow J)) (lowerMass (symmetricRow J)))
      (β' x) I x)
    (hbc : ContinuousOn β' I) (hbp : ∀ x ∈ I, |β' x| ≤ P)
    {dS : ℝ → ℝ → ℝ} {B : ℝ≥0}
    (hd : ∀ x ∈ I, ∀ v ∈ I, v ≠ x →
      HasDerivWithinAt (fun z => symmetricRow J z v) (dS x v) I x)
    (hdm : ∀ x ∈ I, AEStronglyMeasurable (dS x) rowMeasure)
    (hdb : ∀ x ∈ I, ∀ v ∈ I, v ≠ x → |dS x v| ≤ B)
    (hdc : ∀ x ∈ I, ∀ v ∈ I, v ≠ x → ContinuousWithinAt (fun z => dS z v) I x) :
    let S := symmetricRow J
    let m := fun x => ∫ v, S x v ∂rowMeasure
    AnchorRows S (upperMass S) (lowerMass S) m (fun x v => dS x v * GW.q v) β'
      K K B P (max (Real.sqrt (4*K)) ((K:ℝ)+8+2*C)) (Real.sqrt K) := by
  let S := symmetricRow J
  let m (x : ℝ) := ∫ v, S x v ∂rowMeasure
  let C' := max (Real.sqrt (4*K)) ((K:ℝ)+8+2*C)
  have h₀ (x v : ℝ) : 0 ≤ S x v := hJ₀ _
  have h₁ (x v : ℝ) (hx : x ∈ I) (hv : v ∈ I) : S x v ≤ K :=
    hcap _ (ordered_mem hx hv)
  have hsym (x v : ℝ) : S x v = S v x :=
    congrArg J (Prod.ext (min_comm x v) (max_comm x v))
  have hq₀ {v : ℝ} (hv : v ∈ I) : 0 ≤ GW.q v :=
    mul_nonneg hv.1 (sub_nonneg.mpr hv.2)
  have hq₁ {v : ℝ} (hv : v ∈ I) : GW.q v ≤ 1 :=
    (mul_le_of_le_one_right hv.1 (by linarith [hv.1])).trans hv.2
  have hlip (x : ℝ) (hx : x ∈ I) : LipschitzOnWith K (S x) I := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.dist_eq]
    exact (hLip _ (ordered_mem hx hu) _ (ordered_mem hx hv)).trans
      (mul_le_mul_of_nonneg_left (ordered_dist x u v) K.2)
  have hi (x : ℝ) (hx : x ∈ I) : Integrable (S x) rowMeasure := by
    have hf : Measurable (S x) :=
      hJ.comp ((measurable_const.min measurable_id).prodMk (measurable_const.max measurable_id))
    letI := unit_row_probability
    apply (integrable_const (K : ℝ)).mono' hf.aestronglyMeasurable
    exact ae_mem_interval.mono fun v hv => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (h₀ x v)] using h₁ x v hx hv
  have hm (x : ℝ) : 0 ≤ m x := integral_nonneg (h₀ x)
  have hmcap (x : ℝ) (hx : x ∈ I) : m x ≤ K := by
    letI := unit_row_probability
    calc
      _ ≤ ∫ _ : ℝ, (K : ℝ) ∂rowMeasure := integral_mono_ae (hi x hx) (integrable_const _)
        (ae_mem_interval.mono fun v hv => h₁ x v hx hv)
      _ = K := by simp
  have hbeta (x : ℝ) (hx : x ∈ I) := compact_beta_bounds hx (hi x hx) (fun v _ => h₀ x v)
  change AnchorRows S (upperMass S) (lowerMass S) m (fun x v => dS x v * GW.q v) β'
    K K B P C' (Real.sqrt K)
  refine ⟨fun x hx => (hbeta x hx).1, hb, hbc, hbp, fun x _ => hm x,
    fun x hx => (hlip x hx).continuousOn, fun _ _ => add_comm _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [abs_of_nonneg (hbeta x hx).1]
    exact (hbeta x hx).2
  · intro x hx
    rw [abs_of_nonneg (hbeta x hx).1]
    exact (hbeta x hx).2.trans (by
      have hh := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hmcap x hx)) (Real.sqrt_nonneg (m x))
      rw [Real.mul_self_sqrt (hm x)] at hh
      exact hh)
  · intro x hx v hv
    exact ⟨mul_nonneg (h₀ x v) (hq₀ hv),
      (mul_le_of_le_one_right (h₀ x v) (hq₁ hv)).trans (h₁ x v hx hv)⟩
  · intro v hv
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg (hq₀ hv)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hq₁ hv)).trans
      (by
        rw [hsym x v, hsym z v, ← Real.dist_eq]
        exact (hlip v hv).dist_le_mul x hx z hz)
  · intro x hx v hv hne
    exact (hd x hx v hv hne).mul_const _
  · intro x hx
    exact (hdm x hx).mul (continuous_id.mul (continuous_const.sub continuous_id)).aestronglyMeasurable
  · intro x hx v hv hne
    rw [abs_mul, abs_of_nonneg (hq₀ hv)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hq₁ hv)).trans (hdb x hx v hv hne)
  · intro x hx v hv hne
    exact (hdc x hx v hv hne).mul continuousWithinAt_const
  · intro x hx v hv
    rw [abs_of_nonneg (mul_nonneg (h₀ x v) (hq₀ hv))]
    have h := compact_row_sqrt_bound hJ hJ₀ hK hcap hLip hx hv
    rw [visit_weight_eq_mass hJ₀] at h
    exact ((mul_le_of_le_one_right (h₀ x v) (hq₁ hv)).trans h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · intro x hx v hv
    obtain ⟨h₁,h₂⟩ := hcurv x hx
    have h := compact_small_row_bound hJ hJ₀ hK hC hcap hLip hx hv h₁ h₂
    rw [visit_weight_eq_mass hJ₀] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (hm x) _))

#print axioms anchor_rows_of_derivatives

end GW.LEANANCH2
