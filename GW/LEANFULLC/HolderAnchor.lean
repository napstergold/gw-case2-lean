import GW.LEANANCH.Cutoff
import GW.LEANFULLC.DirectionalEnergy

/-! The cutoff comparison only needs energy where the cutoff is
supported. -/

open MeasureTheory Set

namespace GW.LEANFULLC

open LEANANC LEANANCH LEANFBALL LEANG1 LEANJ4A LEANMIX LEANUNIF

set_option maxHeartbeats 400000 in
/-- Both anchor weights are supported inside distance `2*D`. Restricting
the row to that set allows the smooth cutoff comparison to use local
unweighted energy. -/
theorem cutoff_anchor_from_local_energy
    {J : ℝ → ℝ → ℝ} {e χ ω : ℝ → ℝ} {y s D M Δ E : ℝ}
    (hs : 0 < s) (hsD : 2*s ≤ D) (hM : 0 ≤ M) (hΔ : 0 ≤ Δ)
    (hχ : ∀ d, χ d ∈ LEANANC.unitInterval) (hω : ∀ d, ω d ∈ LEANANC.unitInterval)
    (hχ₀ : ∀ d ∈ LEANANC.unitInterval, χ d = 0) (hχ₁ : ∀ d, 2 ≤ d → χ d = 1)
    (hω₁ : ∀ d, d ≤ D → ω d = 1) (hω₀ : ∀ d, 2*D < d → ω d = 0)
    (hJcap : ∀ x ∈ LEANANC.unitInterval, |J y x| ≤ M)
    (hlocal : ∀ x ∈ LEANANC.unitInterval, |x-y| ≤ 2*s → |e x| ≤ Δ)
    (hW : MemLp (({x | |x-y| ≤ 2*D} : Set ℝ).indicator e) 2 LEANANC.rowMeasure)
    (hE : Real.sqrt (∫ x, (({x | |x-y| ≤ 2*D} : Set ℝ).indicator e x)^2 ∂LEANANC.rowMeasure) ≤ E)
    (hsharp : Integrable (({x | |x-y| ∈ Icc s D} : Set ℝ).indicator
      (fun x => e x * J y x / |x-y|)) LEANANC.rowMeasure)
    (hcut : Integrable (fun x => e x * cutoffForcing J χ ω y s x) LEANANC.rowMeasure) :
    |sharpAnchor J e y s D - ∫ x, e x * cutoffForcing J χ ω y s x ∂LEANANC.rowMeasure| ≤
      4*M*Δ + (M/D)*E := by
  classical
  let U : Set ℝ := {x | |x-y| ≤ 2*D}
  let m := U.indicator (fun _ => (1 : ℝ))
  let J₀ (z : ℝ) := U.indicator (J z)
  have hsupp : {x | |x-y| ∈ Icc s D} ⊆ U := by
    intro x hx
    change |x-y| ≤ 2*D
    exact hx.2.trans (by linarith)
  have hsq (x : ℝ) : e x * Real.sqrt (m x) = U.indicator e x := by
    by_cases hx : x ∈ U <;> simp [m, hx]
  have hcap (x : ℝ) (hx : x ∈ LEANANC.unitInterval) : |J₀ y x| ≤ M := by
    by_cases h : x ∈ U
    · simpa only [J₀, indicator_of_mem h] using hJcap x hx
    · simpa only [J₀, indicator_of_not_mem h, abs_zero] using hM
  have hw (x : ℝ) (hx : x ∈ LEANANC.unitInterval) : |J₀ y x| ≤ M * Real.sqrt (m x) := by
    by_cases h : x ∈ U
    · simpa [J₀, m, h] using hJcap x hx
    · simp [J₀, m, h]
  have hsharpEq : (({x | |x-y| ∈ Icc s D} : Set ℝ).indicator
      (fun x => e x * J₀ y x / |x-y|)) =
      ({x | |x-y| ∈ Icc s D} : Set ℝ).indicator (fun x => e x * J y x / |x-y|) := by
    funext x
    by_cases hx : x ∈ ({x | |x-y| ∈ Icc s D} : Set ℝ)
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      dsimp only [J₀]
      rw [indicator_of_mem (hsupp hx)]
    · rw [indicator_of_not_mem hx, indicator_of_not_mem hx]
  have hcutEq : (fun x => e x * cutoffForcing J₀ χ ω y s x) =
      fun x => e x * cutoffForcing J χ ω y s x := by
    funext x
    by_cases hx : x ∈ U
    · simp [cutoffForcing, J₀, hx]
    · have hd : 2*D < |x-y| := lt_of_not_ge hx
      simp [cutoffForcing, hω₀ _ hd]
  have h := cutoff_to_sharp_anchor (J := J₀) (m := m) hs hsD hM hM hΔ
    hχ hω hχ₀ hχ₁ hω₁ hcap hw hlocal (by simpa only [hsq] using hW)
    (by simpa only [hsq] using hE) (by rwa [hsharpEq]) (by rwa [hcutEq])
  unfold sharpAnchor at h ⊢
  rw [hsharpEq, hcutEq] at h
  exact h

/-- Use the weighted fitting ball to bound the energy on the support
of the outer cutoff. -/
theorem cutoff_supported_energy_of_weighted_ball
    (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J) {K E c y D : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    {F : ℝ → ℝ} (hF : ValidCDF F) (hE : weightedError (twoVisitDesign μ) F ≤ E)
    (hc : 0 < c) (hD : 0 ≤ D) (hlo : 0 < y-2*D) (hhi : y+2*D < 1)
    (hfloor : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc (y-2*D) (y+2*D)),
      c ≤ visitWeight J x) :
    let W := ({x | |x-y| ≤ 2*D} : Set ℝ).indicator (fun x => F x - x)
    MemLp W 2 LEANANC.rowMeasure ∧ Real.sqrt (∫ x, (W x)^2 ∂LEANANC.rowMeasure) ≤ E / Real.sqrt c := by
  intro W
  let U := Icc (y-2*D) (y+2*D)
  let e (x : ℝ) := F x - x
  have hU : {x : ℝ | |x-y| ≤ 2*D} = U := by
    ext x
    simp only [mem_setOf_eq, U, mem_Icc, abs_le]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hW : W = U.indicator e := by unfold W; rw [hU]
  have hinside : U ⊆ Ioo 0 1 := fun _ hx =>
    ⟨hlo.trans_le hx.1, hx.2.trans_lt hhi⟩
  have hsub : U ⊆ LEANANC.unitInterval := hinside.trans Ioo_subset_Icc_self
  have hmeas : MeasurableSet U := measurableSet_Icc
  have hw : Measurable W := by
    rw [hW]
    exact (hF.1.measurable.sub measurable_id).indicator hmeas
  have hwBound (x : ℝ) : ‖W x‖ ≤ 1 := by
    by_cases hx : x ∈ U
    · rw [hW, indicator_of_mem hx, Real.norm_eq_abs, abs_le]
      have ht := hinside hx
      exact ⟨by dsimp [e]; linarith [(hF.2 x ht).1,ht.2],
        by dsimp [e]; linarith [(hF.2 x ht).2,ht.1]⟩
    · simp [hW, hx]
  haveI := unit_row_probability
  refine ⟨MemLp.of_bound hw.aestronglyMeasurable 1 (ae_of_all _ hwBound), ?_⟩
  have hpow : (fun x => W x ^ 2) = U.indicator (fun x => e x ^ 2) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hW, hx]
  have hmeq : LEANANC.rowMeasure.restrict U = volume.restrict U := by
    unfold LEANANC.rowMeasure
    rw [Measure.restrict_restrict hmeas, inter_eq_left.mpr hsub]
  have hle : y-2*D ≤ y+2*D := by linarith
  rw [hpow, integral_indicator hmeas, hmeq]
  change Real.sqrt (∫ x in Icc (y-2*D) (y+2*D), e x ^ 2) ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  exact interval_energy_of_local_floor μ hJ hμ hK hcap hF hE hc hle
    (Ioc_subset_Icc_self.trans hinside) (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hfloor)

#print axioms cutoff_supported_energy_of_weighted_ball
#print axioms cutoff_anchor_from_local_energy

end GW.LEANFULLC
