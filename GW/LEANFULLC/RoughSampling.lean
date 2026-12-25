import GW.LEANFULLC.MidpointIntegral
import GW.LEANFULLC.Preliminary
import GW.LEANINT9.Sampling

/-! The rectangle and preliminary bounds on the same finite sample in S6.3. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANINT9

/-- A single data exception works for the rectangle counts and the four
preliminary bounds of every maximizing interpolation. -/
theorem eventual_rough_sampling_bounds (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (d : Observation) {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J) (hsym : ∀ x u, J (x,u) = J (u,x))
    {M y : ℝ} (hM : 0 ≤ M) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (hnonneg : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 ≤ J p)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hcont : ContinuousAt J (y,y)) (hpos : 0 < J (y,y)) :
    ∃ r > 0, ∀ ε > 0, ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        RectangleCounts μ row ∧ ∀ F ∈ fits row,
          midpointDistance μ F ≤ preliminaryRadius B n ∧
          weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n ∧
          GW.LeanHalv.fitsOn F y r (coarseRadius n) ∧
          (∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, J p * middleEnergy F p) ≤
            32 * preliminaryRadius B n ^ 2) := by
  obtain ⟨r, hr, hball⟩ := eventual_rough_preliminary_balls μ d hJ hμ hM hcap hy hcont hpos
  refine ⟨r, hr, fun ε hε => ?_⟩
  obtain ⟨B, hB, hball⟩ := hball (ε / 2) (half_pos hε)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hball, compact_annular_rectangle_event μ hJ hμ hM hcap (half_pos hε)]
    with n hball hrect
  have hs := sample_exception_of_padded (n := n)
    (good := fun row => ∀ F ∈ fits row, midpointDistance μ F ≤ preliminaryRadius B n ∧
      weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n ∧
      GW.LeanHalv.fitsOn F y r (coarseRadius n)) d μ inferInstance hball
  have hbudget : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  refine (hrect.union hs).mono hbudget.le ?_
  intro row hrow
  refine ⟨hrow.1, fun F hF => ?_⟩
  obtain ⟨hmid, hweight, hcoarse⟩ := hrow.2 F hF
  refine ⟨hmid, hweight, hcoarse, ?_⟩
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmid 2
  exact (midpoint_middle_energy_integral_le μ hJ hsym hnonneg hμ hF.1).2.trans
    (mul_le_mul_of_nonneg_left hsq (by norm_num))

#print axioms eventual_rough_sampling_bounds

end GW.LEANFULLC
