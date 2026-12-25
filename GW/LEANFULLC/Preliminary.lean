import GW.LEANFBALL.FittingBalls
import GW.LEANFULLC.VisitGeometry

/-! The preliminary balls used before the signed annular argument in S6.3. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANINT2 LEANJ4A LEANFBALL

/-- A Hölder bound on a positive-width strip suffices for continuity at an
interior diagonal point. -/
theorem continuousAt_holder_diagonal {J : ℝ × ℝ → ℝ} {C γ : ℝ≥0} {y δ : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hγ : 0 < γ)
    (hJ : HolderOnWith C γ J (diagonalStrip δ)) : ContinuousAt J (y,y) := by
  let U := (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∩ {p : ℝ × ℝ | |p.2 - p.1| < δ}
  have hU : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).inter
    (isOpen_lt (continuous_snd.sub continuous_fst).abs continuous_const)
  have hyU : (y,y) ∈ U := ⟨⟨hy, hy⟩, by simpa using hδ⟩
  have hsubset : U ⊆ diagonalStrip δ := fun _ hp =>
    ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩, (show _ < δ from hp.2).le⟩
  exact (hJ.continuousOn hγ).continuousAt (mem_of_superset (hU.mem_nhds hyU) hsubset)

/-- The preliminary midpoint, weighted and coarse interior bounds hold on
one measurable exception for the whole maximizing fibre. -/
theorem eventual_rough_preliminary_balls (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (d : Observation) {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J) {M y : ℝ} (hM : 0 ≤ M)
    (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousAt J (y,y)) (hpos : 0 < J (y,y)) :
    ∃ r > 0, ∀ ε > 0, ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (rowProbability d μ inferInstance n : Measure Outcomes) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ fits (samplePrefix n ω), midpointDistance μ F ≤ preliminaryRadius B n ∧
          weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n ∧
          GW.LeanHalv.fitsOn F y r (coarseRadius n)) := by
  let design := twoVisitDesign μ
  have hprob : IsProbabilityMeasure (design 1) := by
    simpa only [design, twoVisitDesign_at_one] using ‹IsProbabilityMeasure μ›
  have htwo : ∀ j ≠ 1, design j = 0 := fun _ hj => twoVisitDesign_at_other μ hj
  have hpair : (design 1).map visitPair = originalDesign 0 1 J := by
    simpa only [design, twoVisitDesign_at_one] using hμ
  obtain ⟨r, hr, hcoarse⟩ := eventual_compact_coarse_fitting_balls d design hprob htwo
    hJ hpair hM hcap hy hcont hpos
  refine ⟨r, hr, fun ε hε => ?_⟩
  obtain ⟨A, hA, hcoarse⟩ := hcoarse (ε / 2) (half_pos hε)
  obtain ⟨D, hD, hmid⟩ := eventual_compact_preliminary_ball d μ inferInstance hJ hμ hM hcap (half_pos hε)
  let B := max (Real.sqrt 128 * A) D
  refine ⟨B, hD.trans_le (le_max_right _ _), ?_⟩
  filter_upwards [hmid, hcoarse, eventually_gt_atTop (1 : ℕ)] with n hmid hcoarse hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn.le
  have hlog := Real.log_nonneg hn'
  have hnonneg : 0 ≤ preliminaryRadius A n := by
    unfold preliminaryRadius
    positivity
  have hmono {a b : ℝ} (hab : a ≤ b) : preliminaryRadius a n ≤ preliminaryRadius b n := by
    unfold preliminaryRadius
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab (by positivity)) (by positivity)
  have hbudget : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  refine (hmid.union (by simpa only [design, twoVisitDesign_at_one] using hcoarse)).mono hbudget.le ?_
  intro ω hω F hF
  obtain ⟨hweight, hlocal⟩ := hω.2 F hF
  refine ⟨(hω.1 F hF).trans (hmono (le_max_right _ _)), ?_, hlocal⟩
  have hw : weightedError design F ≤ preliminaryRadius (Real.sqrt 128 * A) n := by
    simpa only [preliminaryRadius, mul_assoc] using weightedError_le hnonneg hweight
  exact hw.trans (hmono (le_max_left _ _))

#print axioms continuousAt_holder_diagonal
#print axioms eventual_rough_preliminary_balls

end GW.LEANFULLC
