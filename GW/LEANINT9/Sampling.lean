import GW.LEANUNIF.Main
import GW.LEANFBALL2.Handoff

/-! Fit and rectangle exceptions on the same finite sample as the Chernoff theorem. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANINT9

open LEANG1 LEANG3 LEANMIX LEANJ4A LEANFBALL LEANFBALL2
open LEANC3 (taggedObservation measurable_taggedObservation)

noncomputable section

/-- The remaining preliminary comparison on the original marked sample.
The margin predicate already includes the reflected fit and row. -/
def HalvingEvent (μ : Measure (Schedule 1)) (y D : ℝ) : Prop :=
  ∀ B > 0, ∃ K > 0, ∀ ε > 0, ∀ᶠ n in atTop,
    Except (sampleLaw μ id n) (ENNReal.ofReal ε)
      (fun row => HalvingMargins (twoVisitDesign μ) y (8*D) B K row)

def RectangleCounts (μ : Measure (Schedule 1)) {n : ℕ} (row : Sample n) : Prop :=
  let P := (observationLaw μ id).map taggedObservation
  let u := 20*Real.log ((n:ℝ)+1)
  ∀ R : LEANEMP2.TaggedRectangle 3,
    |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (taggedObservation (row i))) -
      n * P.real R.event| ≤ 2 * Real.sqrt (n * P.real R.event * u) + 5*u

/-- All annular boxes use the same rectangle exception, regardless of the
continuum of test radii or the choice of maximizing fit. -/
theorem compact_annular_rectangle_event (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : 0 ≤ K) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Except (sampleLaw μ id n) (ENNReal.ofReal ε)
      (fun row => RectangleCounts μ row) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hb : Tendsto (fun n : ℕ => 12 / ((n:ℝ)+1)^4) atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop (α := ℝ) (by decide : (4:ℕ) ≠ 0)).comp
      (tendsto_atTop_add_const_right _ 1 ht)).inv_tendsto_atTop
    simpa only [div_eq_mul_inv, mul_zero] using h.const_mul (12:ℝ)
  obtain ⟨hx, hy⟩ := LEANC3.compact_marked_strip_bounds μ hJ hμ hK hcap
  filter_upwards [eventually_gt_atTop (0:ℕ), ht.eventually_ge_atTop (max 1 (8*K)),
    hb.eventually_le_const hε] with n hn hsize hbudget
  letI := sampleLaw_probability μ validCDF_id n
  letI := observationLaw_probability μ validCDF_id
  letI := isProbabilityMeasure_map (μ := observationLaw μ id) measurable_taggedObservation.aemeasurable
  obtain ⟨hind, hlaw⟩ := LEANH1.sample_iid μ n
  have hmap (i : Fin n) :
      (sampleLaw μ id n).map (fun w => taggedObservation (w i)) =
        (observationLaw μ id).map taggedObservation := by
    change (sampleLaw μ id n).map (taggedObservation ∘ fun w : Sample n => w i) = _
    rw [← Measure.map_map measurable_taggedObservation (measurable_pi_apply i), hlaw i]
  have hlarge : 8*K ≤ (n:ℝ)^3 :=
    (le_max_right _ _).trans (hsize.trans (le_self_pow₀ ((le_max_left (1:ℝ) (8*K)).trans hsize) (by decide)))
  exact (rectangle_exception
    (fun i => measurable_taggedObservation.comp (measurable_pi_apply i))
    (hind.comp (fun _ => taggedObservation) (fun _ => measurable_taggedObservation))
    hmap hn K hK hlarge hx hy).mono (ENNReal.ofReal_le_ofReal (by norm_num; exact hbudget)) (fun _ h => h)

/-- The local fitting radius needed by LEANUNIF is one eighth of the
preliminary halving radius. A right-hand rectangle gives the required
lower bound for the visited-coordinate measure. -/
theorem fitting_event_of_halving (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (d : Observation) {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y D κ : ℝ} (hK : 0 ≤ K) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ K)
    (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y-18*D) (hhi : y+18*D < 1)
    (hpositive : ∀ p ∈ Icc (y-18*D) (y+18*D) ×ˢ Icc (y-18*D) (y+18*D), κ ≤ J p)
    (hmargins : HalvingEvent μ y D) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∃ BLoc > 0, ∀ᶠ n in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) y D B BLoc n F) := by
  have htwo : ∀ k ≠ 1, twoVisitDesign μ k = 0 := fun _ hk => twoVisitDesign_at_other μ hk
  have hprob : IsProbabilityMeasure (twoVisitDesign μ 1) := by simpa using
    (inferInstance : IsProbabilityMeasure μ)
  have hpair : ((twoVisitDesign μ) 1).map visitPair = originalDesign 0 1 J := by simpa using hμ
  have hlower := compact_row_lower (twoVisitDesign μ) htwo hpair
    (a := y-2*(8*D)) (b := y+2*(8*D)) (c := y+17*D) (d := y+18*D)
    (by linarith) (by linarith) (by linarith) hhi hκ
    (fun p hp => hpositive p
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
       ⟨by linarith [hp.2.1], hp.2.2.le⟩⟩)
  obtain ⟨B, hB, BLoc, hBLoc, hevent⟩ := fitting_balls_for_peeling d (twoVisitDesign μ)
    hprob htwo hJ hpair hK hcap (show 0 < 8*D by positivity)
    (mul_pos hκ (by linarith : 0 < (y+18*D)-(y+17*D))) hlower
    (by simpa only [twoVisitDesign_at_one, HalvingEvent] using hmargins) ε hε
  refine ⟨B, hB, BLoc, hBLoc, ?_⟩
  filter_upwards [hevent] with n h
  have h := sample_exception_of_padded (n := n)
    (good := fun row => ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) y (8*D/8) B BLoc n F)
    d (twoVisitDesign μ 1) hprob h
  simpa only [twoVisitDesign_at_one, show 8*D/8 = D by ring] using h

#print axioms compact_annular_rectangle_event
#print axioms fitting_event_of_halving

end
end GW.LEANINT9
