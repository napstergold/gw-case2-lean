import GW.LEANINT9.Joint
import GW.LEANHALV2.Main

/-! Compact-design Chernoff limit with the two residual signed sampling
estimates made explicit. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANINT9

open LEANG1 LEANMIX LEANJ4A LEANJ4C LEANJ5B LEANUNIF LEANG5 LEANINT3 LEANH4

noncomputable section

/-- The signed exterior bound during preliminary halving. Oracle
concentration, cut rounding, discarded counts and damping are already
discharged by LEANHALV2. -/
def PreliminaryExteriorEvent (μ : Measure (Schedule 1)) (y D κ : ℝ) : Prop :=
  ∀ B > 0, ∀ K ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop, ∀ row : Sample n,
    LEANTERM.RectangleCounts (observationLaw μ id) row (20*Real.log ((n:ℝ)+1)) →
    LEANTERM.RectangleCounts (observationLaw (μ.map reverseVisits) id) (reflectSample row)
      (20*Real.log ((n:ℝ)+1)) →
    LEANHALV2.PreliminaryExterior (twoVisitDesign μ) y (8*D) B K (κ*(1/20:ℝ)/384) row

/-- The compact positive diagonal supplies all the spatial parameters in
the preliminary and final switches. -/
theorem compact_window_of_positive_diagonal {J : ℝ × ℝ → ℝ} {y : ℝ}
    (hy : y ∈ Ioo (0:ℝ) 1) (hc : ContinuousAt J (y,y)) (hdiag : 0 < J (y,y)) :
    ∃ D > 0, ∃ κ > 0, 0 < y-18*D ∧ y+18*D < 1 ∧
      ∀ p ∈ Icc (y-18*D) (y+18*D) ×ˢ Icc (y-18*D) (y+18*D), κ ≤ J p := by
  let κ := J (y,y)/2
  have hκ : 0 < κ := half_pos hdiag
  obtain ⟨η,hη,hclose⟩ := Metric.continuousAt_iff.mp hc κ hκ
  let D := min η (min y (1-y))/36
  have hD : 0 < D := div_pos (lt_min hη (lt_min hy.1 (sub_pos.mpr hy.2))) (by norm_num)
  have hDη : 18*D < η := by dsimp [D]; linarith [min_le_left η (min y (1-y))]
  have hlo : 0 < y-18*D := by
    dsimp [D]
    linarith [hy.1,(min_le_right η (min y (1-y))).trans (min_le_left y (1-y))]
  have hhi : y+18*D < 1 := by
    dsimp [D]
    linarith [hy.2,(min_le_right η (min y (1-y))).trans (min_le_right y (1-y))]
  refine ⟨D,hD,κ,hκ,hlo,hhi,?_⟩
  intro p hp
  have hpη : dist p (y,y) < η := by
    change max (dist p.1 y) (dist p.2 y) < η
    rw [max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨(abs_le.mpr ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩).trans_lt hDη,
      (abs_le.mpr ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩).trans_lt hDη⟩
  have h := Real.dist_eq (J p) (J (y,y)) ▸ hclose hpη
  linarith [(abs_lt.mp h).1, show κ = J (y,y)/2 from rfl]

/-- Apply the two-orientation lattice theorem on the original sample.
Its only residual assumption is the signed exterior predicate. -/
theorem halving_event_of_preliminary_exterior
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y D κ : ℝ} (hJ₀ : ∀ p, 0 ≤ J p) (hcap : ∀ p, |J p| ≤ K)
    (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y-18*D) (hhi : y+18*D < 1)
    (hpositive : ∀ p ∈ Icc (y-18*D) (y+18*D) ×ˢ Icc (y-18*D) (y+18*D), κ ≤ J p)
    (hexterior : PreliminaryExteriorEvent μ y D κ) : HalvingEvent μ y D := by
  intro B hB
  let design := twoVisitDesign μ
  letI : IsProbabilityMeasure (design 1) := by
    simpa [design] using (inferInstance : IsProbabilityMeasure μ)
  have hpair : (design 1).map visitPair = originalDesign 0 1 J := by simpa [design] using hμ
  have h := LEANHALV2.eventual_halving_margins_of_signed_exterior design hJ hpair
    (q := 4*D) (D := D) (y := y) (r := 8*D) (B := B)
    hJ₀ hcap hκ (by positivity) hD (by linarith) (by positivity) (by linarith)
    (by linarith) (by linarith)
    (fun t ht v hv _ => hpositive (t,v)
      ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,⟨by linarith [hv.1],by linarith [hv.2]⟩⟩)
    (by simpa only [design, twoVisitDesign_at_one] using hexterior B hB)
  simpa only [design, twoVisitDesign_at_one] using h

private def paddingObservation : Observation :=
  (⟨fun i => ((i.val:ℝ)+1)/3, ⟨by
      intro i j hij
      have h : (i.val:ℝ) < j.val := by exact_mod_cast hij
      linarith, by intro i; fin_cases i <;> norm_num⟩⟩, 0)

/-- The compact-design Chernoff limit for the measurable maximizing
representative. The positive window is chosen from the density; its
remaining signed preliminary estimate and polynomial anchor are explicit. -/
theorem compact_design_limit
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀,t₀))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {K : ℝ} (hK : 0 < K)
    (hJ₀ : ∀ p, 0 ≤ J p) (hbound : ∀ p, |J p| ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q) :
    let y := cdf ν t₀
    let μ := compactScheduleLaw a b k (cdf ν)
    μ.map visitPair = originalDesign 0 1 J →
    ContinuousAt J (y,y) → 0 < J (y,y) →
    (∀ D > 0, ∀ κ > 0, 0 < y-18*D → y+18*D < 1 →
      (∀ p ∈ Icc (y-18*D) (y+18*D) ×ˢ Icc (y-18*D) (y+18*D), κ ≤ J p) →
      PreliminaryExteriorEvent μ y D κ ∧ AnchorEvent μ J y D) →
    let hvalue (n : ℕ) : Measurable (fun s : Sample n => LEANH4.representative s y) :=
      LEANH4.measurable_representative.comp (measurable_id.prodMk measurable_const)
    let scaled := fun (n : ℕ) s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (LEANH4.representative s y - y)
    let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
    letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨sampleLaw μ id n, sampleLaw_probability μ validCDF_id n⟩ : ProbabilityMeasure (Sample n))
      (measurable_const.mul ((hvalue n).sub measurable_const) : Measurable (scaled n)).aemeasurable) atTop
      (𝓝 (chernoffLaw.map (measurable_const.mul measurable_id : Measurable dilation).aemeasurable)) := by
  intro y μ hμ hcont hdiag hresidual
  letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
  have hy := (LEANI2.compact_design_density_version ht hf hpos ν hν k hk hkpos).1
  obtain ⟨D,hD,κ,hκ,hlo,hhi,hpositive⟩ := compact_window_of_positive_diagonal hy hcont hdiag
  obtain ⟨hext,hanchor⟩ := hresidual D hD κ hκ hlo hhi hpositive
  have hmargins := halving_event_of_preliminary_exterior μ hJ hμ hJ₀ hbound hD hκ hlo hhi hpositive hext
  have hfit := fitting_and_tilt_from_compact_sampling μ paddingObservation hJ hμ hK hJ₀ hbound
    hLip hD hκ hlo hhi hpositive hmargins hanchor
  exact compact_representative_of_fitting_and_tilt ht hf hpos ν hν k hk hkpos hJ hK hD hbound
    (fun p _ => hJ₀ p) hLip hμ hcont hdiag (by linarith) (by linarith) hfit

#print axioms compact_window_of_positive_diagonal
#print axioms halving_event_of_preliminary_exterior
#print axioms compact_design_limit

end
end GW.LEANINT9
