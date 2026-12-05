import GW.LEANUNIF.Annular
import GW.LEANUNIF.Growing
import GW.LEANUNIF.Reflection

/-! Compact Chernoff assembly with the joint fitting and tilt event as the
remaining model-level input on the original quantile design. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace GW.LEANUNIF

open LEANG1 LEANMIX LEANG5 LEANJ5B LEANINT3

noncomputable section

/-- Combine the two growing crossings and the fixed slab on the actual
compact schedule law. The reflected density and its regularity follow
from the original one. -/
theorem compact_cut_budgets_of_fitting_and_tilt
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y D : ℝ} (hK : 0 < K) (hD : 0 < D) (hcont : ContinuousAt J (y,y))
    (hdiag : 0 < J (y,y)) (hbound : ∀ p, |J p| ≤ K)
    (hJ₀ : ∀ p ∈ closedTriangle, 0 ≤ J p)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    (hD₀ : 0 < y-D) (hD₁ : y+D < 1)
    (hfit : FittingAndTilt μ J y D) :
    LEANINT8.RightCrossings μ y ∧
      LEANINT8.RightCrossings (μ.map reverseVisits) (1-y) ∧ LEANINT8.SlabBudget μ y := by
  refine ⟨rightCrossings_of_fitting_and_tilt μ hJ hμ hK hD hcont hdiag hbound hJ₀ hLip hD₀ hD₁ hfit,
    ?_, slabBudget_of_fitting_and_tilt μ hJ hμ hK hD hcont hJ₀
      (fun p _ => (le_abs_self _).trans (hbound p)) hLip hD₀ hD₁ hfit⟩
  let r (p : ℝ × ℝ) := (1-p.2,1-p.1)
  have hr : Continuous r := by fun_prop
  have hcenter : r (1-y,1-y) = (y,y) := by dsimp [r]; congr 1 <;> ring
  have hrT (p : ℝ × ℝ) (hp : p ∈ closedTriangle) : r p ∈ closedTriangle := by
    obtain ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩,h₄⟩ := hp
    change (1-p.2) ∈ Icc (0:ℝ) 1 ∧ (1-p.1) ∈ Icc (0:ℝ) 1 ∧ 1-p.2 ≤ 1-p.1
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith⟩
  have hd (p t : ℝ × ℝ) : dist (r p) (r t) = dist p t := by
    change max (dist (1-p.2) (1-t.2)) (dist (1-p.1) (1-t.1)) = max (dist p.1 t.1) (dist p.2 t.2)
    simp only [Real.dist_eq, show 1-p.2-(1-t.2) = t.2-p.2 by ring,
      show 1-p.1-(1-t.1) = t.1-p.1 by ring, abs_sub_comm t.2 p.2, abs_sub_comm t.1 p.1]
    exact max_comm _ _
  have hc : ContinuousAt J (r (1-y,1-y)) := by rw [hcenter]; exact hcont
  have hcont' : ContinuousAt (J ∘ r) (1-y,1-y) := hc.comp hr.continuousAt
  have hdiag' : 0 < (J ∘ r) (1-y,1-y) := by
    change 0 < J (r (1-y,1-y))
    rw [hcenter]
    exact hdiag
  letI := isProbabilityMeasure_map LEANJ5B.measurable_reverseVisits.aemeasurable
    (μ := μ)
  apply rightCrossings_of_fitting_and_tilt (μ.map reverseVisits) (hJ.comp hr.measurable)
    (reflect_compact_design μ hJ hμ) hK hD hcont' hdiag'
    (fun p => hbound (r p)) (fun p hp => hJ₀ (r p) (hrT p hp)) ?_ (by linarith) (by linarith) (fittingAndTilt_reflect μ hfit)
  intro p hp t ht
  change |J (r p)-J (r t)| ≤ K*dist p t
  rw [← hd p t]
  exact hLip _ (hrT p hp) _ (hrT t ht)

/-- Conditional end-to-end Chernoff law for the measurable maximizing
representative from the concrete fitting and signed-annular events. -/
theorem compact_representative_of_fitting_and_tilt
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀, t₀))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {K D : ℝ}
    (hK : 0 < K) (hD : 0 < D)
    (hbound : ∀ p, |J p| ≤ K) (hJ₀ : ∀ p ∈ closedTriangle, 0 ≤ J p)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q) :
    let y := cdf ν t₀
    let μ := compactScheduleLaw a b k (cdf ν)
    letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
    μ.map visitPair = originalDesign 0 1 J →
    ContinuousAt J (y,y) → 0 < J (y,y) → 0 < y-D → y+D < 1 →
    FittingAndTilt μ J y D →
    let hvalue (n : ℕ) : Measurable (fun s : Sample n => LEANH4.representative s y) :=
      LEANH4.measurable_representative.comp (measurable_id.prodMk measurable_const)
    let scaled := fun (n : ℕ) s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (LEANH4.representative s y - y)
    let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨sampleLaw μ id n, sampleLaw_probability μ validCDF_id n⟩ : ProbabilityMeasure (Sample n))
      (measurable_const.mul ((hvalue n).sub measurable_const) : Measurable (scaled n)).aemeasurable) atTop
      (𝓝 (chernoffLaw.map (measurable_const.mul measurable_id : Measurable dilation).aemeasurable)) := by
  intro y μ hμ hcont hdiag hlo hhi hfitting
  letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
  obtain ⟨hR,hL,hslab⟩ := compact_cut_budgets_of_fitting_and_tilt μ hJ hμ hK hD hcont hdiag
    hbound hJ₀ hLip hlo hhi hfitting
  exact LEANINT8.compact_representative_of_crossings_and_slabs ht hf hpos ν hν k hk hkpos hR hL hslab

#print axioms compact_cut_budgets_of_fitting_and_tilt
#print axioms compact_representative_of_fitting_and_tilt

end
end GW.LEANUNIF
