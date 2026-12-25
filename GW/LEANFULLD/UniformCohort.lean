import GW.LEANFULLA.Marginals
import GW.LEANFULLB.FixedTruthCompact
import GW.LEANCEX2.Design
import GW.LEANEXIST.Existence
import GW.LEANFULLC.Statement

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

namespace GW.LEANFULLD

open LEANG1 (orderedTriangle originalDesign)
open LEANINT10 (OriginalSample originalFits originalSampleLaw)

noncomputable section

abbrev uniformEvent : Measure ℝ := volume.restrict (Icc 0 1)
abbrev uniformVisitDensity : ℝ × ℝ → ℝ := fun _ => 2
abbrev uniformVisits := originalDesign 0 1 uniformVisitDensity

instance uniformEvent_probability : IsProbabilityMeasure uniformEvent :=
  ⟨by simp [Real.volume_Icc]⟩

def uniformEventProbability : ProbabilityMeasure ℝ := ⟨uniformEvent, inferInstance⟩

theorem uniformEvent_cdf {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cdf uniformEvent t = t := by
  rw [cdf_eq_real, show uniformEvent = volume.restrict (Icc 0 1) from rfl,
    measureReal_restrict_apply measurableSet_Iic,
    show Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t by
      ext x
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩]
  simp [measureReal_def, Real.volume_Icc, ht.1]

theorem uniformEvent_density :
    uniformEvent = (volume.restrict (Icc 0 1)).withDensity (ENNReal.ofReal ∘ fun _ => (1 : ℝ)) := by
  simp [Function.comp_def]

theorem uniformEvent_smooth : LEANFULLA.SmoothEventLaw 0 1 uniformEvent (fun _ => 1) :=
  ⟨contDiffOn_const, fun _ _ => one_pos, uniformEvent_density⟩

theorem uniformEvent_density_B :
    LEANFULLB.EventDensity 0 1 uniformEventProbability (fun _ => 1) :=
  ⟨contDiffOn_const, ⟨1, one_pos, fun _ _ => le_rfl⟩, uniformEvent_density⟩

private theorem uniformVisits_eq :
    uniformVisits = (2 : ℝ≥0∞) • LEANCEX2.triangleMeasure := by
  have hs : orderedTriangle 0 1 = LEANCEX2.triangle := by
    ext p
    exact ⟨fun h => ⟨h.1.1, h.2.2, h.2.1.2⟩,
      fun h => ⟨⟨h.1, h.2.1.trans h.2.2⟩, ⟨h.1.trans h.2.1, h.2.2⟩, h.2.1⟩⟩
  rw [show uniformVisits = originalDesign 0 1 (fun _ => 2) from rfl,
    originalDesign, hs, Measure.volume_eq_prod, LEANCEX2.triangleMeasure]
  simp [Function.comp_def]

open private triangle_mass from GW.LEANCEX2.Design

instance uniformVisits_probability : IsProbabilityMeasure uniformVisits := by
  constructor
  rw [uniformVisits_eq, Measure.smul_apply, triangle_mass, smul_eq_mul]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

def uniformVisitsProbability : ProbabilityMeasure (ℝ × ℝ) := ⟨uniformVisits, inferInstance⟩

theorem uniformVisits_density_B :
    LEANFULLB.PairDensity 0 1 uniformVisitsProbability uniformVisitDensity :=
  ⟨contDiffOn_const, fun _ _ => by norm_num, rfl⟩

theorem uniform_cdf_map_of_supported (μ : Measure ℝ)
    (hμ : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1) : μ.map (cdf uniformEvent) = μ := by
  have h : (cdf uniformEvent : ℝ → ℝ) =ᵐ[μ] id :=
    hμ.mono fun _ hx => uniformEvent_cdf (Ioo_subset_Icc_self hx)
  rw [Measure.map_congr h, Measure.map_id]

open private tailDensity_congr_unit from GW.LEANFULLA.Marginals

theorem tailDensity_add {f g : ℝ → ℝ} (hg : Measurable g)
    (hf₀ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x) (hg₀ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x) :
    LEANFULLA.tailDensity f + LEANFULLA.tailDensity g = LEANFULLA.tailDensity (f + g) := by
  unfold LEANFULLA.tailDensity
  rw [← withDensity_add_right _ (ENNReal.measurable_ofReal.comp hg)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
    with x hx
  exact (ENNReal.ofReal_add (hf₀ x hx) (hg₀ x hx)).symm

theorem uniformVisits_marginals :
    uniformVisits.map Prod.fst = LEANFULLA.tailDensity (fun t => 2 * (1 - t)) ∧
    uniformVisits.map Prod.snd = LEANFULLA.tailDensity (fun t => 2 * t) := by
  obtain ⟨h₀, h₁⟩ := LEANFULLA.adjacent_marginals_of_continuous
    (J := uniformVisitDensity) continuousOn_const (fun _ _ => by norm_num)
  constructor
  · rw [h₀]
    apply tailDensity_congr_unit
    intro t ht
    rw [LEANANC.upperMass_as_intervalIntegral _ (Ioo_subset_Icc_self ht)]
    simp [LEANQR.symmetricRow, mul_comm]
  · rw [h₁]
    apply tailDensity_congr_unit
    intro t ht
    rw [LEANANC.lowerMass_as_intervalIntegral _ (Ioo_subset_Icc_self ht)]
    simp [LEANQR.symmetricRow, mul_comm]

theorem uniformVisits_floor :
    LEANFULLB.VisitsBoundedBelow
      ((uniformVisits.map Prod.fst + uniformVisits.map Prod.snd).map (cdf uniformEvent)) := by
  have hsum : uniformVisits.map Prod.fst + uniformVisits.map Prod.snd =
      LEANFULLA.tailDensity (fun _ => 2) := by
    rw [uniformVisits_marginals.1, uniformVisits_marginals.2,
      tailDensity_add (by fun_prop)
        (fun _ hx => by linarith [hx.2]) (fun _ hx => by linarith [hx.1])]
    congr 1
    funext t
    change 2 * (1 - t) + 2 * t = 2
    ring
  rw [hsum, uniform_cdf_map_of_supported _]
  · exact ⟨fun _ => 2, ⟨2, by norm_num, fun _ _ => le_rfl⟩, rfl⟩
  · exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem uniform_original_selection :
    ∃ chooseFit : LEANFULLC.FitSelection,
      (∀ n, Measurable (fun p : OriginalSample n × ℝ => chooseFit n p.1 p.2)) ∧
      LEANFULLC.MaximizingSelection 0 1 uniformEvent uniformVisits chooseFit :=
  ⟨LEANEXIST.originalRepresentative zero_lt_one, LEANEXIST.measurable_originalRepresentative _,
    LEANEXIST.originalRepresentative_ae_mem_originalFits zero_lt_one uniformEvent uniformVisitDensity⟩

theorem uniform_compact_B_selection {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ choose, LEANFULLB.IsSelection
      (LEANFULLB.originalSamples uniformEventProbability uniformVisitsProbability)
      (fun _ => LEANFULLB.originalMaximizers) choose t :=
  LEANFULLB.compact_original_selection ht _ _ uniformEvent_density_B uniformVisits_density_B

#print axioms uniformEvent_cdf
#print axioms uniformVisits_probability
#print axioms uniformVisits_marginals
#print axioms uniformVisits_floor
#print axioms uniform_original_selection
#print axioms uniform_compact_B_selection

end
end GW.LEANFULLD
