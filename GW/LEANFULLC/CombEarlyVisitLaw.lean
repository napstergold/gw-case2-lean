import GW.LEANFULLC.CombEarlyRectangles
import GW.LEANFULLC.CombReturnLaw
import GW.LEANFULLC.CombPairing

/-! The unmarked law on this stage's early strips is a product.
The two non-left restrictions of the observed law retain their
original middle and right mark weights on that product. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private measurableSet_combCurrentEarly from GW.LEANFULLC.CombEarlyRectangles
open private returnStrip_in_stage from GW.LEANFULLC.CombMass

noncomputable section

def combEarlyPeakLaw (D : CombDesign) : Measure ℝ :=
  (combCoreLaw 1).withDensity (ENNReal.ofReal ∘ D.peakAt 1)

def combEarlyStripLaw (D : CombDesign) (j : ℕ) : Measure ℝ :=
  (D.profileLink 1).restrict (combCurrentEarly D j)

theorem comb_current_early_subset_stage {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    combCurrentEarly D j ⊆ Ioo (D.start j) (D.start j+D.length j) :=
  iUnion_subset fun i => returnStrip_in_stage hD false j i

theorem comb_current_early_range {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    combCurrentEarly D j ⊆ Icc (4/5 : ℝ) (69/80) := by
  intro u hu
  have h := comb_current_early_subset_stage hD j hu
  have hl := comb_stage_locations hD j
  exact ⟨hl.1.trans h.1.le,h.2.le.trans (hl.2.1.le.trans hl.2.2)⟩

theorem comb_current_early_subset_profile {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    combCurrentEarly D j ⊆ combCheckpointBand ∩ D.profileRegion 1 := by
  intro u hu
  have h := comb_current_early_range hD j hu
  refine ⟨⟨by linarith only [h.1],by linarith only [h.2]⟩,?_⟩
  change u ∈ D.earlyReturns
  exact mem_iUnion.2 ⟨j,hu⟩

theorem comb_early_strip_law_mass {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    combEarlyStripLaw D j univ = ENNReal.ofReal (D.a j/2) := by
  have hvol := comb_stage_return_length hD false j
  change volume (combCurrentEarly D j) = _ at hvol
  have hsub : combCurrentEarly D j ⊆ D.profileRegion 1 :=
    (comb_current_early_subset_profile hD j).trans inter_subset_right
  have ha := (comb_stage_positive hD j).1
  have ht := hD.2.2.1
  unfold combEarlyStripLaw CombDesign.profileLink
  rw [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_combCurrentEarly D j), inter_eq_left.2 hsub,
    hvol, CombDesign.profileHeight, if_neg (by decide : (1:Fin 3) ≠ 0),
    ← ENNReal.ofReal_mul (by positivity),
    show 8/D.theta*(D.theta*D.a j/16) = D.a j/2 by field_simp; ring]

theorem comb_early_peak_law_mass {D : CombDesign} (hD : D.allowed) :
    combEarlyPeakLaw D univ = 1 := by
  have hq := (comb_link_profiles_normalized hD 1).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_,hp₀,_⟩ := hD
  have hC : Continuous (D.peakAt 1) := hp.continuous.comp (continuous_id.sub continuous_const)
  have hI : Integrable (D.peakAt 1) (combCoreLaw 1) := hC.continuousOn.integrableOn_Icc
  have hnn : ∀ x, 0 ≤ D.peakAt 1 x := fun x =>
    (hp₀ _).1
  rw [combEarlyPeakLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  change (∫⁻ x, ENNReal.ofReal (D.peakAt 1 x) ∂combCoreLaw 1) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hnn), hq, ENNReal.ofReal_one]

theorem comb_early_visit_law {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    D.visitLaw.restrict (Prod.snd ⁻¹' combCurrentEarly D j) =
      (combEarlyPeakLaw D).prod (combEarlyStripLaw D j) := by
  letI : IsProbabilityMeasure (combEarlyPeakLaw D) := ⟨comb_early_peak_law_mass hD⟩
  letI := comb_profile_finite hD 1
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' combCurrentEarly D j
  have hS : MeasurableSet S := measurable_snd (measurableSet_combCurrentEarly D j)
  have hsub : S ⊆ Prod.snd ⁻¹' (combCheckpointBand ∩ D.profileRegion 1) :=
    preimage_mono (comb_current_early_subset_profile hD j)
  have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ.restrict S)
    (comb_checkpoint_profile_law hD 1)
  dsimp only at h
  simp only [Measure.restrict_restrict hS, inter_eq_left.2 hsub] at h
  change _ = ((combEarlyPeakLaw D).prod (D.profileLink 1)).restrict S at h
  change D.visitLaw.restrict S = _
  rw [h, show S = (univ : Set ℝ) ×ˢ combCurrentEarly D j by ext p; simp [S],
    ← Measure.prod_restrict, Measure.restrict_univ]
  rfl

def combEarlyMarkWeight (i : Fin 3) (p : ℝ × ℝ) : ℝ :=
  if i = 0 then p.1 else if i = 1 then p.2-p.1 else 1-p.2

theorem measurable_combEarlyMarkWeight (i : Fin 3) : Measurable (combEarlyMarkWeight i) := by
  unfold combEarlyMarkWeight
  split_ifs
  · exact measurable_fst
  · exact measurable_snd.sub measurable_fst
  · exact measurable_const.sub measurable_snd

theorem comb_early_marked_pair_law {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) (hμ : μ.map visitPair = D.visitLaw) (j : ℕ) (i : Fin 3) :
    let π (o : Observation) := visitPair o.1
    let E := LEANH1.marked i (Prod.snd ⁻¹' combCurrentEarly D j)
    ((observationLaw μ id).restrict E).map π =
      ((combEarlyPeakLaw D).prod (combEarlyStripLaw D j)).withDensity
        (ENNReal.ofReal ∘ combEarlyMarkWeight i) := by
  intro π E
  have hπ : Measurable π := visitPair_embedding.measurable.comp measurable_fst
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' combCurrentEarly D j
  have hS : MeasurableSet S := measurable_snd (measurableSet_combCurrentEarly D j)
  ext A hA
  rw [Measure.map_apply hπ hA, Measure.restrict_apply (hπ hA),
    show π ⁻¹' A ∩ E = LEANH1.marked i (A ∩ S) by
      ext o
      change (_ ∧ o.2 = i ∧ _) ↔ o.2 = i ∧ _ ∧ _
      tauto,
    LEANH1.marked_probability μ i (hA.inter hS), hμ,
    ← Measure.restrict_restrict hA, comb_early_visit_law hD j,
    withDensity_apply _ hA]
  rfl

#print axioms comb_early_strip_law_mass
#print axioms comb_early_peak_law_mass
#print axioms comb_early_marked_pair_law

end

end GW.LEANFULLC
