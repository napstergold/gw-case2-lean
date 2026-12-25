import GW.LEANFULLC.CombReturnLaw
import GW.LEANFULLC.CombReturnMiddleMeasure

/-! The first visits of retained checkpoint rows lie in their
labelled peak intervals, simultaneously across the ordinary sample. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX

theorem comb_checkpoint_non_left_peak {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) (hμ : μ.map visitPair = D.visitLaw) (i : Fin 3) :
    ∀ᵐ o ∂observationLaw μ id,
      (visitPair o.1).2 ∈ combCheckpointBand ∩ D.profileRegion i →
        o.2 ≠ 0 → (visitPair o.1).1 ∈ combPeakInterval D i := by
  classical
  let A : Set (ℝ × ℝ) :=
    Prod.snd ⁻¹' (combCheckpointBand ∩ D.profileRegion i) ∩
      Prod.fst ⁻¹' (combPeakInterval D i)ᶜ
  have hA : MeasurableSet A :=
    (measurable_snd (measurableSet_Icc.inter (comb_profile_region h i).1)).inter
      (measurable_fst measurableSet_Icc.compl)
  have hsub : A ⊆ Prod.snd ⁻¹' (combCheckpointBand ∩ D.profileRegion i) := inter_subset_left
  let P := (ENNReal.ofReal (combNonLeftMass D i) • combNonLeftFirst D i).prod (D.profileLink i)
  have hp : combNonLeftFirst D i (combPeakInterval D i)ᶜ = 0 :=
    ae_iff.1 (comb_non_left_first_ae_peak h i)
  letI := comb_profile_finite h i
  have hP : P A = 0 := by
    refine measure_mono_null (t := (combPeakInterval D i)ᶜ ×ˢ univ) (fun _ hz => ⟨hz.2, trivial⟩) ?_
    simp [P, Measure.prod_prod, Measure.smul_apply, hp]
  have hnull (b : Bool) : observationLaw μ id (LEANH1.marked (if b then 1 else 2) A) = 0 := by
    let w (p : ℝ × ℝ) := ENNReal.ofReal (if b then p.2-p.1 else 1-p.2)
    let Q := ((combCoreLaw i).withDensity (ENNReal.ofReal ∘ D.peakAt i)).prod (D.profileLink i)
    have heq : Q.withDensity w =
        P.withDensity (fun z => ENNReal.ofReal (if b then combMiddleGivenNonLeft z.1 z.2
          else 1-combMiddleGivenNonLeft z.1 z.2)) := comb_profile_mark_factor h i b
    have hobs : observationLaw μ id (LEANH1.marked (if b then 1 else 2) A) = Q.withDensity w A := by
      rw [comb_checkpoint_marked_probability h μ hμ i _ hA hsub, withDensity_apply _ hA]
      cases b <;> rfl
    rw [hobs, heq]
    exact withDensity_absolutelyContinuous _ _ hP
  have hnone : observationLaw μ id (LEANH1.marked 1 A ∪ LEANH1.marked 2 A) = 0 := by
    apply measure_union_null
    · exact hnull true
    · exact hnull false
  have ha : ∀ᵐ o ∂observationLaw μ id,
      o ∉ LEANH1.marked 1 A ∪ LEANH1.marked 2 A := by
    apply ae_iff.2
    convert hnone using 2
    ext o
    exact not_not
  filter_upwards [ha] with o ho hregion hmark
  by_contra hnot
  have hvisit : visitPair o.1 ∈ A := ⟨hregion, hnot⟩
  have hwhich : o.2 = 1 ∨ o.2 = 2 := by
    have hval : o.2.val < 3 := o.2.isLt
    have hnz : o.2.val ≠ 0 := fun hz => hmark (Fin.ext hz)
    rcases (show o.2.val = 1 ∨ o.2.val = 2 by omega) with h1 | h2
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Fin.ext h2)
  exact ho (hwhich.imp (fun h1 => ⟨h1, hvisit⟩) (fun h2 => ⟨h2, hvisit⟩))

theorem comb_sample_checkpoint_non_left_peak {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (n : ℕ) :
    ∀ᵐ sample ∂sampleLaw μ id n, ∀ (j : Fin n) (i : Fin 3),
      (visitPair (sample j).1).2 ∈ combCheckpointBand ∩ D.profileRegion i →
        (sample j).2 ≠ 0 → (visitPair (sample j).1).1 ∈ combPeakInterval D i := by
  letI := observationLaw_probability μ validCDF_id
  apply ae_all_iff.2
  intro j
  apply ae_all_iff.2
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => observationLaw μ id)
    (i := j)).eventually (comb_checkpoint_non_left_peak h μ hμ i)

#print axioms comb_checkpoint_non_left_peak
#print axioms comb_sample_checkpoint_non_left_peak

end GW.LEANFULLC
