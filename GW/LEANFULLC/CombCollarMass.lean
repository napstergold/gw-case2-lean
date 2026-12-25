import GW.LEANFULLC.CombNormalization
import GW.LEANFULLC.CombDensity

/-! Bounded visit density controls the probability of touching a
possibly disconnected smoothing collar. -/

open Set MeasureTheory
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 (orderedTriangle originalDesign)

/-- All visit pairs that touch a subset of the probability interval
have probability at most the total width of its two strips times
the joint density bound. -/
theorem comb_incident_pair_mass {D : CombDesign} (h : D.allowed) :
    ∃ K > (0:ℝ), ∀ A : Set ℝ,
      D.visitLaw {z | z.1 ∈ A ∨ z.2 ∈ A} ≤ ENNReal.ofReal (2*K) * volume A := by
  obtain ⟨K,hK,hcap⟩ := comb_density_bounds h
  refine ⟨K,hK,?_⟩
  intro A
  let I := Icc (0:ℝ) 1
  let T := orderedTriangle (0:ℝ) 1
  have hμ : D.visitLaw ≤ ENNReal.ofReal K • (volume : Measure (ℝ × ℝ)).restrict T := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun z => ENNReal.ofReal_le_ofReal (hcap z).2)
  have hTI : T ⊆ I ×ˢ I :=
    fun _ z => ⟨Ioo_subset_Icc_self z.1,Ioo_subset_Icc_self z.2.1⟩
  have hsup : {z : ℝ × ℝ | z.1 ∈ A ∨ z.2 ∈ A} ∩ T ⊆ (A ×ˢ I) ∪ (I ×ˢ A) := by
    rintro z ⟨hz,ht⟩
    exact hz.elim (fun h₁ => Or.inl ⟨h₁,(hTI ht).2⟩) (fun h₂ => Or.inr ⟨(hTI ht).1,h₂⟩)
  have hT : MeasurableSet T :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hI : volume I = 1 := by norm_num [I, Real.volume_Icc]
  calc
    _ ≤ (ENNReal.ofReal K • (volume : Measure (ℝ × ℝ)).restrict T)
        {z | z.1 ∈ A ∨ z.2 ∈ A} := hμ _
    _ ≤ ENNReal.ofReal K * (volume ((A ×ˢ I) ∪ (I ×ˢ A))) := by
      rw [Measure.smul_apply,smul_eq_mul, Measure.restrict_apply' hT]
      exact mul_le_mul_left' (measure_mono hsup) _
    _ ≤ ENNReal.ofReal K * (volume (A ×ˢ I) + volume (I ×ˢ A)) :=
      mul_le_mul_left' (measure_union_le _ _) _
    _ = _ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, hI,
        mul_one, one_mul, ← two_mul, ← mul_assoc, mul_comm (ENNReal.ofReal K) 2,
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]

#print axioms comb_incident_pair_mass

end GW.LEANFULLC
