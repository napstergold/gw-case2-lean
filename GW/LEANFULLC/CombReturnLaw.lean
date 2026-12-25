import GW.LEANFULLC.CombLawDecomposition
import GW.LEANH1.Geometry

/-! The observed rows in the checkpoint band come from the three
return profiles. Restriction to a profile commutes with marking. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private component_sum from GW.LEANFULLC.CombLawDecomposition

private theorem comb_profile_region_disjoint {D : CombDesign} (h : D.allowed)
    {i k : Fin 3} (hik : i ≠ k) : Disjoint (D.profileRegion i) (D.profileRegion k) := by
  have hel := comb_return_sets_disjoint h
  have hfe : Disjoint (Icc (3/4 : ℝ) (87/100) \ (D.earlyReturns ∪ D.lateReturns)) D.earlyReturns :=
    Set.disjoint_left.2 fun _ hx hy => hx.2 (Or.inl hy)
  have hfl : Disjoint (Icc (3/4 : ℝ) (87/100) \ (D.earlyReturns ∪ D.lateReturns)) D.lateReturns :=
    Set.disjoint_left.2 fun _ hx hy => hx.2 (Or.inr hy)
  fin_cases i <;> fin_cases k <;>
    first
    | exact (hik rfl).elim
    | simpa [CombDesign.profileRegion] using hfe
    | simpa [CombDesign.profileRegion] using hfl
    | simpa [CombDesign.profileRegion] using hfe.symm
    | simpa [CombDesign.profileRegion] using hfl.symm
    | simpa [CombDesign.profileRegion] using hel
    | simpa [CombDesign.profileRegion] using hel.symm

def combCheckpointBand : Set ℝ := Icc (78/100:ℝ) (869/1000)

private theorem comb_checkpoint_profile_density {D : CombDesign} (h : D.allowed)
    {z : ℝ × ℝ} (hz : z ∈ orderedTriangle 0 1) (hu : z.2 ∈ combCheckpointBand)
    (i : Fin 3) (hi : z.2 ∈ D.profileRegion i) :
    D.density z = D.profileComponent i z := by
  have hallowed := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_,_,_,_,_,_⟩ := h
  have hint (k : Fin 3) : combInternalComponent D k z = 0 := by
    have hzero : D.bumpAt k z.2 = 0 := by
      by_contra hne
      have hs : z.2-coreStart k ∈ tsupport D.bump := subset_closure (by exact hne)
      have ht : z.2 ∈ core k :=
        ⟨by linarith only [(hb hs).1],by linarith only [(hb hs).2]⟩
      have hlo : (78/100:ℝ) ≤ z.2 := hu.1
      linarith only [(comb_core_range ht).2,hlo]
    simp [combInternalComponent,hzero]
  have hrect (k : Fin 3) : combRectangleComponent k z = 0 := by
    unfold combRectangleComponent
    apply indicator_of_not_mem
    intro hm
    have h₂ : ((k:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show (k:ℕ) ≤ 2 by omega)
    have hhi : z.2 ≤ (70/100:ℝ)+(k:ℕ)/50 := hm.2.2
    have hlo : (78/100:ℝ) ≤ z.2 := hu.1
    linarith only [h₂,hhi,hlo]
  have hout : combOutsideComponent z = 0 := by
    unfold combOutsideComponent
    apply indicator_of_not_mem
    intro hm
    have hhi : z.2 ≤ (869/1000:ℝ) := hu.2
    have hlo : (87/100:ℝ) ≤ z.2 := hm.2.1
    linarith only [hhi,hlo]
  rw [component_sum z hz,hout,add_zero]
  simp only [hint,hrect,zero_add]
  apply Finset.sum_eq_single i
  · intro k _ hk
    unfold CombDesign.profileComponent
    exact indicator_of_not_mem
      (fun hz' => Set.disjoint_left.1 (comb_profile_region_disjoint hallowed hk) hz' hi) _
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- A profile label in the checkpoint band selects its own product
component of the full visit law. -/
theorem comb_checkpoint_profile_law {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    let S := Prod.snd ⁻¹' (combCheckpointBand ∩ D.profileRegion i)
    D.visitLaw.restrict S =
      (((combCoreLaw i).withDensity (ENNReal.ofReal ∘ D.peakAt i)).prod
        (D.profileLink i)).restrict S := by
  intro S
  have hS : MeasurableSet S :=
    measurable_snd (measurableSet_Icc.inter (comb_profile_region h i).1)
  rw [← comb_profile_link_factor h i]
  unfold CombDesign.visitLaw originalDesign
  rw [restrict_withDensity hS,restrict_withDensity hS,Measure.restrict_restrict hS]
  apply withDensity_congr_ae
  have htri : MeasurableSet (orderedTriangle (0:ℝ) 1) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  filter_upwards [ae_restrict_mem (μ := volume) (hS.inter htri)] with z hz
  exact congrArg ENNReal.ofReal (comb_checkpoint_profile_density h hz.2 hz.1.1 i hz.1.2)

/-- The ordinary marked law on a labelled checkpoint event has the
same product design and the usual three mark weights. -/
theorem comb_checkpoint_marked_probability {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) (hμ : μ.map visitPair = D.visitLaw)
    (i m : Fin 3) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hsub : A ⊆ Prod.snd ⁻¹' (combCheckpointBand ∩ D.profileRegion i)) :
    observationLaw μ id (LEANH1.marked m A) =
      ∫⁻ p in A, ENNReal.ofReal
        (if m = 0 then p.1 else if m = 1 then p.2-p.1 else 1-p.2)
        ∂(((combCoreLaw i).withDensity (ENNReal.ofReal ∘ D.peakAt i)).prod (D.profileLink i)) := by
  have H := congrArg (fun ν : Measure (ℝ × ℝ) => ν.restrict A) (comb_checkpoint_profile_law h i)
  simp only [Measure.restrict_restrict hA,inter_eq_left.2 hsub] at H
  rw [LEANH1.marked_probability μ m hA,hμ,H]

#print axioms comb_checkpoint_profile_law
#print axioms comb_checkpoint_marked_probability

end GW.LEANFULLC
