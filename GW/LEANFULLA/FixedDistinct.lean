import GW.LEANFULLA.RetainedEndpoints
import GW.LEANG2.Model

/-! Informative visits from different subjects almost surely do not tie. -/

open Filter MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANSW (Observation)
open LEANG2 (observations)
open private ofCell from GW.LEANG2.Model

private def occupiedEndpoint (last : Bool) : Cell → ℝ :=
  Sum.elim id (Sum.elim (fun p => if last then p.2 else p.1) id)

private theorem measurable_occupiedEndpoint (last : Bool) : Measurable (occupiedEndpoint last) := by
  cases last
  · exact measurable_id.sumElim (measurable_fst.sumElim measurable_id)
  · exact measurable_id.sumElim (measurable_snd.sumElim measurable_id)

private theorem ae_occupiedEndpoint_ne {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (last : Bool) (x : ℝ) :
    ∀ᵐ c ∂cellLaw μ, occupiedEndpoint last c ≠ x := by
  let A : Set ℝ := {x}
  filter_upwards [ae_mixed_endpointSum_zero hμ (A := A) (measurableSet_singleton x)
    (measure_singleton x)] with c hc
  cases last <;> rcases c with t | (⟨v,w⟩ | t)
  all_goals
    intro he
    simp [occupiedEndpoint] at he
    simp [endpointSum,A,he] at hc

private theorem ae_occupiedEndpoints_distinct {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (n : ℕ) :
    ∀ᵐ row ∂cellSampleLaw μ n, ∀ i j : Fin n, i ≠ j → ∀ a b : Bool,
      occupiedEndpoint a (row i) ≠ occupiedEndpoint b (row j) := by
  obtain ⟨hind,hmap⟩ := cell_sample_iid μ n
  simp only [ae_all_iff]
  intro i j hij a b
  let S := {p : Cell × Cell | occupiedEndpoint a p.1 ≠ occupiedEndpoint b p.2}
  have hS : MeasurableSet S := (measurableSet_eq_fun
    ((measurable_occupiedEndpoint a).comp measurable_fst)
    ((measurable_occupiedEndpoint b).comp measurable_snd)).compl
  have hm : Measurable (fun w : CellSample n => (w i,w j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have he := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp
    (hind.indepFun hij)
  change ∀ᵐ row ∂cellSampleLaw μ n, (row i,row j) ∈ S
  apply (ae_map_iff hm.aemeasurable hS).mp
  rw [he,hmap,hmap,Measure.ae_prod_iff_ae_ae hS]
  exact Eventually.of_forall fun c => (ae_occupiedEndpoint_ne hμ b (occupiedEndpoint a c)).mono
    fun _ h => h.symm

private theorem localized_endpoint {c : Cell} {t : ℝ} (W : Set ℝ)
    (ht : t ∈ ((ofCell c).localize W id).map Prod.fst) :
    ∃ a, t = occupiedEndpoint a c := by
  classical
  rcases c with x | (⟨v,w⟩ | x)
  · by_cases hx : x ∈ W
    · exact ⟨false,by simpa [ofCell,Observation.localize,hx,occupiedEndpoint,eq_comm] using ht⟩
    · simp [ofCell,Observation.localize,hx] at ht
  · by_cases hv : v ∈ W
    · exact ⟨false,by simpa [ofCell,Observation.localize,hv,occupiedEndpoint,eq_comm] using ht⟩
    · by_cases hw : w ∈ W
      · exact ⟨true,by simpa [ofCell,Observation.localize,hv,hw,occupiedEndpoint,eq_comm] using ht⟩
      · simp [ofCell,Observation.localize,hv,hw] at ht
  · by_cases hx : x ∈ W
    · exact ⟨false,by simpa [ofCell,Observation.localize,hx,occupiedEndpoint,eq_comm] using ht⟩
    · simp [ofCell,Observation.localize,hx] at ht

/-- Almost every mixed sample has distinct informative coordinates in
any window, for every auxiliary sample representing the same occupied
cells. The unobserved partner of a tail mark plays no role. -/
theorem ae_mixed_fixed_distinct {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (n : ℕ) :
    ∀ᵐ cells ∂cellSampleLaw μ n, ∀ s : LEANG1.Sample n, LEANG1.reduce ∘ s = cells →
      ∀ W : Set ℝ, ((observations s |>.filterMap (Observation.localize W id)).map Prod.fst).Nodup := by
  filter_upwards [ae_occupiedEndpoints_distinct hμ n] with cells h s hs W
  have hrow (i : Fin n) : LEANG1.reduce (s i) = cells i := congrFun hs i
  have hobs : observations s = List.ofFn (fun i => ofCell (cells i)) := by
    unfold observations
    congr 1
    funext i
    exact congrArg ofCell (hrow i)
  have hdata : observations s = (List.ofFn cells).map ofCell := by
    rw [List.map_ofFn]
    exact hobs
  rw [hdata,List.map_filterMap,List.filterMap_map]
  change List.Pairwise (fun x x' : ℝ => x ≠ x')
    ((List.ofFn cells).filterMap (fun c => ((ofCell c).localize W id).map Prod.fst))
  apply List.Pairwise.filterMap _ (R := fun c d : Cell =>
      ∀ a b, occupiedEndpoint a c ≠ occupiedEndpoint b d) ?_
  · rw [List.pairwise_ofFn]
    exact fun i j hij => h i j hij.ne
  · intro c d hne t ht t' ht' he
    obtain ⟨a,rfl⟩ := localized_endpoint W ht
    obtain ⟨b,rfl⟩ := localized_endpoint W ht'
    exact hne a b he

#print axioms ae_mixed_fixed_distinct

end GW.LEANFULLA
