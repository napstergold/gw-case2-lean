import GW.LEANFULLC.CombReturnSlabOrder
import GW.LEANFULLC.CombReturnCheckpoint
import GW.LEANFULLC.CombReturnSample

/-! Match the full increasing order in the conditional likelihood
with the retained rows used in the slab orders. -/

open MeasureTheory Set Function

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open LEANSW (Mark prefixScore cutCount)
open private observation_visit_ne from GW.LEANI2.Geometry

noncomputable section

def combReturnWindow : Set ℝ := Ioo (78/100 : ℝ) (869/1000)

def combReturnLikelihoodMark (F : ℝ → ℝ) (o : Observation) : Mark :=
  if o.2 = 1 then .lowerPartner (F (visitPair o.1).1) else .rightTail

theorem comb_return_second_avoids_checkpoints {D : CombDesign}
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (n : ℕ) :
    ∀ᵐ w ∂sampleLaw μ id n, ∀ j : Fin n, (visitPair (w j).1).2 ≠ 78/100 ∧
      (visitPair (w j).1).2 ≠ 869/1000 := by
  letI := observationLaw_probability μ validCDF_id
  have hrow := (observation_visit_ne μ hμ 1 (78/100)).and
    (observation_visit_ne μ hμ 1 (869/1000))
  exact ae_all_iff.2 fun j => (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin n => observationLaw μ id) (i := j)).eventually hrow

theorem comb_return_likelihood_rows {n : ℕ} (D : CombDesign) (w : Sample n)
    (hend : ∀ j : Fin n, (visitPair (w j).1).2 ≠ 78/100 ∧
      (visitPair (w j).1).2 ≠ 869/1000) :
    combReturnSlabRows false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) =
      {j | (visitPair (w j).1).2 ∈ combReturnWindow ∧ (w j).2 ≠ 0} := by
  ext j
  have hsome : (combReturnLabel D (w j)).isSome ↔
      (visitPair (w j).1).2 ∈ combCheckpointBand ∧ (w j).2 ≠ 0 := by
    have hc := comb_return_label_none D (w j)
    cases hh : combReturnLabel D (w j) <;> simp_all
  change ((combReturnLabel D (w j)).isSome ∧
      (visitPair (w j).1).2 ∈ combCheckpointBand ∧
      (0 : ℝ) < (visitPair (w j).1).2) ↔ _
  rw [hsome]
  constructor
  · rintro ⟨⟨hb, hm⟩, _⟩
    exact ⟨⟨lt_of_le_of_ne hb.1 (hend j).1.symm,
      lt_of_le_of_ne hb.2 (hend j).2⟩, hm⟩
  · rintro ⟨hb, hm⟩
    have hband : (visitPair (w j).1).2 ∈ combCheckpointBand := ⟨hb.1.le, hb.2.le⟩
    exact ⟨⟨hband, hm⟩, hband, by linarith only [hb.1]⟩

/-- The increasing order of the retained rows gives exactly the localized
terms of the ordinary likelihood, including the actual fitted partners. -/
theorem comb_return_likelihood_order {n : ℕ} (D : CombDesign) (w : Sample n) (F : ℝ → ℝ)
    (hfirst : ∀ j, (visitPair (w j).1).1 < 78/100)
    (hdist : Injective (fun j => (visitPair (w j).1).2))
    (hend : ∀ j, (visitPair (w j).1).2 ≠ 78/100 ∧ (visitPair (w j).1).2 ≠ 869/1000)
    {r : CombReturnSlabRank n}
    (hr : combReturnSlabOrder false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r) :
    ((List.ofFn fun i => combSwitchObservation (w i)).filterMap
       (LEANSW.Observation.localize combReturnWindow F)).Perm
      (List.ofFn fun j : Fin r.1.val =>
        ((visitPair (w (r.2 j)).1).2, combReturnLikelihoodMark F (w (r.2 j)))) := by
  classical
  let A := {j | (visitPair (w j).1).2 ∈ combReturnWindow ∧ (w j).2 ≠ 0}
  let tm (j : Fin n) := ((visitPair (w j).1).2, combReturnLikelihoodMark F (w j))
  have htm : Injective tm := fun j k he => hdist (congrArg Prod.fst he)
  have hR : range r.2 = A := hr.1.trans (comb_return_likelihood_rows D w hend)
  have hloc (j : Fin n) : (combSwitchObservation (w j)).localize combReturnWindow F =
      if j ∈ A then some (tm j) else none := by
    have hc := (comb_return_checkpoint_localize F (w j) (hfirst j)).2
    by_cases hj : j ∈ A
    · rw [if_pos hj]
      rw [if_pos (show (visitPair (w j).1).2 ∈ Ioo (78/100 : ℝ) (869/1000) ∧
        (w j).2 ≠ 0 from hj)] at hc
      exact hc
    · rw [if_neg hj]
      rw [if_neg (show ¬ ((visitPair (w j).1).2 ∈ Ioo (78/100 : ℝ) (869/1000) ∧
        (w j).2 ≠ 0) from hj)] at hc
      exact hc
  rw [show List.ofFn (fun i => combSwitchObservation (w i)) =
      (List.ofFn (id : Fin n → Fin n)).map (fun i => combSwitchObservation (w i)) from by
        simp [List.map_ofFn, Function.comp_def],
    List.filterMap_map, show
    (LEANSW.Observation.localize combReturnWindow F ∘ fun i => combSwitchObservation (w i)) =
      (fun j => if j ∈ A then some (tm j) else none) from funext hloc]
  have hm {p : ℝ × Mark} {j : Fin n} :
      p ∈ (if j ∈ A then some (tm j) else none) ↔ j ∈ A ∧ tm j = p := by
    by_cases hj : j ∈ A <;> simp [hj, eq_comm]
  refine List.perm_ext_iff_of_nodup ?_ ?_ |>.2 ?_
  · apply List.Pairwise.filterMap _ (R := fun i j : Fin n => i ≠ j) ?_
    · rw [List.pairwise_ofFn]
      exact fun i j hij => hij.ne
    · intro i j hij p hp q hq he
      exact hij (htm ((hm.1 hp).2.trans (he.trans (hm.1 hq).2.symm)))
  · exact List.nodup_ofFn.2 (htm.comp r.2.injective)
  · intro p
    rw [List.mem_filterMap, List.mem_ofFn]
    constructor
    · rintro ⟨j, _, hp⟩
      obtain ⟨hj, he⟩ := hm.1 (show p ∈ (if j ∈ A then some (tm j) else none) from hp)
      obtain ⟨k, rfl⟩ : j ∈ range r.2 := hR.symm ▸ hj
      exact ⟨k, he⟩
    · rintro ⟨k, hk⟩
      refine ⟨r.2 k, List.mem_ofFn.2 ⟨r.2 k, rfl⟩, ?_⟩
      exact hm.2 ⟨hR ▸ mem_range_self k, hk⟩

#print axioms comb_return_second_avoids_checkpoints
#print axioms comb_return_likelihood_rows
#print axioms comb_return_likelihood_order

end

end GW.LEANFULLC
