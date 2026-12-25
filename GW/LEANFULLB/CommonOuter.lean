import GW.LEANFULLB.CountCoupling

/-! Outer probabilities for the fixed sample in the finite coupling. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GW.LEANFULLB

open private measurable_common_mk from GW.LEANFULLB.CountCoupling

variable {α : Type*} [MeasurableSpace α]

/-- Adding independent coordinates preserves outer measure for every
event on an iid subrow. -/
theorem iid_subrow_outer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] (e : ι ↪ κ) (S : Set (ι → α)) :
    (Measure.pi fun _ : κ => P) ((fun (x : κ → α) i => x (e i)) ⁻¹' S) =
      (Measure.pi fun _ : ι => P) S := by
  classical
  let p := fun j : κ => j ∈ range e
  letI : Fintype (Subtype p) := Subtype.fintype p
  let u : ι ≃ Subtype p := Equiv.ofInjective e e.injective
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => α) p
  let reorder := MeasurableEquiv.piCongrLeft (fun _ : ι => α) u.symm
  have hs := (measurePreserving_piEquivPiSubtypeProd (fun _ : κ => P) p).map_eq
  have hr := (measurePreserving_piCongrLeft (fun _ : ι => P) u.symm).map_eq
  change Measure.map split _ = _ at hs
  change Measure.map reorder _ = _ at hr
  have heq : (fun (x : κ → α) i => x (e i)) ⁻¹' S =
      split ⁻¹' ((reorder ⁻¹' S) ×ˢ (univ : Set ({j // ¬p j} → α))) := by
    ext x
    change (fun i => x (e i)) ∈ S ↔ reorder (split x).1 ∈ S ∧ (split x).2 ∈ univ
    simp only [mem_univ, and_true]
    have hx : (fun i => x (e i)) = reorder (split x).1 := by
      funext i
      dsimp only [reorder]
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
      rw [Equiv.symm_symm]
      rfl
    rw [hx]
  rw [heq, ← split.map_apply, hs, Measure.prod_prod, measure_univ, mul_one,
    ← reorder.map_apply]
  exact congrArg (fun m : Measure (ι → α) => m S) hr

private theorem common_stratum_embedding (hi m : ℕ) :
    MeasurableEmbedding (fun x : Fin (max hi m) → α => (⟨m, x⟩ : CommonRows α hi)) := by
  refine ⟨@sigma_mk_injective ℕ (fun j => Fin (max hi j) → α) m, measurable_common_mk hi m, fun S hS => MeasurableSpace.measurableSet_iInf.mpr ?_⟩
  intro j
  let tag := fun k => @Sigma.mk ℕ (fun t => Fin (max hi t) → α) k
  change MeasurableSet (tag j ⁻¹' (tag m '' S))
  by_cases hj : j = m
  · subst j
    have hinj : Function.Injective (tag m) := @sigma_mk_injective ℕ (fun t => Fin (max hi t) → α) m
    rwa [preimage_image_eq _ hinj]
  · have heq : tag j ⁻¹' (tag m '' S) = ∅ := by
      ext x
      constructor
      · rintro ⟨y, _, he⟩
        exact (hj (congrArg Sigma.fst he).symm).elim
      · simp
    rw [heq]
    exact MeasurableSet.empty

set_option maxHeartbeats 500000 in
/-- The fixed prefix of the coupled sample has the iid outer
probability even for arbitrary sets of fixed samples. -/
theorem common_fixed_prefix_outer (P : Measure α) [IsProbabilityMeasure P]
    (rate : ℝ≥0) {n hi : ℕ} (hn : n ≤ hi) (S : Set (Fin n → α)) :
    (Measure.pi fun _ : Fin n => P) S ≤
      commonCountLaw P rate hi ((fun w i => commonFixedRow w (Fin.castLE hn i)) ⁻¹' S) := by
  let f := fun (w : CommonRows α hi) (i : Fin n) => commonFixedRow w (Fin.castLE hn i)
  let π := fun m : ℕ => (Measure.pi fun _ : Fin (max hi m) => P)
  have hrow (m : ℕ) :
      ((π m).map (Sigma.mk m)) (f ⁻¹' S) = (Measure.pi fun _ : Fin n => P) S := by
    rw [(common_stratum_embedding (α := α) hi m).map_apply]
    let e := Fin.castLEEmb (hn.trans (le_max_left hi m))
    change (π m) ((fun (x : Fin (max hi m) → α) i => x (e i)) ⁻¹' S) = _
    exact iid_subrow_outer P e S
  calc
    _ = ∑' m, poissonPMF rate m * ((π m).map (Sigma.mk m)) (f ⁻¹' S) := by
      simp only [hrow, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := by
      change (∑' m, poissonPMF rate m * ((π m).map (Sigma.mk m)) (f ⁻¹' S)) ≤
        Measure.sum (fun m : ℕ => poissonPMF rate m • (π m).map (Sigma.mk m)) (f ⁻¹' S)
      simpa only [Measure.smul_apply, smul_eq_mul] using
        Measure.le_sum_apply (fun m : ℕ => poissonPMF rate m • (π m).map (Sigma.mk m)) (f ⁻¹' S)

#print axioms iid_subrow_outer
#print axioms common_fixed_prefix_outer

end GW.LEANFULLB
