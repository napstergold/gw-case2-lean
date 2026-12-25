import GW.LEANFULLC.CombEarlyConditionalTransfer
import GW.LEANFULLC.CombEarlyExterior

/-! Measurability in the conditioning data and in the retained marks,
including when the visit cut is chosen from the data. -/

open MeasureTheory Finset
open scoped ENNReal

namespace GW.LEANFULLC

open private measurable_combReturnPrefixProcess_joint from GW.LEANFULLC.CombReturnSlabTransfer

noncomputable section

set_option maxHeartbeats 700000 in
theorem measurable_comb_early_stretch_joint {n m : ℕ} (D : CombDesign)
    (label : Fin n → Fin 3) (e : Fin m ↪ Fin n) (H : ℕ) (d : ℝ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin n → CombRankRow) =>
      combEarlyStretch D label z.1 e H d z.2) := by
  let P (z : (Fin n → ℝ) × (Fin n → CombRankRow)) := (z.1 ∘ e,z.2 ∘ e)
  have hP : Measurable P :=
    (measurable_pi_lambda _ fun i => (measurable_pi_apply (e i)).comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun i => (measurable_pi_apply (e i)).comp measurable_snd)
  have hp (a : ℕ) (i : Option (Fin 3)) :
      Measurable (fun z : (Fin n → ℝ) × (Fin n → CombRankRow) =>
        combReturnPrefixProcess D i (label ∘ e) (P z).1 a (P z).2) :=
    (measurable_combReturnPrefixProcess_joint D i (label ∘ e) a).comp hP
  have hsum (a : ℕ) :
      Measurable (fun z : (Fin n → ℝ) × (Fin n → CombRankRow) =>
        ∑ i : Option (Fin 3), combReturnPrefixProcess D i (label ∘ e) (P z).1 a (P z).2) :=
    Finset.measurable_sum _ fun i _ => hp a i
  exact Measurable.iSup fun a : Fin (min m H+1) =>
    ((hsum a.val).sub_const ((a.val:ℝ)*d)).max measurable_const

theorem measurable_comb_early_exterior_joint {n : ℕ} (D : CombDesign) (label : Fin n → Fin 3)
    (b k : (Fin n → ℝ) → ℕ) (hb : ∀ u, b u ≤ n)
    (hbm : Measurable b) (hkm : Measurable k) (H : ℕ) (d : ℝ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin n → CombRankRow) =>
      combEarlyExterior D label z.1 (b z.1) (k z.1) (hb z.1) H d z.2) := by
  classical
  let Q := (Fin n → ℝ) × (Fin n → CombRankRow)
  let V (a : Fin (n+1)) (c : ℕ) (z : Q) :=
    combEarlyExterior D label z.1 a.val c (Nat.lt_succ_iff.mp a.isLt) H d z.2
  have hm (a : Fin (n+1)) (c : ℕ) : Measurable (V a c) :=
    (measurable_comb_early_stretch_joint D label ..).add
      (measurable_comb_early_stretch_joint D label ..)
  intro E hE
  have he : {z : Q | combEarlyExterior D label z.1 (b z.1) (k z.1) (hb z.1) H d z.2 ∈ E} =
      ⋃ a : Fin (n+1), ⋃ c : ℕ,
        {z : Q | b z.1 = a.val ∧ k z.1 = c} ∩ (V a c) ⁻¹' E := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage]
    constructor
    · intro hz
      exact ⟨⟨b z.1,Nat.lt_succ_of_le (hb z.1)⟩,k z.1,⟨rfl,rfl⟩,hz⟩
    · rintro ⟨a,c,⟨hba,hkc⟩,hz⟩
      simp only [V,← hba,← hkc] at hz
      exact hz
  change MeasurableSet {z : Q | combEarlyExterior D label z.1 (b z.1) (k z.1) (hb z.1) H d z.2 ∈ E}
  rw [he]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun c =>
    (((hbm.comp measurable_fst) (measurableSet_singleton a.val)).inter
      ((hkm.comp measurable_fst) (measurableSet_singleton c))).inter (hm a c hE)

theorem measurable_comb_early_visit_count {n : ℕ} (t : ℝ) :
    Measurable (fun u : Fin n → ℝ => ((Finset.univ : Finset (Fin n)).filter (fun i => u i ≤ t)).card) := by
  classical
  simp only [Finset.card_filter]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

#print axioms measurable_comb_early_stretch_joint
#print axioms measurable_comb_early_exterior_joint
#print axioms measurable_comb_early_visit_count

end

end GW.LEANFULLC
