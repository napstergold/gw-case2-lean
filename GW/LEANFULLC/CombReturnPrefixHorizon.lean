import GW.LEANFULLC.CombReturnDiscrepancyCrossing

/-! Restricting the conditional product to the rows before a horizon. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

noncomputable section

private theorem prefix_projection {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    (ν : Fin n → Measure Ω) [∀ j, IsProbabilityMeasure (ν j)] (hk : k ≤ n) :
    MeasurePreserving (fun (w : Fin n → Ω) (j : Fin k) => w (j.castLE hk))
      (Measure.pi ν) (Measure.pi fun j : Fin k => ν (j.castLE hk)) := by
  let p (j : Fin n) := j.val < k
  let e : Fin k ≃ Subtype p :=
    { toFun := fun j => ⟨j.castLE hk, j.isLt⟩
      invFun := fun j => ⟨j.1.val, j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsplit := measurePreserving_piEquivPiSubtypeProd ν p
  have hfst : MeasurePreserving Prod.fst
      ((Measure.pi fun j : Subtype p => ν j).prod (Measure.pi fun j : {j // ¬p j} => ν j))
      (Measure.pi fun j : Subtype p => ν j) := ⟨measurable_fst, by simp⟩
  have hreindex := (measurePreserving_piCongrLeft (fun j : Subtype p => ν j) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ : Subtype p => Ω) e)
  exact hreindex.comp (hfst.comp hsplit)

private theorem prefix_castLE {Ω : Type*} {k n : ℕ} (hk : k ≤ n)
    (X : Fin n → Ω → ℝ) (w : Fin n → Ω) {m : ℕ} (hm : m ≤ k) :
    combReturnPrefix (fun j : Fin k => X (j.castLE hk)) m (fun j => w (j.castLE hk)) =
      combReturnPrefix X m w := by
  classical
  unfold combReturnPrefix
  let e := Fin.castLEEmb hk
  let f (j : Fin n) : ℝ := if j.val < m then X j (w j) else 0
  change ∑ j : Fin k, f (e j) = ∑ j : Fin n, f j
  rw [← Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hn : ¬ j.val < m := by
    intro hjm
    have hjk : j.val < k := hjm.trans_le hm
    exact hj (Finset.mem_map.mpr ⟨⟨j.val, hjk⟩, Finset.mem_univ _, rfl⟩)
  simp [f, hn]

/-- The four processes in (S10.10), indexed by the oracle score and the
three choices of discrepancy label. -/
def combReturnPrefixProcess {n : ℕ} (D : CombDesign) (which : Option (Fin 3))
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (m : ℕ) (w : Fin n → ℝ × Bool) : ℝ :=
  match which with
  | none => |combReturnPrefix (fun j z => combReturnScore z.2 (u j) z.1) m w|
  | some i => combReturnPrefixDiscrepancy D i label u m w

theorem measurable_combReturnPrefixProcess {n : ℕ} (D : CombDesign) (which : Option (Fin 3))
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (m : ℕ) :
    Measurable (combReturnPrefixProcess D which label u m) := by
  cases which with
  | none => exact (measurable_combReturnPrefix (fun j => measurable_combReturnScore (u j)) m).abs
  | some i => exact measurable_combReturnPrefixDiscrepancy D i label u m

private theorem process_castLE {n k : ℕ} (D : CombDesign) (which : Option (Fin 3))
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (w : Fin n → ℝ × Bool) (hk : k ≤ n)
    {m : ℕ} (hm : m ≤ k) :
    combReturnPrefixProcess D which (fun j : Fin k => label (j.castLE hk))
      (fun j => u (j.castLE hk)) m (fun j => w (j.castLE hk)) =
    combReturnPrefixProcess D which label u m w := by
  cases which with
  | none =>
    exact congrArg abs (prefix_castLE hk (fun j z => combReturnScore z.2 (u j) z.1) w hm)
  | some i =>
    simp only [combReturnPrefixProcess, combReturnPrefixDiscrepancy]
    exact iSup_congr fun q =>
      congrArg abs (prefix_castLE hk (combReturnCenteredCut D i label u q) w hm)

/-- The bound (S10.10) with all prefixes stopped at the given horizon
or at the end of the retained list, whichever comes first. -/
theorem comb_return_conditional_prefix_tail {D : CombDesign} (h : D.allowed) {n : ℕ}
    (which : Option (Fin 3)) (label : Fin n → Fin 3) (u : Fin n → ℝ)
    (hu : ∀ j, u j ∈ combCheckpointBand) {H : ℕ} (hH : 0 < H) {v : ℝ} (hv : 0 ≤ v) :
    Measure.pi (fun j => combReturnRowKernel D (label j) (u j))
      {w | ∃ m : Fin (min n H + 1), v ≤ combReturnPrefixProcess D which label u m w} ≤
      30 * ENNReal.ofReal (Real.exp (-(v^2/(1800*(H : ℝ))))) := by
  let k := min n H
  have hk : k ≤ n := min_le_left _ _
  let l (j : Fin k) := label (j.castLE hk)
  let y (j : Fin k) := u (j.castLE hk)
  let ν (j : Fin n) := combReturnRowKernel D (label j) (u j)
  letI (j : Fin n) := comb_return_row_markov h (label j)
  let P (w : Fin n → ℝ × Bool) (j : Fin k) := w (j.castLE hk)
  let E : Set (Fin k → ℝ × Bool) := {w | ∃ m : Fin (k+1),
    v ≤ combReturnPrefixProcess D which l y m w}
  have hE : MeasurableSet E := by
    rw [show E = ⋃ m : Fin (k+1), {w | v ≤ combReturnPrefixProcess D which l y m w} by
      ext w; simp [E]]
    exact MeasurableSet.iUnion fun m =>
      measurableSet_le measurable_const (measurable_combReturnPrefixProcess D which l y m)
  have heq : P ⁻¹' E = {w | ∃ m : Fin (k+1), v ≤ combReturnPrefixProcess D which label u m w} := by
    ext w
    change (∃ m : Fin (k+1), v ≤ combReturnPrefixProcess D which l y m (P w)) ↔ _
    exact exists_congr fun m => by rw [process_castLE D which label u w hk (Nat.le_of_lt_succ m.isLt)]
  change Measure.pi ν _ ≤ _
  rw [← heq, (prefix_projection ν hk).measure_preimage hE.nullMeasurableSet]
  have hkH : (k : ℝ) ≤ (H : ℝ) := by exact_mod_cast min_le_right n H
  have hHr : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  cases which with
  | none =>
    refine (comb_return_conditional_score_crossing h l y (fun j => hu _) hkH hHr hv).trans ?_
    gcongr <;> norm_num
  | some i => exact comb_return_conditional_discrepancy_crossing h i l y hkH hHr hv

#print axioms comb_return_conditional_prefix_tail

end

end GW.LEANFULLC
