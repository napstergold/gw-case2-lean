import GW.LEANFCLT3.Trace
import Mathlib.Tactic.Ring

/-! For the retained-score encoding, a mark contributes exactly once
across disjoint cells, and the continuous trace readout is a prefix sum. -/

open Set

namespace GW.LEANFCLT3

noncomputable def markedInterval (t y a b : ℝ) : ℝ :=
  if t ∈ Ioc a b then y else 0

theorem markedInterval_mul_eq_zero {t y a b c d : ℝ} (h : b ≤ c) :
    markedInterval t y a b * markedInterval t y c d = 0 := by
  classical
  by_cases ht : t ∈ Ioc a b
  · have ht' : t ∉ Ioc c d := fun hcd ↦ (not_lt_of_ge (ht.2.trans h)) hcd.1
    simp [markedInterval, ht, ht']
  · simp [markedInterval, ht]

private theorem markedInterval_split {t y a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    markedInterval t y a b + markedInterval t y b c = markedInterval t y a c := by
  classical
  by_cases ht : t ≤ b
  · have hmid : t ∉ Ioc b c := fun h ↦ (not_lt_of_ge ht) h.1
    simp [markedInterval, mem_Ioc, ht, ht.trans hbc, hmid, not_lt_of_ge ht]
  · have hbt : b < t := lt_of_not_ge ht
    have hat : a < t := hab.trans_lt hbt
    simp [markedInterval, mem_Ioc, ht, hbt, hat]

theorem sum_markedInterval_eq_prefix {u : ℕ → ℝ}
    (hu : Monotone u) (t y : ℝ) (j : ℕ) :
    (∑ i ∈ Finset.range j, markedInterval t y (u i) (u (i + 1))) =
      markedInterval t y (u 0) (u j) := by
  induction j with
  | zero => simp [markedInterval, mem_Ioc, not_lt_of_ge]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    exact markedInterval_split (hu (Nat.zero_le j)) (hu (Nat.le_succ j))

/-- The increment-to-trace map in the finite-dimensional continuous mapping
step. Trace indices can repeat or occur out of order. -/
noncomputable def prefixReadout {I : Type*} {d : ℕ} (cut : I → Fin (d + 1))
    (x : Fin d → ℝ) (i : I) : ℝ :=
  ∑ j : Fin d, if (j : ℕ) < (cut i : ℕ) then x j else 0

theorem continuous_prefixReadout {I : Type*} {d : ℕ} (cut : I → Fin (d + 1)) :
    Continuous (prefixReadout cut) := by
  apply continuous_pi
  intro i
  apply continuous_finset_sum
  intro j _
  by_cases hj : (j : ℕ) < (cut i : ℕ)
  · simpa only [if_pos hj] using (continuous_apply j : Continuous (fun x : Fin d → ℝ ↦ x j))
  · simpa only [if_neg hj] using (continuous_const : Continuous (fun _ : Fin d → ℝ ↦ (0 : ℝ)))

theorem prefixReadout_markedInterval {I : Type*} {d : ℕ} (cut : I → Fin (d + 1))
    {u : ℕ → ℝ} (hu : Monotone u) (t y : ℝ) (i : I) :
    prefixReadout cut (fun j ↦ markedInterval t y (u j) (u (j.val + 1))) i =
      markedInterval t y (u 0) (u (cut i)) := by
  unfold prefixReadout
  rw [← sum_markedInterval_eq_prefix hu]
  let f (j : ℕ) : ℝ := if j < (cut i : ℕ) then markedInterval t y (u j) (u (j + 1)) else 0
  change (∑ j : Fin d, f j) = _
  rw [Fin.sum_univ_eq_sum_range f]
  rw [← Finset.sum_subset (f := f) (Finset.range_mono (Nat.le_of_lt_succ (cut i).isLt))
    (fun j _ hj ↦ if_neg (fun h ↦ hj (Finset.mem_range.mpr h)))]
  exact Finset.sum_congr rfl (fun j hj ↦ if_pos (Finset.mem_range.mp hj))

#print axioms markedInterval_mul_eq_zero
#print axioms sum_markedInterval_eq_prefix
#print axioms continuous_prefixReadout
#print axioms prefixReadout_markedInterval

end GW.LEANFCLT3
