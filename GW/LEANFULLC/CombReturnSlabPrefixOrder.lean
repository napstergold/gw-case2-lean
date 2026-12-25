import GW.LEANFULLC.CombReturnSlabOrder
import GW.LEANFULLC.CombReturnSlabFit

/-! The fitted levels cut each selected order at an initial prefix. -/

open Set Function Finset
open scoped BigOperators

namespace GW.LEANFULLC

open LEANSW (cutCount cutCount_le)
open private comb_cut_mem from GW.LEANFULLC.CombReturnSlabFit

noncomputable section

private theorem finite_prefix_of_lower {m : ℕ} (P : Fin m → Prop)
    (hP : ∀ {i j}, i ≤ j → P j → P i) :
    ∃ k : Fin (m+1), ∀ j : Fin m, P j ↔ j.val < k.val := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter P
  by_cases hs : s.Nonempty
  · let l := s.max' hs
    have hls : l ∈ s := s.max'_mem hs
    refine ⟨⟨l.val+1, Nat.succ_lt_succ l.isLt⟩, fun j => ?_⟩
    have hj : j ∈ s ↔ P j := by simp [s]
    have hl : l ∈ s ↔ P l := by simp [s]
    change P j ↔ j.val < l.val+1
    rw [Nat.lt_succ_iff]
    exact ⟨fun hp => s.le_max' j (hj.2 hp), fun hjl => hP hjl (hl.1 hls)⟩
  · refine ⟨0, fun j => ?_⟩
    simpa using fun hp : P j => hs ⟨j, by simp [s, hp]⟩

/-- On the right slab the backward prefix stops before the first
fitted level at or below the test. On the left slab the forward
prefix includes every fitted level at or below the test. -/
theorem comb_return_slab_order_fit_prefix {n : ℕ} {backward : Bool} {cut y : ℝ}
    {label : Fin n → Option (Fin 3)} {v : Fin n → ℝ} {r : CombReturnSlabRank n}
    (hr : combReturnSlabOrder backward cut label v r) {F : ℝ → ℝ} (hF : Monotone F) :
    ∃ k : Fin (r.1.val+1), ∀ j : Fin r.1.val,
      (if backward then y < F (v (r.2 j)) else F (v (r.2 j)) ≤ y) ↔ j.val < k.val := by
  apply finite_prefix_of_lower
  intro i j hij hj
  have hv := hr.2.monotone hij
  cases backward
  · exact (hF hv).trans hj
  · change -v (r.2 i) ≤ -v (r.2 j) at hv
    exact (show y < F (v (r.2 j)) from hj).trans_le (hF (neg_le_neg_iff.1 hv))

/-- The corresponding prefix can be read as a set of sample indices,
independently of the enumeration used in the likelihood. -/
theorem comb_return_slab_order_fit_range {n : ℕ} {backward : Bool} {cut y : ℝ}
    {label : Fin n → Option (Fin 3)} {v : Fin n → ℝ} {r : CombReturnSlabRank n}
    (hr : combReturnSlabOrder backward cut label v r) {F : ℝ → ℝ} (hF : Monotone F) :
    ∃ k : Fin (r.1.val+1), ∀ j : Fin n,
      (∃ l : Fin r.1.val, l.val < k.val ∧ r.2 l = j) ↔
        j ∈ combReturnSlabRows backward cut label v ∧
          (if backward then y < F (v j) else F (v j) ≤ y) := by
  obtain ⟨k, hk⟩ := comb_return_slab_order_fit_prefix (y := y) hr hF
  refine ⟨k, fun j => ?_⟩
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨hr.1 ▸ mem_range_self l, (hk l).2 hl⟩
  · rintro ⟨hj, hfit⟩
    obtain ⟨l, rfl⟩ : j ∈ range r.2 := hr.1.symm ▸ hj
    exact ⟨l, (hk l).1 hfit, rfl⟩

/-- An ordered prefix contributes one term per sample index. The sum
agrees with the sum over that set of indices in any other order. -/
theorem comb_return_slab_prefix_reindex {n m : ℕ} (e : Fin m ↪ Fin n) {k : ℕ}
    (hk : k ≤ m) {J : Finset (Fin n)}
    (hJ : ∀ j, j ∈ J ↔ ∃ l : Fin m, l.val < k ∧ e l = j) :
    J.card = k ∧ ∀ f : Fin n → ℝ,
      combReturnPrefix (fun l (_ : Unit) => f (e l)) k (fun _ => ()) = ∑ j ∈ J, f j := by
  classical
  let e' : Fin k ↪ Fin n := (Fin.castLEEmb hk).trans e
  have hmap : J = Finset.univ.map e' := by
    ext j
    simp only [hJ, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨l, hl, hj⟩ => ⟨⟨l.val, hl⟩, hj⟩,
      fun ⟨l, hj⟩ => ⟨l.castLE hk, l.isLt, hj⟩⟩
  refine ⟨by rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin], ?_⟩
  intro f
  have he : Finset.univ.filter (fun l : Fin m => l.val < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hl => ⟨⟨l.val, hl⟩, Fin.ext rfl⟩,
      fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
  rw [combReturnPrefix, ← Finset.sum_filter, he, hmap, Finset.sum_map, Finset.sum_map]
  rfl

/-- In the increasing likelihood order the same selected rows lie
between the test-level cut and the slab-end cut. -/
theorem comb_return_slab_likelihood_interval {m j : ℕ} {t : ℕ → ℝ}
    (ht : MonotoneOn t (Set.Iio m)) {F : ℝ → ℝ} (hF : Monotone F)
    (backward : Bool) (cut y : ℝ) :
    let c := cutCount m (F ∘ t) y
    let k := cutCount m t cut
    j ∈ (if backward then Finset.Ico c k else Finset.Ico k c) ↔
      j < m ∧ combReturnSlabSide backward cut (t j) ∧
        (if backward then y < F (t j) else F (t j) ≤ y) := by
  intro c k
  have hcf : (j < m ∧ F (t j) ≤ y) ↔ j < c :=
    comb_cut_mem (fun _ hi _ hj hij => hF (ht hi hj hij))
  have hct : (j < m ∧ t j ≤ cut) ↔ j < k := comb_cut_mem ht
  cases backward
  · change j ∈ Finset.Ico k c ↔ j < m ∧ cut < t j ∧ F (t j) ≤ y
    rw [Finset.mem_Ico, ← hcf, ← not_lt, ← hct, not_and_or, not_le]
    tauto
  · change j ∈ Finset.Ico c k ↔ j < m ∧ t j ≤ cut ∧ y < F (t j)
    rw [Finset.mem_Ico, ← hct, ← not_lt, ← hcf, not_and_or, not_le]
    tauto

#print axioms comb_return_slab_order_fit_prefix
#print axioms comb_return_slab_order_fit_range
#print axioms comb_return_slab_prefix_reindex
#print axioms comb_return_slab_likelihood_interval

end

end GW.LEANFULLC
