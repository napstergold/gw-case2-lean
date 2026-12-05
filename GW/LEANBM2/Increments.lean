import GW.LEANBM.Brownian
import Mathlib.Data.Finset.Sort

/-! The exterior increment vector factors through the increments outside a sorted gap. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GW.LEANBM2

/-- Usual independent increments, tested along nondecreasing sequences.
Finite grids can be padded by their terminal value. -/
def IndependentIncrements {T Ω : Type*} [Preorder T] [MeasurableSpace Ω]
    (W : T → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ t : ℕ → T, Monotone t →
    iIndepFun (fun i ω => W (t (i + 1)) ω - W (t i) ω) P

set_option maxHeartbeats 500000 in
theorem indepFun_exterior_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → ℝ} (hW : ∀ q : ℚ, Measurable (W q))
    (hind : IndependentIncrements (fun q : ℚ => W q) P)
    {a b : ℚ} (hab : a < b) (s : Finset ℚ) :
    IndepFun (fun ω (q : s) => LEANBM.exteriorIncrement W a b ω q)
      (fun ω => W b ω - W a ω) P := by
  classical
  let S := insert a (insert b s)
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨a, by simp [S]⟩
  let e := S.orderIsoOfFin rfl
  let t (i : ℕ) : ℚ :=
    e ⟨min i (S.card - 1), (min_le_right _ _).trans_lt (by omega)⟩
  let idx (q : S) : ℕ := (e.symm q).val
  have ht : Monotone t := by
    intro i j hij
    exact e.monotone (show min i (S.card - 1) ≤ min j (S.card - 1) from
      min_le_min_right _ hij)
  have hidx (q : S) : t (idx q) = q := by
    have hle : idx q ≤ S.card - 1 := by
      have := (e.symm q).isLt
      dsimp [idx]
      omega
    simp [t, idx, min_eq_left hle]
  let ia := idx ⟨a, by simp [S]⟩
  let ib := idx ⟨b, by simp [S]⟩
  have hta : t ia = a := hidx _
  have htb : t ib = b := hidx _
  have hiab : ia ≤ ib := by
    by_contra! h
    have := ht h.le
    rw [hta, htb] at this
    exact (not_le.mpr hab) this
  let D (i : ℕ) (ω : Ω) := W (t (i + 1)) ω - W (t i) ω
  let G := Finset.Ico ia ib
  let E := Finset.range S.card \ G
  have hdis : Disjoint E G := Finset.disjoint_sdiff.symm
  have hD := hind t ht
  have hgroups := hD.indepFun_finset E G hdis (fun i => (hW _).sub (hW _))
  have htel (i j : ℕ) (hij : i ≤ j) (ω : Ω) :
      (∑ k ∈ Finset.Ico i j, D k ω) = W (t j) ω - W (t i) ω := by
    rw [Finset.sum_Ico_eq_sub _ hij]
    unfold D
    rw [Finset.sum_range_sub (fun k => W (t k) ω),
      Finset.sum_range_sub (fun k => W (t k) ω)]
    ring
  let iq (q : s) := idx ⟨q, by simp [S, q.property]⟩
  have htq (q : s) : t (iq q) = q := hidx _
  have hleft (q : s) (hq : (q : ℚ) ≤ a) : iq q ≤ ia :=
    e.symm.monotone hq
  have hright (q : s) (hq : b ≤ (q : ℚ)) : ib ≤ iq q :=
    e.symm.monotone hq
  have hE (i j : ℕ) (hj : j < S.card) (hout : j ≤ ia ∨ ib ≤ i) :
      Finset.Ico i j ⊆ E := by
    intro k hk
    obtain ⟨hki, hkj⟩ := Finset.mem_Ico.mp hk
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hkj.trans hj), ?_⟩
    intro hg
    obtain ⟨hka, hkb⟩ := Finset.mem_Ico.mp hg
    omega
  let left (q : s) : Finset E := (Finset.Ico (iq q) ia).subtype (· ∈ E)
  let right (q : s) : Finset E := (Finset.Ico ib (iq q)).subtype (· ∈ E)
  let f (x : E → ℝ) (q : s) :=
    if (q : ℚ) ≤ a then -(∑ k ∈ left q, x k)
    else if b ≤ (q : ℚ) then ∑ k ∈ right q, x k else 0
  let g (x : G → ℝ) := ∑ k : G, x k
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro q
    by_cases ha : (q : ℚ) ≤ a
    · simpa only [f, if_pos ha] using (Finset.measurable_sum (left q)
        fun k _ => measurable_pi_apply k).neg
    by_cases hb : b ≤ (q : ℚ)
    · simpa only [f, if_neg ha, if_pos hb] using
        Finset.measurable_sum (right q) fun k _ => measurable_pi_apply k
    · simp [f, ha, hb]
  have hg : Measurable g := Finset.measurable_sum _ fun k _ => measurable_pi_apply k
  have hleftSum (q : s) (ω : Ω) :
      (∑ k ∈ left q, D k ω) = ∑ k ∈ Finset.Ico (iq q) ia, D k ω := by
    exact Finset.sum_subtype_of_mem (fun k => D k ω) (p := (· ∈ E))
      (fun k hk => hE (iq q) ia (e.symm _).isLt (Or.inl le_rfl) hk)
  have hrightSum (q : s) (ω : Ω) :
      (∑ k ∈ right q, D k ω) = ∑ k ∈ Finset.Ico ib (iq q), D k ω := by
    exact Finset.sum_subtype_of_mem (fun k => D k ω) (p := (· ∈ E))
      (fun k hk => hE ib (iq q) (e.symm _).isLt (Or.inr le_rfl) hk)
  have hfEq (ω : Ω) : f (fun k => D k ω) = fun q : s => LEANBM.exteriorIncrement W a b ω (q : ℚ) := by
    funext q
    by_cases ha : (q : ℚ) ≤ a
    · simp only [f, LEANBM.exteriorIncrement, if_pos ha, hleftSum,
        htel _ _ (hleft q ha), hta, htq, neg_sub]
    by_cases hb : b ≤ (q : ℚ)
    · simp only [f, LEANBM.exteriorIncrement, if_neg ha, if_pos hb, hrightSum,
        htel _ _ (hright q hb), htb, htq]
    · simp [f, LEANBM.exteriorIncrement, ha, hb]
  have hgEq (ω : Ω) : g (fun k => D k ω) = W b ω - W a ω := by
    change (∑ k : G, D k ω) = _
    rw [Finset.sum_coe_sort G (fun k => D k ω)]
    exact (htel ia ib hiab ω).trans (by rw [hta, htb])
  change IndepFun (fun ω => _) (fun ω => _) P
  have h := hgroups.comp hf hg
  change IndepFun (fun ω => f (fun k => D k ω)) (fun ω => g (fun k => D k ω)) P at h
  simpa only [hfEq, hgEq] using h

#print axioms indepFun_exterior_gap

end GW.LEANBM2
