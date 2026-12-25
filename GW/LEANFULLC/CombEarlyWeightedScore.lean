import GW.LEANFULLC.CombReturnPotentialMean

/-! The summation by parts at the start of S10.5. Index the rows of a
single early strip from zero and keep both boundary potentials. -/

open scoped BigOperators

namespace GW.LEANFULLC

theorem comb_early_weighted_score_by_parts (P y : ℕ → ℝ) (m : ℕ)
    (hjump : ∀ i < m, (y (i+1)-y i)*P (i+1) = 0) :
    (∑ i ∈ Finset.range (m+1), (1-y i)*(P (i+1)-P i)) =
      (1-y m)*P (m+1)-(1-y 0)*P 0 := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => hjump i (Nat.lt_succ_of_lt hi))]
    linear_combination hjump m (Nat.lt_succ_self m)

theorem comb_early_weighted_score_bound (P y : ℕ → ℝ) (m : ℕ)
    (hjump : ∀ i < m, (y (i+1)-y i)*P (i+1) = 0)
    (hP₀ : 0 ≤ P 0) (hP₁ : 0 ≤ P (m+1)) (hy₀ : 0 ≤ y 0) (hy₁ : y m ≤ 87/100) :
    (13/100:ℝ)*P (m+1)-P 0 ≤
      ∑ i ∈ Finset.range (m+1), (1-y i)*(P (i+1)-P i) := by
  rw [comb_early_weighted_score_by_parts P y m hjump]
  exact sub_le_sub (mul_le_mul_of_nonneg_right (by linarith) hP₁)
    ((mul_le_mul_of_nonneg_right (by linarith : 1-y 0 ≤ 1) hP₀).trans_eq (one_mul _))

open Finset

/-- The outgoing potential can be bounded from the early tooth or from
the following gap and late tooth. The last fitted level of the early
tooth determines which direction supplies the bound. -/
theorem comb_early_outgoing_potential (P y : ℕ → ℝ) (score : ℕ → ℝ → ℝ)
    {k m l : ℕ} (hkm : k ≤ m) (hml : m ≤ l) (hy : Monotone y)
    (hd : ∀ i ∈ Ico k l, score i (y i) = P (i+1)-P i)
    (hP₀ : 0 ≤ P k) (hP₁ : 0 ≤ P m) (hP₂ : 0 ≤ P l)
    {test E L B : ℝ} (hB : 0 ≤ B)
    (hbefore : ∀ i ∈ Ico k m, y i ≤ test → score i test ≤ score i (y i))
    (hafter : ∀ i ∈ Ico m l, test ≤ y i → score i (y i) ≤ score i test)
    (hE : E-B ≤ ∑ i ∈ Ico k m, score i test)
    (hL : L-B ≤ -(∑ i ∈ Ico m l, score i test)) :
    max 0 (min E L)-B ≤ P m := by
  have hsum {a b : ℕ} (hab : a ≤ b) (ha : k ≤ a) (hb : b ≤ l) :
      (∑ i ∈ Ico a b, score i (y i)) = P b-P a := by
    calc
      _ = ∑ i ∈ Ico a b, (P (i+1)-P i) := sum_congr rfl fun i hi => by
        obtain ⟨hai,hib⟩ := mem_Ico.mp hi
        exact hd i (mem_Ico.mpr ⟨ha.trans hai,hib.trans_le hb⟩)
      _ = _ := sum_Ico_sub P hab
  have hbase : min E L-B ≤ P m := by
    by_cases hp : y (m-1) ≤ test
    · have hle : E-B ≤ P m-P k :=
        hE.trans ((sum_le_sum (fun i hi =>
          hbefore i hi ((hy (show i ≤ m-1 by have := (mem_Ico.mp hi).2; omega)).trans hp))).trans_eq
            (hsum hkm le_rfl hml))
      linarith only [hP₀,hle,min_le_left E L]
    · have hle : P l-P m ≤ ∑ i ∈ Ico m l, score i test := by
        rw [← hsum hml hkm le_rfl]
        exact sum_le_sum fun i hi => hafter i hi ((le_of_not_ge hp).trans
          (hy ((Nat.sub_le m 1).trans (mem_Ico.mp hi).1)))
      linarith only [hP₂,hle,hL,min_le_right E L]
  rw [← max_sub_sub_right]
  exact max_le (by linarith only [hB,hP₁]) hbase

#print axioms comb_early_weighted_score_by_parts
#print axioms comb_early_weighted_score_bound
#print axioms comb_early_outgoing_potential

end GW.LEANFULLC
