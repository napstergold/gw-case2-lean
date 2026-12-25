import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! A deterministic band controls the score change when the number of
records is replaced by its target value in ESM S8. -/

namespace GW.LEANFULLB

open Finset

/-- The same deterministic band works for any two counts in it and every
score dominated by its nonnegative envelope on the band. -/
theorem fixed_count_band_score_error {lo hi n N : ℕ} (hn₀ : lo ≤ n) (hn₁ : n ≤ hi)
    (hN₀ : lo ≤ N) (hN₁ : N ≤ hi) {f w : ℕ → ℝ}
    (hEnv : ∀ i ∈ Ico lo hi, |f i| ≤ w i) (m : ℝ) :
    |((∑ i ∈ range n, f i) - m) - ((∑ i ∈ range N, f i) - m)| ≤
      ∑ i ∈ Ico lo hi, w i := by
  rw [sub_sub_sub_cancel_right]
  have hband (l u : ℕ) (hl : lo ≤ l) (hu : u ≤ hi) :
      |∑ i ∈ Ico l u, f i| ≤ ∑ i ∈ Ico lo hi, w i := by
    have hsub : Ico l u ⊆ Ico lo hi := fun i hi' => by
      rw [mem_Ico] at hi' ⊢
      exact ⟨hl.trans hi'.1, hi'.2.trans_le hu⟩
    calc
      _ ≤ ∑ i ∈ Ico l u, |f i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Ico l u, w i := sum_le_sum fun i hi' => hEnv i (hsub hi')
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun i hi' _ =>
        (abs_nonneg _).trans (hEnv i hi')
  rcases le_total N n with h | h
  · rw [← sum_Ico_eq_sub _ h]
    exact hband N n hN₀ hn₁
  · rw [abs_sub_comm, ← sum_Ico_eq_sub _ h]
    exact hband n N hn₀ hN₁

#print axioms fixed_count_band_score_error

end GW.LEANFULLB
