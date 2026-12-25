import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-! Product rule bounds for the cutoffs in the common test. -/

open Filter Set
open scoped Topology

namespace GW.LEANFULLC

private theorem abs_iteratedDeriv_mul_le {U : Set ℝ} (hU : IsOpen U)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f U) (hg : ContDiffOn ℝ 3 g U)
    {x : ℝ} (hx : x ∈ U) {j : ℕ} (hj : j ≤ 3) :
    |iteratedDeriv j (fun y => f y*g y) x| ≤
      ∑ k ∈ Finset.range (j+1), (j.choose k : ℝ) *
        |iteratedDeriv k f x| * |iteratedDeriv (j-k) g x| := by
  have heq (l : ℕ) (q : ℝ → ℝ) :
      ‖iteratedFDerivWithin ℝ l q U x‖ = |iteratedDeriv l q x| := by
    rw [iteratedFDerivWithin_of_isOpen l hU hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Real.norm_eq_abs]
  simpa only [heq] using norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx
    (by exact_mod_cast hj)

/-- If both factors have derivative costs of order `R^k`, the
product pays the same power of `R` at order `k`. -/
theorem comb_test_product_bound {U : Set ℝ} (hU : IsOpen U)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f U) (hg : ContDiffOn ℝ 3 g U)
    {x A B R : ℝ} (hx : x ∈ U) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hfB : ∀ k ≤ 3, |iteratedDeriv k f x| ≤ A*R^k)
    (hgB : ∀ k ≤ 3, |iteratedDeriv k g x| ≤ B*R^k) {j : ℕ} (hj : j ≤ 3) :
    |iteratedDeriv j (fun y => f y*g y) x| ≤ 8*A*B*R^j := by
  refine (abs_iteratedDeriv_mul_le hU hf hg hx hj).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (j+1), (j.choose k : ℝ) * A * (B*R^j) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkj : k ≤ j := by have := Finset.mem_range.mp hk; omega
      calc
        _ ≤ (j.choose k : ℝ) * (A*R^k) * (B*R^(j-k)) := by
          gcongr
          · exact hfB k (hkj.trans hj)
          · exact hgB (j-k) (by omega)
        _ = (j.choose k : ℝ) * A * (B*R^j) := by
          rw [show R^j = R^(k+(j-k)) by congr 1; omega, pow_add]
          ring
    _ = (2 : ℝ)^j * A * (B*R^j) := by
      simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
        Nat.cast_ofNat]
    _ ≤ _ := by
      rw [show 8*A*B*R^j = 8*A*(B*R^j) by ring]
      have hpow : (2 : ℝ)^j ≤ 8 :=
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans_eq (by norm_num)
      gcongr

/-- Local smoothness of the return quotient is enough because the
cutoff is supported strictly inside its domain. -/
theorem comb_test_cutoff_product {U K : Set ℝ} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) {f χ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f U) (hχ : ContDiff ℝ 3 χ) (hz : ∀ x ∉ K, χ x = 0)
    {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hfB : ∀ k ≤ 3, ∀ x ∈ K, |iteratedDeriv k f x| ≤ A)
    (hχB : ∀ k ≤ 3, ∀ x, |iteratedDeriv k χ x| ≤ B*R^k) :
    ContDiff ℝ 3 (fun y => f y*χ y) ∧
      ∀ j ≤ 3, ∀ x, |iteratedDeriv j (fun y => f y*χ y) x| ≤ 8*A*B*R^j := by
  have hzero (x : ℝ) (hx : x ∉ K) : (fun y => f y*χ y) =ᶠ[𝓝 x] (fun _ => 0) := by
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ Kᶜ := hK.isOpen_compl.mem_nhds hx
    exact hnear.mono fun y hy => by simp [hz y hy]
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ K
    · exact ((hf.contDiffAt (hU.mem_nhds (hKU hx))).mul hχ.contDiffAt)
    · exact contDiff_const.contDiffAt.congr_of_eventuallyEq (hzero x hx)
  · intro j hj x
    by_cases hx : x ∈ K
    · exact comb_test_product_bound hU hf hχ.contDiffOn (hKU hx) hA hB hR
        (fun k hk => (hfB k hk x hx).trans
          (le_mul_of_one_le_right hA (one_le_pow₀ hR))) (fun k hk => hχB k hk x) hj
    · rw [(hzero x hx).iteratedDeriv_eq j]
      have hzD (k : ℕ) : iteratedDeriv k (0 : ℝ → ℝ) = 0 := by
        induction k with
        | zero => rfl
        | succ k ih => rw [iteratedDeriv_succ, ih, deriv_zero]
      change |iteratedDeriv j (0 : ℝ → ℝ) x| ≤ _
      rw [hzD]
      simpa only [Pi.zero_apply, abs_zero] using (show 0 ≤ 8*A*B*R^j by positivity)

#print axioms comb_test_product_bound
#print axioms comb_test_cutoff_product

end GW.LEANFULLC
