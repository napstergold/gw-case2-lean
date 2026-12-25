import GW.LEANFULLC.CombElimination
import GW.LEANFULLC.CombCollarMeasure

/-! The choice of the retained interval at every sample size in S10.2. -/

namespace GW.LEANFULLC

theorem comb_resolution_stage {D : CombDesign} (h : D.allowed) (n : ℕ) :
    ∃ j : ℕ, (n:ℝ)^(6/1000:ℝ) < D.n j ∧
      ∀ k < j, (D.n k : ℝ) ≤ (n:ℝ)^(6/1000:ℝ) := by
  have hseq := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hsize (k : ℕ) : k ≤ D.n k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have hs := (hseq k).2.2.2.1; omega
  let r := (n:ℝ)^(6/1000:ℝ)
  let k := ⌈r⌉₊ + 1
  have hk : r < (k:ℝ) := by
    have hh := Nat.le_ceil r
    dsimp [k]
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hex : ∃ j : ℕ, r < (D.n j : ℝ) :=
    ⟨k,hk.trans_le (by exact_mod_cast hsize k)⟩
  exact ⟨Nat.find hex,Nat.find_spec hex,fun _ hlt => le_of_not_gt (Nat.find_min hex hlt)⟩

theorem comb_resolution_collar_count {D : CombDesign} (h : D.allowed) :
    ∃ C > (0:ℝ), ∀ {n j : ℕ}, 1 ≤ n →
      (∀ k < j, (D.n k : ℝ) ≤ (n:ℝ)^(6/1000:ℝ)) →
      14+8*∑ k ∈ Finset.range j, (D.cells k : ℝ) ≤ C*(n:ℝ)^(2/1000:ℝ) := by
  let A := (4*D.lambda)^(2/3:ℝ)
  have hlam : 0 < D.lambda := by linarith only [h.1]
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨14+A⁻¹,by positivity,?_⟩
  intro n j hn hj
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn₁
  have hcount := (comb_old_stage_cells_and_widths h (Finset.range j) hn₀
    (fun k hk => hj k (Finset.mem_range.mp hk))).1
  have hn' : 1 ≤ (n:ℝ)^(1/500:ℝ) := Real.one_le_rpow hn₁ (by norm_num)
  rw [show (2/1000:ℝ) = 1/500 by norm_num]
  change (∑ k ∈ Finset.range j, (D.cells k : ℝ)) ≤ (n:ℝ)^(1/500:ℝ)/(8*A) at hcount
  calc
    _ ≤ 14+8*((n:ℝ)^(1/500:ℝ)/(8*A)) := by gcongr
    _ = 14+A⁻¹*(n:ℝ)^(1/500:ℝ) := by ring
    _ ≤ _ := by
      rw [add_mul]
      linarith only [mul_le_mul_of_nonneg_left hn' (by norm_num : (0:ℝ) ≤ 14)]

#print axioms comb_resolution_stage
#print axioms comb_resolution_collar_count

end GW.LEANFULLC
