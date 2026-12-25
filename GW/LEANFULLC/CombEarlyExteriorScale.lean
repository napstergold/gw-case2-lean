import GW.LEANFULLC.CombEarlyExteriorAverage

/-! A polynomial truncation horizon leaves both probability bounds
vanishing. It avoids estimates involving squared logarithms. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace GW.LEANFULLC

noncomputable section

def combEarlyRankMultiplier (D : CombDesign) (j : ℕ) : ℕ :=
  ⌈(D.n j:ℝ)^(1/20:ℝ)⌉₊

def combEarlyHorizon (D : CombDesign) (j : ℕ) : ℕ :=
  combEarlyRankMultiplier D j * ⌈(D.n j:ℝ)*D.a j/D.cells j⌉₊

def combEarlyCellDistance (D : CombDesign) (j : ℕ) : ℕ :=
  16 * combEarlyRankMultiplier D j

theorem comb_early_exterior_scale {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    let n := (D.n j : ℝ)
    let K := (D.cells j : ℝ)
    let N := n*D.a j/K
    let s := D.spacing j
    let M := (combEarlyRankMultiplier D j : ℝ)
    let H := combEarlyHorizon D j
    let B := combEarlyCellDistance D j
    0 < H ∧ 0 < B ∧ (8:ℝ)*H ≤ (B:ℝ)*N ∧
      K ≤ n ∧ (3/4 / (4*D.lambda)^(2/3:ℝ))*n^(1/4:ℝ) ≤ K ∧
      M ≤ 2*n^(1/20:ℝ) ∧ (n^(1/20:ℝ))/230400 ≤ (H:ℝ)*(s/16/4)^2/3600 := by
  intro n K N s M H B
  obtain ⟨hlam, _, _, _, _, _, _, _, _, _, _, hseq, _⟩ := show D.allowed from hD
  have ⟨hK₄,hKl,hKu⟩ := comb_cells_rounded hD j
  have hn : 0 < n := Nat.cast_pos.2 (comb_stage_positive hD j).2
  have hn₁ : 1 ≤ n := by
    change (1:ℝ) ≤ (D.n j:ℝ)
    exact_mod_cast Nat.succ_le_of_lt (comb_stage_positive hD j).2
  have ha := (comb_stage_positive hD j).1
  let C := (4*D.lambda)^(2/3:ℝ)
  have hC : 1 ≤ C := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1)
      (by linarith only [hlam] : 1 ≤ 4*D.lambda) (by norm_num : (0:ℝ) ≤ 2/3)
  have hK : 0 < K := Nat.cast_pos.mpr (by omega)
  have hcut : K ≤ D.a j*n := by
    calc
      _ ≤ D.a j*n^(1/3:ℝ)/C := hKu
      _ ≤ D.a j*n^(1/3:ℝ) := div_le_self (by positivity) hC
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ ha.le
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1/3:ℝ) ≤ 1)
  have hN : 1 ≤ N := by
    change 1 ≤ n*D.a j/K
    exact (le_div_iff₀ hK).2 (by rwa [one_mul,mul_comm n])
  have ha₁ : D.a j ≤ 1 := (hseq j).2.1.trans
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -(j : ℝ)-4 ≤ 0 by have := Nat.cast_nonneg (α := ℝ) j; linarith)).trans_eq (Real.rpow_zero _))
  have hKn : K ≤ n := hcut.trans (mul_le_of_le_one_left hn.le ha₁)
  have hKn' : (3/4 / C)*n^(1/4:ℝ) ≤ K := by
    have hpow : n^(1/4:ℝ) ≤ D.a j*n^(1/3:ℝ) := by
      calc
        _ ≤ n^(-(1/1000:ℝ)+1/3) := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
        _ = n^(-(1/1000:ℝ))*n^(1/3:ℝ) := Real.rpow_add hn _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (hseq j).1 (by positivity)
    exact ((mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 3/4/C)).trans_eq
      (by ring : (3/4/C)*(D.a j*n^(1/3:ℝ)) = 3*(D.a j*n^(1/3:ℝ)/C)/4)).trans hKl
  have hx : 1 ≤ n^(1/20:ℝ) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hn₁
      (by norm_num : (0:ℝ) ≤ 1/20)
  have hM₀ : n^(1/20:ℝ) ≤ M := Nat.le_ceil _
  have hM₁ : M ≤ 2*n^(1/20:ℝ) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ n^(1/20:ℝ) by positivity)
    change M < n^(1/20:ℝ)+1 at h
    linarith only [h,hx]
  have hM : 0 < M := by linarith only [hx,hM₀]
  have hceil₀ : N ≤ (⌈N⌉₊ : ℝ) := Nat.le_ceil _
  have hceil₁ : (⌈N⌉₊ : ℝ) ≤ 2*N := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ N by linarith)
    linarith only [hN,h]
  have hHeq : (H:ℝ) = M*(⌈N⌉₊:ℝ) := by
    simp only [H,combEarlyHorizon,Nat.cast_mul,M,N,K,n]
  have hBeq : (B:ℝ) = 16*M := by
    simp only [B,combEarlyCellDistance,Nat.cast_mul,Nat.cast_ofNat,M]
  have hH₀ : M*N ≤ (H:ℝ) := by rw [hHeq]; exact mul_le_mul_of_nonneg_left hceil₀ hM.le
  have hH₁ : (H:ℝ) ≤ M*(2*N) := by rw [hHeq]; exact mul_le_mul_of_nonneg_left hceil₁ hM.le
  have hHp : 0 < (H:ℝ) := (mul_pos hM (by linarith only [hN])).trans_le hH₀
  have hBp : 0 < (B:ℝ) := by rw [hBeq]; positivity
  have hscale : D.lambda ≤ s*Real.sqrt N := (comb_early_cell_scale hD j).2.1
  have hsq : 64 ≤ N*s^2 := by
    have hz : (s*Real.sqrt N)^2 = N*s^2 := by rw [mul_pow,Real.sq_sqrt (by linarith only [hN]),mul_comm]
    rw [← hz]
    exact (show (64:ℝ) = 8^2 by norm_num) ▸ pow_le_pow_left₀ (by norm_num) (hlam.trans hscale) 2
  refine ⟨Nat.cast_pos.1 hHp,Nat.cast_pos.1 hBp,?_ ,hKn,hKn',hM₁,?_⟩
  · rw [hBeq]
    linarith only [hH₁]
  · have h1 := mul_le_mul_of_nonneg_right hH₀ (sq_nonneg s)
    have h2 := mul_le_mul_of_nonneg_left hsq hM.le
    linarith only [h1,h2,hM₀]

#print axioms comb_early_exterior_scale

end

end GW.LEANFULLC
