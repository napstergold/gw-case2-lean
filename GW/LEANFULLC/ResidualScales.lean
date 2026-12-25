import GW.LEANHALV.Scales

/-! Elementary comparisons for the radii used in (R7). -/

open Filter
open scoped Topology

namespace GW.LEANFULLC

theorem rough_cutoff_scale_inequalities {S γ : ℝ} (hS : 0 < S) (hS₁ : S ≤ 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    let α := γ/(1+γ)
    let τ := S^(8/α)
    let δ := τ^(8/γ)
    let ε := δ^(4 : ℕ)
    δ^γ = τ^8 ∧ δ^γ/τ ≤ τ^2 ∧ δ^γ/S^2 ≤ τ/S ∧
      ε/(τ*δ) ≤ τ ∧ Real.sqrt τ/S ≤ S^3 := by
  intro α τ δ ε
  have hα : 0 < α := by dsimp [α]; positivity
  have hα₁ : α ≤ 1 := (div_le_iff₀ (by linarith : 0 < 1+γ)).mpr (by linarith)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hS _
  have hExp : (8 : ℝ) ≤ 8/α :=
    (le_div_iff₀ hα).mpr (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 8) hα₁)
  have hτS : τ ≤ S^8 := calc
    _ ≤ S^(8 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hS.le hS₁ (by norm_num) hExp
    _ = S^((8 : ℕ) : ℝ) := congrArg (fun a : ℝ => S^a) (by norm_num)
    _ = _ := Real.rpow_natCast S 8
  have hS₈ : S^8 ≤ S := calc
    _ = S^((8 : ℕ) : ℝ) := (Real.rpow_natCast S 8).symm
    _ ≤ S^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hS.le hS₁ zero_le_one (by norm_num)
    _ = _ := Real.rpow_one _
  have hτ₁ := (hτS.trans hS₈).trans hS₁
  have hδ : 0 < δ := Real.rpow_pos_of_pos hτ _
  have hδτ : δ ≤ τ := calc
    _ ≤ τ^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hτ.le hτ₁ zero_le_one
      ((le_div_iff₀ hγ).mpr (by linarith))
    _ = _ := Real.rpow_one _
  have hpower : δ^γ = τ^8 := by
    dsimp only [δ]
    rw [← Real.rpow_mul hτ.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have hτ₅ : τ^5 ≤ 1 := pow_le_one₀ hτ.le hτ₁
  have hτ₆ : τ^6 ≤ 1 := pow_le_one₀ hτ.le hτ₁
  have hδ₁ : δ ≤ 1 := hδτ.trans hτ₁
  refine ⟨hpower, ?_, ?_, ?_, ?_⟩
  · rw [hpower, div_le_iff₀ hτ]
    calc
      τ^8 = τ^3*τ^5 := by ring
      _ ≤ τ^3*1 := mul_le_mul_of_nonneg_left hτ₅ (by positivity)
      _ = τ^2*τ := by ring
  · rw [hpower, div_le_div_iff₀ (sq_pos_of_ne_zero hS.ne') hS]
    have hh : τ^7 ≤ S := by
      calc
        _ = τ*τ^6 := by ring
        _ ≤ τ*1 := mul_le_mul_of_nonneg_left hτ₆ hτ.le
        _ ≤ S := by simpa using hτS.trans hS₈
    calc
      τ^8*S = τ*S*(τ^7) := by ring
      _ ≤ τ*S*S := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  · have hδ₃ : δ^3 ≤ τ^2 := by
      calc
        _ = δ^2*δ := by ring
        _ ≤ δ^2*1 := mul_le_mul_of_nonneg_left hδ₁ (sq_nonneg _)
        _ ≤ _ := by simpa only [mul_one] using pow_le_pow_left₀ hδ.le hδτ 2
    rw [div_le_iff₀ (mul_pos hτ hδ)]
    calc
      ε = δ^3*δ := by dsimp [ε]; ring
      _ ≤ τ^2*δ := mul_le_mul_of_nonneg_right hδ₃ hδ.le
      _ = _ := by ring
  · rw [div_le_iff₀ hS]
    calc
      Real.sqrt τ ≤ Real.sqrt (S^8) := Real.sqrt_le_sqrt hτS
      _ = S^4 := by rw [show S^8 = (S^4)^2 by ring, Real.sqrt_sq (by positivity)]
      _ = _ := by ring

theorem rough_cutoff_log {n ξ γ : ℝ} (hn : 0 < n) :
    let α := γ/(1+γ)
    let S := n^(-ξ)
    let τ := S^(8/α)
    let δ := τ^(8/γ)
    let ε := δ^(4 : ℕ)
    Real.log (2/ε) = Real.log 2 + (256*ξ/(α*γ))*Real.log n := by
  intro α S τ δ ε
  have hS : 0 < S := Real.rpow_pos_of_pos hn _
  have hτ : 0 < τ := Real.rpow_pos_of_pos hS _
  have hδ : 0 < δ := Real.rpow_pos_of_pos hτ _
  rw [Real.log_div (by norm_num) (pow_pos hδ 4).ne']
  change Real.log 2 - Real.log (δ^4) = _
  rw [Real.log_pow]
  change Real.log 2 - 4*Real.log (τ^(8/γ : ℝ)) = _
  rw [Real.log_rpow hτ]
  change Real.log 2 - 4*((8/γ)*Real.log (S^(8/α : ℝ))) = _
  rw [Real.log_rpow hS]
  change Real.log 2 - 4*((8/γ)*((8/α)*Real.log (n^(-ξ)))) = _
  rw [Real.log_rpow hn]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- A logarithm from the fitting ball and two from the (R7) residual
are dominated by the three remaining powers of the starting radius. -/
theorem rough_residual_log_decay {ξ : ℝ} (hξ : 0 < ξ) (a b : ℝ) :
    Tendsto (fun n : ℝ => (Real.log n)^(1/6 : ℝ) * (a+b*Real.log n)^2 *
      (n^(-ξ))^3) atTop (𝓝 0) := by
  have hξ' : -ξ < 0 := neg_neg_of_pos hξ
  have hlog := (LeanHalv.power_log_vanishes hξ' 1).const_mul b
  have hconst := (tendsto_rpow_neg_atTop hξ).const_mul a
  have h := (LeanHalv.power_log_vanishes hξ' (1/6)).mul ((hconst.add hlog).pow 2)
  simp only [Real.rpow_one, mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  ring

#print axioms rough_cutoff_scale_inequalities
#print axioms rough_cutoff_log
#print axioms rough_residual_log_decay

end GW.LEANFULLC
