import GW.LEANFULLC.ResidualScales
import GW.LEANFULLC.AnchorTest

/-! Rates of the integrated removed-pair bound at the smoothing scales of (R6). -/

open Filter Set MeasureTheory
open scoped NNReal Topology

namespace GW.LEANFULLC

open LEANANC (rowMeasure)
private abbrev I := LEANANC.unitInterval

theorem rough_removed_slope_scales {S γ : ℝ} (hS : 0 < S) (hS₁ : S ≤ 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    let α := γ/(1+γ)
    let P := 1+768/(α*γ)
    let τ := S^(8/α)
    let δ := τ^(8/γ)
    let ε := δ^(4 : ℕ)
    τ^α = S^8 ∧ τ ≤ S^8 ∧
      ε/(τ*δ) ≤ 1 ∧ 1/(S*(τ*δ)) ≤ S^(-P) := by
  intro α P τ δ ε
  have hα : 0 < α := by dsimp [α]; positivity
  have hα₁ : α ≤ 1 := (div_le_iff₀ (by linarith : 0 < 1+γ)).mpr (by linarith)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hS _
  have hτeq : τ^α = S^8 := by
    dsimp only [τ]
    rw [← Real.rpow_mul hS.le, div_mul_cancel₀ _ hα.ne', ← Real.rpow_natCast]
    norm_num
  have hExp : (8 : ℝ) ≤ 8/α := (le_div_iff₀ hα).mpr (by linarith only [hα₁])
  have hτS : τ ≤ S^8 := by
    convert Real.rpow_le_rpow_of_exponent_ge' hS.le hS₁ (by norm_num : (0 : ℝ) ≤ 8) hExp using 1
    norm_num [← Real.rpow_natCast]
  have hτ₁ := hτS.trans (pow_le_one₀ hS.le hS₁)
  refine ⟨hτeq,hτS,(rough_cutoff_scale_inequalities hS hS₁ hγ hγ₁).2.2.2.1.trans hτ₁,?_⟩
  have hden : 0 < α*γ := mul_pos hα hγ
  have hexp : 1+(8/α+(8/α)*(8/γ)) ≤ P := by
    have heq : 8/α+(8/α)*(8/γ) = (8*γ+64)/(α*γ) := by
      field_simp [hα.ne', hγ.ne']
      ring
    rw [heq]
    exact add_le_add_left (div_le_div_of_nonneg_right (by linarith) hden.le) 1
  have hprod : S*(τ*δ) = S^(1+(8/α+(8/α)*(8/γ))) := by
    change S*(S^(8/α)*(S^(8/α))^(8/γ)) = _
    rw [← Real.rpow_mul hS.le, ← Real.rpow_add hS, Real.rpow_add hS (1 : ℝ), Real.rpow_one]
  rw [hprod, one_div, ← Real.rpow_neg hS.le]
  exact Real.rpow_le_rpow_of_exponent_ge hS hS₁ (neg_le_neg hexp)

/-- The square root of the integrated distance contribution at the
cutoff scales. The coefficient here is fixed as the sample grows. -/
theorem rough_removed_distance_majorant {S γ L A F C d : ℝ} (hS : 0 < S) (hS₁ : S ≤ 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hL : 0 ≤ L) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hC : 0 ≤ C) (hd : 0 < d) :
    let α := γ/(1+γ)
    let τ := S^(8/α)
    let δ := τ^(8/γ)
    let ε := δ^(4 : ℕ)
    let H := Real.log (2/ε)
    L ≤ A*(1+H)/(S*(τ*δ)) →
    Real.sqrt (((1+C)*τ^α)*(2*(L*ε)^2+8*(F/S)^2)*(2*H) +
      (4*(F/S)^2/d)*(2*τ)) ≤
      Real.sqrt ((1+C)*(4*A^2+16*F^2)+8*F^2/d)*((1+H)^2*S^3) := by
  intro α τ δ ε H hLb
  obtain ⟨hτ,hδ,hε,hε₁,_⟩ := rough_smoothing_scales hS hS₁ hγ
  obtain ⟨hτeq,hτS,hετ,_⟩ := rough_removed_slope_scales hS hS₁ hγ hγ₁
  have hH : 0 ≤ H := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  let Q := 1+H
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hQH : H ≤ Q := by dsimp [Q]; linarith
  have hLe : L*ε ≤ A*Q/S := calc
    _ ≤ A*Q/(S*(τ*δ))*ε := mul_le_mul_of_nonneg_right hLb hε.le
    _ = A*Q/S*(ε/(τ*δ)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hετ
  have hFQ : F/S ≤ F*Q/S := div_le_div_of_nonneg_right (le_mul_of_one_le_right hF hQ) hS.le
  have hcD : 0 ≤ (1+C)*(4*A^2+16*F^2)+8*F^2/d := by positivity
  have hSq : 0 ≤ Q^2*S^3 := by positivity
  change Real.sqrt _ ≤ Real.sqrt _ * (Q^2*S^3)
  rw [← Real.sqrt_sq hSq, ← Real.sqrt_mul hcD]
  apply Real.sqrt_le_sqrt
  rw [hτeq]
  have hnear :
      ((1+C)*S^8)*(2*(L*ε)^2+8*(F/S)^2)*(2*H) ≤
        (1+C)*(4*A^2+16*F^2)*(Q^2*S^3)^2 := calc
    _ ≤ ((1+C)*S^8)*(2*(A*Q/S)^2+8*(F*Q/S)^2)*(2*Q) := by
      apply mul_le_mul _ (mul_le_mul_of_nonneg_left hQH (by norm_num))
        (by positivity) (by positivity)
      gcongr
    _ = (1+C)*(4*A^2+16*F^2)*(Q^3*S^6) := by field_simp [hS.ne']; ring
    _ ≤ _ := by
      have hq : Q^3 ≤ Q^4 := by
        rw [pow_succ Q 3]
        exact le_mul_of_one_le_right (pow_nonneg hQ₀ 3) hQ
      rw [mul_pow, ← pow_mul Q 2 2, ← pow_mul S 3 2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity)
  have hfar : 4*(F/S)^2/d*(2*τ) ≤ (8*F^2/d)*(Q^2*S^3)^2 := calc
    _ ≤ 4*(F/S)^2/d*(2*S^8) := by gcongr
    _ = (8*F^2/d)*S^6 := by field_simp [hS.ne']; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show S^6 = (S^3)^2 by ring]
      exact pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hQ)) 2
  calc
    _ ≤ _ := add_le_add hnear hfar
    _ = _ := by ring

/-- Both parts of the removed-pair bound tend to zero after division by
the cube-root rate. The first majorant comes from the distance term and
the removed endpoint. The square root comes from the fitted error in
the second Cauchy–Schwarz factor. -/
theorem rough_removed_normalized_majorant {ξ γ : ℝ} (hξ : 0 < ξ) (K₁ K₂ : ℝ) :
    Tendsto (fun n : ℝ =>
      let α := γ/(1+γ)
      let S := n^(-ξ)
      let τ := S^(8/α)
      let δ := τ^(8/γ)
      let ε := δ^(4 : ℕ)
      let H := Real.log (2/ε)
      let ell := (Real.log n)^(1/6 : ℝ)
      K₁*ell*((1+H)^2*S^3) + K₂*Real.sqrt ((1+H)^2*(ell^3*n^(-1/6 : ℝ)))) atTop (𝓝 0) := by
  let a := 1+Real.log 2
  let b := 256*ξ/((γ/(1+γ))*γ)
  have h₁ := (rough_residual_log_decay hξ a b).const_mul K₁
  have hnegative : (-1/18 : ℝ) < 0 := by norm_num
  have hpow := LeanHalv.power_log_vanishes hnegative (1/2)
  have hlog := (LeanHalv.power_log_vanishes hnegative 1).const_mul b
  have hconstant := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/18)).const_mul a
  have h₂ := (((hconstant.add hlog).pow 2).mul hpow).sqrt.const_mul K₂
  simp only [Real.rpow_one, mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Real.sqrt_zero] at h₁ h₂
  have hlim := h₁.add h₂
  rw [zero_add] at hlim
  refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun n hn => ?_)
  · have hn₀ : 0 < n := zero_lt_one.trans hn
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn.le
    have hH := rough_cutoff_log (ξ := ξ) (γ := γ) hn₀
    dsimp only at hH ⊢
    rw [hH, show ((Real.log n)^(1/6 : ℝ))^ (3 : ℕ) = (Real.log n)^(1/2 : ℝ) from by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogn]
      norm_num]
    congr 1
    · dsimp only [a,b]; ring
    · apply congrArg (fun z : ℝ => K₂*Real.sqrt z)
      have hpower : (n^(-1/18 : ℝ))^ (2 : ℕ)*n^(-1/18 : ℝ) = n^(-1/6 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn₀.le, ← Real.rpow_add hn₀]
        norm_num
      rw [← hpower]
      dsimp only [a,b]
      ring

#print axioms rough_removed_slope_scales
#print axioms rough_removed_distance_majorant
#print axioms rough_removed_normalized_majorant

end GW.LEANFULLC
