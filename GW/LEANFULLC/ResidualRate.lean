import GW.LEANFULLC.ResidualBound
import GW.LEANFULLC.ResidualScales
import GW.LEANFULLC.RoughTestWitness

/-! Apply the multiplier, jump and forcing estimates at the cutoff scales
of (R7). All constants below are independent of the cutoff center. -/

open Set MeasureTheory Filter
open scoped NNReal Topology

namespace GW.LEANFULLC

open LEANANC (rowMeasure)
open LEANANCH (cutoffForcing)
private abbrev I := LEANANC.unitInterval
open private smoothedVisits from GW.LEANFULLC.JumpDisplacement

private theorem rough_cutoff_radii_le {S γ : ℝ} (hS : 0 < S) (hS₁ : S ≤ 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    let α := γ/(1+γ)
    let τ := S^(8/α)
    let δ := τ^(8/γ)
    δ ≤ τ ∧ τ ≤ S := by
  intro α τ δ
  have hα : 0 < α := by dsimp [α]; positivity
  have hα₁ : α ≤ 1 := (div_le_iff₀ (by linarith : 0 < 1+γ)).mpr (by linarith)
  have hExp : (1 : ℝ) ≤ 8/α := (le_div_iff₀ hα).mpr (by linarith only [hα₁])
  have hτ : τ ≤ S := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hS.le hS₁ zero_le_one hExp
  have hExp' : (1 : ℝ) ≤ 8/γ := (le_div_iff₀ hγ).mpr (by linarith only [hγ₁])
  refine ⟨?_,hτ⟩
  have hτ₀ : 0 ≤ τ := Real.rpow_nonneg hS.le _
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge' hτ₀ (hτ.trans hS₁) zero_le_one hExp'

set_option maxHeartbeats 700000 in
/-- The ordinary square-integral estimate used before the pairing in (R7). -/
theorem roughResidual_rate {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x v, J (x,v) = J (v,x)) {M A C γ d F₀ B₀ G₀ : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hd : 0 < d)
    (hF₀ : 0 ≤ F₀) (hB₀ : 0 ≤ B₀) (hG₀ : 0 ≤ G₀)
    (hshift : ∀ t : ℝ, 0 < t → t < 1 →
      (∫ x in Icc 0 (1-t), visitRowIncrement J (x+t,x)) ≤ A*t^γ)
    (hreg : ∀ x ∈ I, ∀ z ∈ I, ∀ v ∈ I, |x-v| ≤ 2*d → |z-v| ≤ 2*d →
      |J (x,v)-J (z,v)| ≤ C* |x-z| ^ γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {S : ℝ}, 0 < S → S ≤ 1 → S ≤ d →
      let α := γ/(1+γ)
      let τ := S^(8/α)
      let δ := τ^(8/γ)
      let ε := δ^(4 : ℕ)
      let H := Real.log (2/ε)
      ∀ {f u g : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L f → LipschitzWith L u → Measurable g →
        (∀ x ∈ I, |f x| ≤ F₀/S) → (∀ x ∈ I, |u x-f x| ≤ (L : ℝ)*ε) →
        (L : ℝ) ≤ B₀*(1+H)/(S*(τ*δ)) →
        (∀ x ∈ I, |reflectedSmooth δ g x-g x| ≤ G₀*(δ^γ/S^2)) →
        (∀ x ∈ I, reflectedSmooth δ g x = (τ+reflectedSmooth δ (roughBeta J) x)*f x +
          roughJump (smoothedVisits δ (trimmedVisits J τ)) f ε x) →
        MemLp (roughResidual J τ u g) 2 rowMeasure ∧
          Real.sqrt (∫ x, roughResidual J τ u g x ^ 2 ∂rowMeasure) ≤ K*((1+H)^2*(τ/S)) := by
  let B := F₀+G₀+6*M*B₀
  let Vβ := F₀^2*M*(A+2*M)
  let Vj := (4*F₀*C)^2 + (4*F₀*M)^2*(2*A+1) + (2*F₀/d)^2*M*((1+2*M)*A+M)
  refine ⟨Real.sqrt (3*(B^2+Vβ+3*Vj)), Real.sqrt_nonneg _, ?_⟩
  intro S hS hS₁ hSd α τ δ ε H f u g L hf hu hg hfb hclose hL hgb heq
  obtain ⟨hτ,hδ,hε,hε₁,_⟩ := rough_smoothing_scales hS hS₁ hγ
  obtain ⟨hδτ,hτS⟩ := rough_cutoff_radii_le hS hS₁ hγ hγ₁
  obtain ⟨_,hδγτ,hδγS,hετδ,_⟩ := rough_cutoff_scale_inequalities hS hS₁ hγ hγ₁
  change 0 < τ at hτ
  change 0 < δ at hδ
  change 0 < ε at hε
  change ε ≤ 1 at hε₁
  change δ ≤ τ at hδτ
  change τ ≤ S at hτS
  change δ^γ/τ ≤ τ^2 at hδγτ
  change δ^γ/S^2 ≤ τ/S at hδγS
  change ε/(τ*δ) ≤ τ at hετδ
  have hτ₁ : τ ≤ 1 := hτS.trans hS₁
  have hδ₁ : δ ≤ 1 := hδτ.trans hτ₁
  have hδγ₂ : δ^γ ≤ τ^2 := calc
    _ ≤ τ^2*τ := (div_le_iff₀ hτ).mp hδγτ
    _ ≤ τ^2 := mul_le_of_le_one_right (sq_nonneg _) hτ₁
  have hδγ₁ : δ^γ ≤ τ := hδγ₂.trans (by simpa [pow_two] using mul_le_of_le_one_right hτ.le hτ₁)
  have hH : 0 ≤ H := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  have hH2 : 1+H ≤ (1+H)^2 := by nlinarith only [hH, sq_nonneg H]
  let U := τ/S
  let V := (1+H)^2*U
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hUV : U ≤ V := by
    dsimp only [V]
    exact le_mul_of_one_le_left hU (by linarith)
  have hV : 0 ≤ V := hU.trans hUV
  have hHU : H*U ≤ V := mul_le_mul_of_nonneg_right (by linarith) hU
  have hU2V2 : U^2 ≤ V^2 := pow_le_pow_left₀ hU hUV 2
  let G := G₀*(δ^γ/S^2)
  have hG : G ≤ G₀*U := mul_le_mul_of_nonneg_left hδγS hG₀
  have hLe : (L : ℝ)*ε ≤ B₀*(1+H)*U := calc
    _ ≤ (B₀*(1+H)/(S*(τ*δ)))*ε := mul_le_mul_of_nonneg_right hL hε.le
    _ = (B₀*(1+H)/S)*(ε/(τ*δ)) := by ring
    _ ≤ (B₀*(1+H)/S)*τ := mul_le_mul_of_nonneg_left hετδ (by positivity)
    _ = _ := by dsimp [U]; ring
  have hrem : (M+6*M*H)*(L : ℝ)*ε ≤ (6*M*B₀)*V := calc
    _ = (M+6*M*H)*((L : ℝ)*ε) := by ring
    _ ≤ (6*M*(1+H))*(B₀*(1+H)*U) :=
      mul_le_mul (by nlinarith only [hM₀]) hLe (by positivity) (by positivity)
    _ = _ := by dsimp [V]; ring
  have hB : τ*(F₀/S)+G+(M+6*M*H)*(L : ℝ)*ε ≤ B*V := calc
    _ ≤ (F₀+G₀)*U+(6*M*B₀)*V := by
      have he : τ*(F₀/S) = F₀*U := by dsimp [U]; ring
      rw [he]
      exact (add_le_add (add_le_add_left hG _) hrem).trans_eq (by ring)
    _ ≤ (F₀+G₀)*V+(6*M*B₀)*V := add_le_add_right
      (mul_le_mul_of_nonneg_left hUV (by positivity)) _
    _ = _ := by dsimp [B]; ring
  have hBnon : 0 ≤ τ*(F₀/S)+G+(M+6*M*H)*(L : ℝ)*ε := by dsimp [G]; positivity
  have hB2 := pow_le_pow_left₀ hBnon hB 2
  have hβraw := roughBeta_reflected_integral_sq hJ hM₀ hM hA hγ.le hγ₁ hδ hδ₁ hshift
  have hβ : (F₀/S)^2*(∫ x, (roughBeta J x-reflectedSmooth δ (roughBeta J) x)^2 ∂rowMeasure) ≤ Vβ*V^2 := calc
    _ ≤ (F₀/S)^2*(M*((A+2*M)*δ^γ)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hs (x : ℝ) : (roughBeta J x-reflectedSmooth δ (roughBeta J) x)^2 =
          (reflectedSmooth δ (roughBeta J) x-roughBeta J x)^2 := by ring
      simp_rw [hs]
      exact hβraw
    _ = (Vβ/S^2)*δ^γ := by dsimp [Vβ]; ring
    _ ≤ (Vβ/S^2)*τ^2 := mul_le_mul_of_nonneg_left hδγ₂ (by dsimp [Vβ]; positivity)
    _ = Vβ*U^2 := by dsimp [U]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hU2V2 (by dsimp [Vβ]; positivity)
  obtain ⟨hjLp,hj⟩ := roughJump_coefficient_integral_sq hJ hM₀ hM hsym hA hC
    hγ.le hγ₁ hτ hd hδ hδ₁ (hδτ.trans (hτS.trans hSd)) hε hε₁ hshift hreg
    (div_nonneg hF₀ hS.le) hf hfb
  have hnear : 4*(F₀/S)*H*C*δ^γ ≤ (4*F₀*C)*V := calc
    _ = (4*F₀*C*H/S)*δ^γ := by ring
    _ ≤ (4*F₀*C*H/S)*τ := mul_le_mul_of_nonneg_left hδγ₁ (by positivity)
    _ = (4*F₀*C)*(H*U) := by dsimp [U]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hHU (by positivity)
  have hrow : (2*A/τ+1)*δ^γ ≤ (2*A+1)*τ^2 := calc
    _ = 2*A*(δ^γ/τ)+δ^γ := by ring
    _ ≤ 2*A*τ^2+τ^2 := add_le_add (mul_le_mul_of_nonneg_left hδγτ (by positivity)) hδγ₂
    _ = _ := by ring
  have hfar : ((1+2*M/τ)*A+M)*δ^γ ≤ ((1+2*M)*A+M)*τ^2 := calc
    _ = (A+M)*δ^γ+2*M*A*(δ^γ/τ) := by ring
    _ ≤ (A+M)*τ^2+2*M*A*τ^2 := add_le_add (mul_le_mul_of_nonneg_left hδγ₂ (by positivity))
      (mul_le_mul_of_nonneg_left hδγτ (by positivity))
    _ = _ := by ring
  have hj₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 4*(F₀/S)*H*C*δ^γ) hnear 2
  have hj₂ : (4*(F₀/S)*H*M)^2*((2*A/τ+1)*δ^γ) ≤ (4*F₀*M)^2*(2*A+1)*V^2 := calc
    _ ≤ (4*(F₀/S)*H*M)^2*((2*A+1)*τ^2) := mul_le_mul_of_nonneg_left hrow (sq_nonneg _)
    _ = (4*F₀*M)^2*(2*A+1)*(H*U)^2 := by dsimp [U]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hH hU) hHU 2) (by positivity)
  have hj₃ : (2*(F₀/S)/d)^2*(M*(((1+2*M/τ)*A+M)*δ^γ)) ≤
      (2*F₀/d)^2*M*((1+2*M)*A+M)*V^2 := calc
    _ ≤ (2*(F₀/S)/d)^2*(M*(((1+2*M)*A+M)*τ^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfar hM₀) (sq_nonneg _)
    _ = (2*F₀/d)^2*M*((1+2*M)*A+M)*U^2 := by dsimp [U]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hU2V2 (by positivity)
  have hj' := hj.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hj₁ hj₂) hj₃) (by norm_num : (0 : ℝ) ≤ 3))
  have hj'' : (∫ x, (roughJump (trimmedVisits J τ) f ε x -
      roughJump (smoothedVisits δ (trimmedVisits J τ)) f ε x)^2 ∂rowMeasure) ≤ (3*Vj)*V^2 :=
    hj'.trans_eq (by dsimp [Vj]; ring)
  obtain ⟨hLp,hres⟩ := roughResidual_integral_sq hJ hM₀ hM hδ hτ hε hε₁
    (div_nonneg hF₀ hS.le) hf hu hg hfb hclose hgb heq hjLp
  refine ⟨hLp, ?_⟩
  calc
    _ ≤ Real.sqrt (3*(B^2+Vβ+3*Vj)*V^2) := by
      apply Real.sqrt_le_sqrt
      refine hres.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hB2 hβ) hj'')
        (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_)
      ring
    _ = _ := by
      rw [Real.sqrt_mul (by dsimp [Vβ, Vj]; positivity), Real.sqrt_sq hV]

#print axioms roughResidual_rate

end GW.LEANFULLC
