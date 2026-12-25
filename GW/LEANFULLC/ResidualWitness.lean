import GW.LEANFULLC.ResidualRate

/-! The (R7) bound for the smooth test constructed from (R6). -/

open Set MeasureTheory Filter
open scoped NNReal Topology ContDiff

namespace GW.LEANFULLC

open LEANANC (rowMeasure)
open LEANANCH (cutoffForcing)
private abbrev I := LEANANC.unitInterval
open private smoothedVisits from GW.LEANFULLC.JumpDisplacement
open private rough_cutoff_radii_le from GW.LEANFULLC.ResidualRate

set_option maxHeartbeats 600000 in
theorem rough_ridge_residual_pairing {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x v, J (x,v) = J (v,x)) {M A C γ d t D c : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hd : 0 < d) (hDd : D ≤ d)
    (hD : 0 < D) (hc : 0 < c) (hlo : 0 ≤ t-4*D) (hhi : t+4*D ≤ 1)
    (hfloor : ∀ x v, |x-t| ≤ 4*D → |v-t| ≤ 4*D → c ≤ J (x,v))
    (hshift : ∀ s : ℝ, 0 < s → s < 1 →
      (∫ x in Icc 0 (1-s), visitRowIncrement J (x+s,x)) ≤ A*s^γ)
    (hreg : ∀ x ∈ I, ∀ z ∈ I, ∀ v ∈ I, |x-v| ≤ 2*d → |z-v| ≤ 2*d →
      |J (x,v)-J (z,v)| ≤ C*|x-z|^γ)
    {χ η : ℝ → ℝ} {Lχ Lη : ℝ≥0} (hlχ : LipschitzWith Lχ χ) (hlη : LipschitzWith Lη η)
    (hχ : ∀ s, χ s ∈ I) (hη : ∀ s, η s ∈ I)
    (hχ₀ : ∀ s ∈ I, χ s = 0) (hη₀ : ∀ s, 2*D < s → η s = 0) :
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ ∀ {S y : ℝ}, 0 < S → S ≤ 1 → S ≤ d → S < c*(D/2)^2 →
      |y-t| ≤ D →
      let F₀ := M/(c*(D/2)^2)
      let α := γ/(1+γ)
      let P := 1+768/(α*γ)
      let τ := S^(8/α)
      let δ := τ^(8/γ)
      let ε := δ^(4 : ℕ)
      let H := Real.log (2/ε)
      let g := cutoffForcing (fun x v => J (x,v)) χ η y S
      ∃ (u : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L u ∧ (∀ x, u x ∈ Icc 0 (F₀/S)) ∧
        (L : ℝ) ≤ B*(1+H)/(S*(τ*δ)) ∧
        ContDiff ℝ 3 (fun x => q x*u x) ∧ q 0*u 0 = 0 ∧ q 1*u 1 = 0 ∧
        (∀ j ≤ 3, ∀ x ∈ I, |iteratedDeriv j (fun x => q x*u x) x| ≤ B*S^(-P)) ∧
        ∀ {e : ℝ → ℝ} {E : ℝ}, Measurable e →
          MemLp (fun x => e x*Real.sqrt (pooledRowMass J x)) 2 rowMeasure →
          Real.sqrt (∫ x, (e x*Real.sqrt (pooledRowMass J x))^2 ∂rowMeasure) ≤ E →
          Integrable (fun x => e x*roughResidual J τ u g x) rowMeasure ∧
          |∫ x, e x*roughResidual J τ u g x ∂rowMeasure| ≤ K*E*((1+H)^2*S^3) := by
  let F₀ := M/(c*(D/2)^2)
  let G₀ := M*(1+(Lχ : ℝ)+(Lη : ℝ))+C
  have hF₀ : 0 ≤ F₀ := by dsimp [F₀]; positivity
  have hG₀ : 0 ≤ G₀ := by dsimp [G₀]; positivity
  obtain ⟨B₁,B₂,hB₁,hB₂,hw⟩ := rough_ridge_test_witness
  let B := 4*B₁*M*(1+F₀)+B₂*F₀
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨K,hK,hr⟩ := roughResidual_rate hJ hsym hM₀ hM hA hC hγ hγ₁ hd hF₀ hB hG₀ hshift hreg
  refine ⟨F₀+K,B,by positivity,hB,?_⟩
  intro S y hS hS₁ hSd hsmall hyt F' α P τ δ ε H g
  obtain ⟨hτ,hδ,hε,hε₁,_⟩ := rough_smoothing_scales hS hS₁ hγ
  obtain ⟨hδτ,hτS⟩ := rough_cutoff_radii_le hS hS₁ hγ hγ₁
  have hδ₁ := hδτ.trans (hτS.trans hS₁)
  have hy : y ∈ I := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hyt
    exact ⟨by linarith, by linarith⟩
  have hH : 0 ≤ H := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  obtain ⟨f,u,L,hL,hf,heq,hfLip,_,huLip,huf,hclose,huc,hq0,hq1,hDtest⟩ :=
    hw hJ hM₀ hM hD hc hlo hhi hfloor hyt hS hS₁ hγ hlχ.continuous.measurable
      hlη.continuous.measurable hχ hη hχ₀ hη₀
  have hLb : (L : ℝ) ≤ B*(1+H)/(S*(τ*δ)) := by
    rw [hL]
    change B₁*(M/S+M*(F₀/S)+4*M*(F₀/S)*H)/(τ*δ) ≤ B*(1+H)/(S*(τ*δ))
    conv_rhs => rw [← div_div]
    rw [div_le_div_iff_of_pos_right (mul_pos hτ hδ)]
    have hnum : B₁*(M/S+M*(F₀/S)+4*M*(F₀/S)*H) = B₁*M*(1+F₀+4*F₀*H)/S := by ring
    rw [hnum, div_le_div_iff_of_pos_right hS]
    calc
      _ ≤ B₁*M*(4*(1+F₀)*(1+H)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [hF₀,hH]
      _ = (4*B₁*M*(1+F₀))*(1+H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hB₂ hF₀)) (by positivity)
  refine ⟨u,L,huLip,huf,hLb,huc,hq0,hq1,?_,?_⟩
  · intro j hj x hx
    have h' : B₂*F₀ ≤ B := le_add_of_nonneg_left (by positivity)
    exact (hDtest j hj x hx).trans (mul_le_mul_of_nonneg_right h' (Real.rpow_nonneg hS.le _))
  have hg : Measurable g := (rough_cutoff_data hJ hM₀ hM hy hS hlχ.continuous.measurable
    hlη.continuous.measurable hχ hη hχ₀).1
  have hgb (x) (hx : x ∈ I) : |reflectedSmooth δ g x-g x| ≤ G₀*(δ^γ/S^2) := by
    refine (roughForcing_reflected_uniform hJ hM₀ hM hC hγ.le hγ₁ hy hx hS hS₁ hδ hδ₁
      hχ hη hχ₀ hη₀ hlχ hlη ?_).trans ?_
    · intro v hv z hz hvy hzy
      rw [hsym y v, hsym y z]
      exact hreg v hv z hz y hy (hvy.trans (by linarith)) (hzy.trans (by linarith))
    · have hscale : C/S ≤ C/S^2 := div_le_div_of_nonneg_left hC (sq_pos_of_pos hS)
        (by simpa [pow_two] using mul_le_of_le_one_right hS.le hS₁)
      calc
        _ ≤ (M*((1+(Lχ : ℝ)+(Lη : ℝ))/S^2)+C/S^2)*δ^γ :=
          mul_le_mul_of_nonneg_right (add_le_add_left hscale _) (Real.rpow_nonneg hδ.le _)
        _ = _ := by dsimp [G₀]; ring
  have hfb (x) (hx : x ∈ I) : |LEANANC.extend f x| ≤ F₀/S := by
    have h := hf ⟨x,hx⟩
    have hp : LEANANC.extend f x = f ⟨x,hx⟩ := by
      unfold LEANANC.extend
      rw [projIcc_of_mem zero_le_one hx]
    rw [hp, abs_of_nonneg h.1]
    exact h.2
  have heq' (x) (hx : x ∈ I) : reflectedSmooth δ g x =
      (τ+reflectedSmooth δ (roughBeta J) x)*LEANANC.extend f x +
      roughJump (smoothedVisits δ (trimmedVisits J τ)) (LEANANC.extend f) ε x := heq x hx
  obtain ⟨hLp,hnorm⟩ := hr hS hS₁ hSd hfLip huLip hg hfb (fun x _ => hclose x) hLb hgb heq'
  intro e E hem he hE
  have hEn : 0 ≤ E := (Real.sqrt_nonneg _).trans hE
  obtain ⟨hi,hp⟩ := roughResidual_fitting_pairing hJ hsym hM₀ hM hD hc hlo hhi hfloor
    hy hyt hS hτ (hτS.trans_lt hsmall) (div_nonneg hF₀ hS.le) huLip.continuous.measurable
    (fun x _ => (abs_of_nonneg (huf x).1).trans_le (huf x).2) hem
    hlχ.continuous.measurable hlη.continuous.measurable hχ hη hχ₀ hη₀ he hLp hE
  refine ⟨hi,hp.trans ?_⟩
  have hroot : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have heqτ : τ / Real.sqrt τ = Real.sqrt τ :=
    (div_eq_iff hroot.ne').mpr (Real.mul_self_sqrt hτ.le).symm
  have hsqrt := (rough_cutoff_scale_inequalities hS hS₁ hγ hγ₁).2.2.2.2
  calc
    _ ≤ F₀/S*E*Real.sqrt τ + E*(K*((1+H)^2*(τ/S)))/Real.sqrt τ :=
      add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hEn) hroot.le) _
    _ = F₀*E*(Real.sqrt τ/S) + K*E*((1+H)^2*(Real.sqrt τ/S)) := by
      calc
        _ = F₀*E*(Real.sqrt τ/S) + K*E*((1+H)^2*((τ/Real.sqrt τ)/S)) := by ring
        _ = _ := by rw [heqτ]
    _ ≤ F₀*E*((1+H)^2*(Real.sqrt τ/S)) + K*E*((1+H)^2*(Real.sqrt τ/S)) := by
      apply add_le_add_right (mul_le_mul_of_nonneg_left _ (by positivity))
      exact le_mul_of_one_le_left (by positivity) (by nlinarith only [hH,sq_nonneg H])
    _ = (F₀+K)*E*((1+H)^2*(Real.sqrt τ/S)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (sq_nonneg _)) (by positivity)

/-- The deterministic, uniform rate after division by the paper's `h = n⁻¹/³`. -/
theorem rough_residual_normalized_majorant {ξ γ : ℝ} (hξ : 0 < ξ) (K B : ℝ) :
    Tendsto (fun n : ℝ =>
      let α := γ/(1+γ)
      let S := n^(-ξ)
      let τ := S^(8/α)
      let δ := τ^(8/γ)
      let ε := δ^(4 : ℕ)
      let H := Real.log (2/ε)
      K * (B*(Real.log n)^(1/6 : ℝ)) * ((1+H)^2*S^3)) atTop (𝓝 0) := by
  have h := (rough_residual_log_decay hξ (1+Real.log 2) (256*ξ/((γ/(1+γ))*γ))).const_mul (K*B)
  rw [mul_zero] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun n hn => ?_)
  have hlog := rough_cutoff_log (ξ := ξ) (γ := γ) hn
  dsimp only at hlog ⊢
  rw [hlog]
  ring

#print axioms rough_ridge_residual_pairing
#print axioms rough_residual_normalized_majorant

end GW.LEANFULLC
