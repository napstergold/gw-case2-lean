import GW.LEANFULLA.AnnularBump
import GW.LEANFULLC.AnnularScale
import GW.LEANFULLC.AnnularScore

/-! Equation (S.10) on the common rectangle event with one bump and a
single bound for all centres and admissible scales. -/

open Filter MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

open LEANANN2 LEANFBALL LEANG1 LEANINT9 LEANJ4A LEANMIX LEANTILT LEANUNIF

set_option maxHeartbeats 600000 in
theorem holder_score_uniform_on_rough_event
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hJ₀ : ∀ p, 0 ≤ J p) (hsym : ∀ x u, J (x,u) = J (u,x))
    {y₀ D c b₀ C H ξ : ℝ} {A γ : ℝ≥0}
    (hD : 0 < D) (hc : 0 < c) (hb₀ : 0 < b₀)
    (hlo : 0 < y₀-2*D) (hhi : y₀+2*D < 1) (hC : 0 ≤ C)
    (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, J p ≤ C)
    (hreg : ∀ y ∈ Icc (y₀-D) (y₀+D),
      HolderOnWith A γ J (Icc (y-D) (y+D) ×ˢ Icc (y-D) (y+D)))
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hξ : 0 < ξ) (hξmax : ξ < 1/5)
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
      x ∈ Icc (y₀-2*D) (y₀+2*D) → RowIntegralBound J x H)
    (hfloor : ∀ x ∈ Icc (y₀-2*D) (y₀+2*D), c ≤ visitWeight J x) :
    ∃ φ, LEANANN.RadialBump φ ∧ ∃ Q ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ y ∈ Icc (y₀-D) (y₀+D), ∀ row : Sample n, RectangleCounts μ row →
      ∀ F ∈ fits row, ∀ E ≥ (0 : ℝ), weightedError (twoVisitDesign μ) F ≤ E →
      LeanHalv.fitsOn F y₀ (2*D) (coarseRadius n) →
      ∀ Δ ∈ Icc (LEANANCH.fitScale n) (2*coarseRadius n),
        (∀ t, |t-y| ≤ b₀/Real.log n → |F t-t| ≤ Δ) →
        ∀ s ∈ Icc (Δ*(Real.log n)^6) ((n : ℝ)^(-ξ)),
        |2*J (y,y)*Real.log (1/s)*annularAverage φ (foldedError F y) D s -
          radialTilt (foldedRow (fun t u => J (t,u)) F y) D s| ≤ Q*(Δ+E) := by
  obtain ⟨φ,hφ,K,hK,hbump⟩ := LEANFULLA.mixed_scaled_annular_bump
  let U := 8+4/D
  let V := 972*K + 18*(3*K/(D/4)) + (1+U+U+U*U)*(3*K)/(D/4)
  let Bpop := (200*V*(Real.sqrt (4096*C)+1))*(7+6)
  let Bchart := 162*C*K + 24*(3*(A : ℝ))*K/(ξ*(γ : ℝ))
  let B := K/(D/4)
  let W := max 1 (1/Real.sqrt c)
  let Q := Bpop + 512*C*K + 24*B*C + 12*B*Real.sqrt H*Real.sqrt 2 + 2*Bchart +
    (3*(A : ℝ))*(D^(γ : ℝ)/(γ : ℝ)) + 2*C*|Real.log (D/8)| + 2*C*Real.log 8
  have hQ : 0 ≤ Q := by
    dsimp [Q, Bpop, Bchart, B, V, U]
    positivity
  have hW : 1 ≤ W := le_max_left _ _
  refine ⟨φ,hφ,Q*W,mul_nonneg hQ (zero_le_one.trans hW),?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (holder_manuscript_uniform_inputs hb₀ hD hξ hξmax)] with n hinputs
  dsimp only at hinputs
  intro y hy row hcount F hF E hE₀ hE hfits Δ hΔ hlocal s hs
  let L := Real.log n
  let b := b₀/L
  let δ := coarseRadius n
  obtain ⟨hn,hL,hbD,hδ,hδb,_,_,hinv,hscale⟩ := hinputs
  have hδ' : 0 ≤ δ := by simpa only [δ, coarseRadius, neg_div] using hδ
  have hδb' : δ ≤ b/16 := by simpa only [δ, b, coarseRadius, neg_div] using hδb
  obtain ⟨hs₀,hsb,hΔs,hwide,hroot,houter⟩ := hscale Δ s hΔ.1 hs.1 hs.2
  have houter' : 16*δ^2/b ≤ Δ := by simpa only [δ, b, coarseRadius, neg_div] using houter
  have hyy₀ : 0 < y-D := by linarith [hy.1]
  have hyy₁ : y+D < 1 := by linarith [hy.2]
  have hsub : Icc (y-D) (y+D) ⊆ Icc (y₀-2*D) (y₀+2*D) := by
    intro x hx
    exact ⟨by linarith [hy.1,hx.1],by linarith [hy.2,hx.2]⟩
  have hcoarse (x) (hx : |x-y| ∈ Ioc b D) : |F x-x| ≤ δ := by
    have hh := abs_le.mp hx.2
    exact hfits x (hsub ⟨by linarith [hh.1],by linarith [hh.2]⟩)
  have hrow : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
      x ∈ Icc (y-3*s) (y+3*s) → RowIntegralBound J x H := hR2.mono fun x hx hx' =>
    hx (hsub ⟨by linarith [hx'.1,hsb,hbD,hs₀],by linarith [hx'.2,hsb,hbD,hs₀]⟩)
  have hfloor' := (ae_restrict_mem (μ := volume) (s := Icc (y-D) (y+D))
    measurableSet_Icc).mono fun x hx => hfloor x (hsub hx)
  obtain ⟨ψ,ψ₁,ψ₂,_,hψz,hder,hψ,hψ₁,hc₂,h₀,h₁,h₂,h₃,_,hφnorm⟩ := hbump y hs₀
  have heq := holder_score_box_on_common_event row μ hJ hμ hJ₀ hsym hyy₀ hyy₁
    hs₀ hsb hbD (Nat.cast_pos.mp hn) hL hΔ.1 hs.1 hΔs hδ' hδb' hΔ.2 hroot
    houter' hwide hC hK hcap (hreg y hy) hγ₀ hγ₁ hξ
    (by rw [neg_mul, ← power_cutoff_eq_log_radius (θ := ξ) hn]; exact hs.2) hinv hrow hc hfloor' hcount hF hE
    hlocal hcoarse hφ hψz hder hψ hψ₁ hc₂ h₀ h₁ h₂ h₃ hφnorm
  dsimp only at heq
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  have hlog : |2*J (y,y)*Real.log (D/8)| ≤ 2*C*|Real.log (D/8)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (hJ₀ _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcap _ ⟨hyI,hyI⟩)
      (by norm_num)) (abs_nonneg _)
  have hΔ₀ : 0 ≤ Δ := (Real.rpow_nonneg hn.le _).trans hΔ.1
  have hsum : Δ+max E (E/Real.sqrt c) ≤ W*(Δ+E) := by
    rw [mul_add]
    refine add_le_add (le_mul_of_one_le_left hΔ₀ hW) (max_le ?_ ?_)
    · exact le_mul_of_one_le_left hE₀ hW
    · rw [div_eq_mul_one_div, mul_comm E]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 _) hE₀
  calc
    _ ≤ Q*(Δ+max E (E/Real.sqrt c)) := heq.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [Q, Bpop, Bchart, B, U, V]; linarith only [hlog])
      (add_nonneg hΔ₀ (hE₀.trans (le_max_left _ _))))
    _ ≤ Q*(W*(Δ+E)) := mul_le_mul_of_nonneg_left hsum hQ
    _ = _ := by rw [mul_assoc]

#print axioms holder_score_uniform_on_rough_event

end GW.LEANFULLC
