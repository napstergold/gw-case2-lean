import GW.LEANFULLC.AnnularStrip
import GW.LEANFULLC.DirectionalEnergy
import GW.LEANFULLC.HolderFromBalls
import GW.LEANINT9.Sampling

/-! The annular score in radial coordinates for every maximizing
interpolation on the rectangle event. -/

open MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

open LEANANN2 LEANANN3 LEANFBALL LEANG1 LEANINT9 LEANJ4A LEANMIX LEANTILT LEANUNIF
open private measurable_sqError from GW.LEANMIX.Hellinger

private theorem weightedError_congr_interior (μ : Measure (Schedule 1))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {C : ℝ} (hC : 0 ≤ C) (hcap : ∀ p ∈ closedTriangle, J p ≤ C)
    {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G) (hFG : EqOn F G (Ioo 0 1)) :
    weightedError (twoVisitDesign μ) F = weightedError (twoVisitDesign μ) G := by
  unfold weightedError weightedErrorSq
  rw [weighted_error_lintegral μ hJ hμ hC hcap (measurable_sqError hF measurable_id),
    weighted_error_lintegral μ hJ hμ hC hcap (measurable_sqError hG measurable_id)]
  congr 3
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
    with x hx
  simp only [sqError, hFG hx]

set_option maxHeartbeats 500000 in
/-- Use the local strip and the marginal floor to provide the two chart
inputs. Clipping the fit outside the inspection interval preserves its
weighted error, its score and the two radial quantities. -/
theorem holder_score_box_on_common_event
    {n : ℕ} (row : Sample n) (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hJ₀ : ∀ p, 0 ≤ J p) (hsym : ∀ x u, J (x,u) = J (u,x))
    {y s b D Δ δ E₀ c C K H ξ : ℝ} {A γ : ℝ≥0} {F φ ψ ψ₁ ψ₂ : ℝ → ℝ}
    (hy₀ : 0 < y-D) (hy₁ : y+D < 1)
    (hs : 0 < s) (hsb : 8*s ≤ b) (hbD : b ≤ D) (hn : 0 < n) (hL : 1 ≤ Real.log n)
    (hΔfit : LEANANCH.fitScale n ≤ Δ) (hscale : Δ*(Real.log n)^6 ≤ s)
    (hΔs : Δ ≤ s/2) (hδ : 0 ≤ δ) (hδb : δ ≤ b/16) (hΔδ : Δ ≤ 2*δ)
    (hroot : 1 ≤ (Real.log n)^6*Real.sqrt b) (houter : 16*δ^2/b ≤ Δ)
    (hwide : s ≤ b*Real.sqrt b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, J p ≤ C)
    (hreg : HolderOnWith A γ J (Icc (y-D) (y+D) ×ˢ Icc (y-D) (y+D)))
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hξ : 0 < ξ) (hupper : s ≤ Real.exp (-ξ * Real.log n))
    (hinv : 1/Real.sqrt b ≤ Real.log n)
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
      x ∈ Icc (y-3*s) (y+3*s) → RowIntegralBound J x H)
    (hc : 0 < c)
    (hfloor : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc (y-D) (y+D)), c ≤ visitWeight J x)
    (hcount : RectangleCounts μ row) (hF : F ∈ fits row)
    (hE : weightedError (twoVisitDesign μ) F ≤ E₀)
    (hlocal : ∀ t, |t-y| ≤ b → |F t-t| ≤ Δ)
    (hcoarse : ∀ t, |t-y| ∈ Ioc b D → |F t-t| ≤ δ)
    (hφ : LEANANN.RadialBump φ)
    (hψ₀ : ∀ u, 2*s < |u-y| → ψ u = 0)
    (hder : ∀ u, HasDerivAt (fun t => φ (|t-y|/s)) (ψ u) u)
    (hψ : ∀ u, HasDerivAt ψ (ψ₁ u) u) (hψ₁ : ∀ u, HasDerivAt ψ₁ (ψ₂ u) u)
    (hc₂ : Continuous ψ₂)
    (h₀ : ∀ u, |φ (|u-y|/s)| ≤ K) (h₁ : ∀ u, |ψ u| ≤ K/s)
    (h₂ : ∀ u, |ψ₁ u| ≤ K/(s*s)) (h₃ : ∀ u, |ψ₂ u| ≤ K/(s*s^2))
    (hφnorm : ∫ t in Icc (y-3*s) (y+3*s), φ (|t-y|/s) = s) :
    let U := 8+4/D
    let V := 972*K + 18*(3*K/(D/4)) + (1+U+U+U*U)*(3*K)/(D/4)
    let Bpop := (200*V*(Real.sqrt (4096*C)+1))*(7+6)
    let Bchart := 162*C*K + 24*(3*(A : ℝ))*K/(ξ*(γ : ℝ))
    let B := K/(D/4)
    let E := max E₀ (E₀/Real.sqrt c)
    |2*J (y,y)*Real.log (1/s)*annularAverage φ (foldedError F y) D s -
      radialTilt (foldedRow (fun t u => J (t,u)) F y) D s| ≤
      (Bpop + 512*C*K + 24*B*C + 12*B*Real.sqrt H*Real.sqrt 2 + 2*Bchart +
        (3*(A : ℝ))*(D^(γ : ℝ)/(γ : ℝ)) + |2*J (y,y)*Real.log (D/8)| +
        2*C*Real.log 8)*(Δ+E) := by
  let G (t : ℝ) := max 0 (min 1 (F t))
  obtain ⟨hG,hunit,hGF,_⟩ := clip_maximizer hF
  change G ∈ fits row at hG
  change EqOn G F (Ioo 0 1) at hGF
  have hcapT (p) (hp : p ∈ closedTriangle) : J p ≤ C := hcap p ⟨hp.1,hp.2.1⟩
  have hE' : weightedError (twoVisitDesign μ) G ≤ E₀ := by
    rw [weightedError_congr_interior μ hJ hμ hC hcapT hG.1.1.measurable hF.1.1.measurable hGF]
    exact hE
  have hinside (t) (ht : |t-y| ≤ D) : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
  have hlocalG (t) (ht : |t-y| ≤ b) : |G t-t| ≤ Δ := by
    rw [hGF (hinside t (ht.trans hbD))]
    exact hlocal t ht
  have hcoarseG (t) (ht : |t-y| ∈ Ioc b D) : |G t-t| ≤ δ := by
    rw [hGF (hinside t ht.2)]
    exact hcoarse t ht
  obtain ⟨hEp,hEm⟩ := directional_energy_of_local_floor μ hJ hμ hC hcapT hG.1 hE' hc
    (by linarith) hbD hy₀ hy₁ hfloor
  obtain ⟨hP,hM,hrow⟩ := holder_annular_rows_of_square hs (hsb.trans hbD) hγ₁ hreg
  have hφ₀ (t : ℝ) (ht : 2*s < |t-y|) : φ (|t-y|/s) = 0 :=
    hφ.zero_off_band _ (Or.inr ((le_div_iff₀ hs).2 ht.le))
  let w : AnnularWindow y s D := ⟨hs,hsb.trans hbD,hy₀.le,hy₁.le⟩
  have h := holder_equation10_from_fitting_balls row μ hJ hμ hJ₀ hsym w hy₀ hy₁ hsb hbD hn hL
    hΔfit hscale hΔs hδ hδb hΔδ hroot houter hwide hC hK (by positivity)
    hG hunit hlocalG hcoarseG hφ₀ hψ₀ hder hψ hψ₁ hc₂ h₀ h₁ h₂ h₃
    (fun _ => hφ.nonneg _) hφnorm hcap hR2 (hE'.trans (le_max_left _ _))
    (hEp.trans (le_max_right _ _)) (hEm.trans (le_max_right _ _)) (NNReal.coe_pos.mpr hγ₀)
    hξ hupper hinv hP hM hrow hcount
  dsimp only at h
  have hunitF (t) (ht : |t-y| ≤ D) : |F t-t| ≤ 1 := by
    obtain ⟨ht₀,ht₁⟩ := hinside t ht
    obtain ⟨hf₀,hf₁⟩ := hF.1.2 t ⟨ht₀,ht₁⟩
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hbox :
      (∫ t in Icc (y-3*s) (y+3*s), (G t-t)*φ (|t-y|/s)) =
      ∫ t in Icc (y-3*s) (y+3*s), (F t-t)*φ (|t-y|/s) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [hGF (hinside t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))]
  have htilt :
      radialTilt (fun d => J (y,y+d)*(G (y+d)-(y+d)) + J (y-d,y)*(G (y-d)-(y-d))) D s =
      radialTilt (foldedRow (fun t u => J (t,u)) F y) D s := by
    unfold radialTilt foldedRow
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show s ≤ D by linarith)]
    intro d hd
    have hd₀ : 0 ≤ d := hs.le.trans hd.1
    dsimp only
    rw [hGF (hinside _ (by rw [add_sub_cancel_left,abs_of_nonneg hd₀]; exact hd.2)),
      hGF (hinside _ (by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg hd₀]; exact hd.2)), hsym (y-d) y]
  rw [hbox, htilt, ← annularAverage_eq_score_box hφ hF.1.1.measurable hs
    (show 3*s ≤ D by linarith) hunitF] at h
  exact h

#print axioms holder_score_box_on_common_event

end GW.LEANFULLC
