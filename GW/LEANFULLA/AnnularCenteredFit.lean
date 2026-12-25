import GW.LEANFULLA.AnnularCentered
import GW.LEANFULLA.AnnularScore
import GW.LEANANN3.Centered

/-! Specialize the mixed centered-score bound to a fitted annular bump. -/

open Filter MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANK1B LEANANN2
open LEANG1 (orderedTriangle originalDesign)
open private annularScore_measurable annularScore_bound from GW.LEANFULLA.AnnularScore

/-- The free likelihood is stationary along the smooth annular test. -/
theorem mixed_sample_annular_score_zero {n : ℕ} {row : CellSample n}
    {F φ ψ : ℝ → ℝ} {y s D U : ℝ} (w : AnnularWindow y s D)
    (hF : F ∈ maximizingFits reducedLikelihood row) (hlegal : ∀ j, row j ∈ legalCells)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hψc : Continuous ψ) (hψcap : ∀ u, |ψ u| ≤ U) :
    ∑ i, weakScore (LEANTILT2.score ψ) F (row i) = 0 := by
  have hφc := continuous_iff_continuousAt.mpr fun u => (hder u).continuousAt
  have hφ₀ := hφ 0 ((show 2*s < -(0-y) by linarith [w.scale_pos,w.left_nonneg,w.near_le_outer]).trans_le (neg_le_abs _))
  have hφ₁ := hφ 1 ((show 2*s < 1-y by linarith [w.scale_pos,w.right_le_one,w.near_le_outer]).trans_le (le_abs_self _))
  exact mixed_sample_weak_score_zero hF hlegal hφc hφ₀ hφ₁
    (fun u _ v _ => (LEANTILT2.gap_mul_score hder hψc u v).symm)
    (fun u _ v _ => annularScore_bound hψcap u v)

/-- Appendix A.4, Step 1 for the actual mixed likelihood. The only sample
inputs are legality of the cells and the simultaneous rectangle event. -/
theorem mixed_centered_annular_fit_of_stationary {n : ℕ} (row : CellSample n)
    (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {C : ℝ} (hC : 0 ≤ C) (h₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ C) (h₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ C)
    (hJ : Measurable J) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C)
    {y s b D L Δ δ K : ℝ} {k m : ℕ} {F φ ψ ψ₁ ψ₂ : ℝ → ℝ}
    (w : AnnularWindow y s D) (hsb : 8*s ≤ b) (hbD : b ≤ D)
    (hk : b ≤ (8*s)*2^k) (hm : D ≤ b*2^m) (hk' : (8*s)*2^k < 2*b) (hm' : b*2^m < 2*D)
    (hdepth : (k : ℝ)+m ≤ L) (hn : 0 < n) (hΔ : 0 < Δ) (hL : 1 ≤ L)
    (hscale : Δ*L^6 ≤ s) (heff : 1 ≤ (n : ℝ)*Δ^3) (hlog : 20*Real.log ((n : ℝ)+1) ≤ 40*L)
    (hF : IsCDF F) (hlegal : ∀ j, row j ∈ legalCells)
    (hΔs : Δ ≤ s/2) (hδ : δ ≤ b/8)
    (hlocal : ∀ t, |t-y| ≤ b → |F t-t| ≤ Δ)
    (hcoarse : ∀ t, |t-y| ∈ Icc b D → |F t-t| ≤ δ)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0) (hψ₀ : ∀ u, 2*s < |u-y| → ψ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hψ : ∀ u, HasDerivAt ψ (ψ₁ u) u)
    (hψ₁ : ∀ u, HasDerivAt ψ₁ (ψ₂ u) u) (hc₂ : Continuous ψ₂)
    (hK : 0 ≤ K) (hφcap : ∀ u, |φ u| ≤ K) (hψcap : ∀ u, |ψ u| ≤ K/s)
    (hψ₁cap : ∀ u, |ψ₁ u| ≤ K/(s*s)) (hψ₂cap : ∀ u, |ψ₂ u| ≤ K/(s*s^2))
    (hcount : RectangleCounts μ row)
    (hstationary : ∑ i, weakScore (LEANTILT2.score ψ) F (row i) = 0) :
    let A := 8+4/D
    let V := 972*K + 18*(3*K/(D/4)) + (1+A+A+A*A)*(3*K)/(D/4)
    |(∫ c, weakScore (LEANTILT2.score ψ) F c ∂cellLaw μ) / s| ≤
      (200*V*(Real.sqrt (4096*C)+1))*(7*(Δ/(L*Real.sqrt L))+6*(Δ/L^11)) := by
  dsimp only
  have hs := w.scale_pos
  have hD : 0 < D := (show 0 < 8*s by positivity).trans_le w.near_le_outer
  have hFunit (x : ℝ) : F x ∈ Icc 0 1 :=
    ⟨le_of_tendsto hF.2.2.1 ((eventually_le_atBot x).mono fun _ hz => hF.1 hz),
      ge_of_tendsto hF.2.2.2 ((eventually_ge_atTop x).mono fun _ hz => hF.1 hz)⟩
  have hLl : |F (y-3*s)-(y-3*s)| ≤ Δ := hlocal _ (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
    linarith)
  have hLu : |F (y+3*s)-(y+3*s)| ≤ Δ := hlocal _ (by
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    linarith)
  have hψc := continuous_iff_continuousAt.mpr fun u => (hψ u).continuousAt
  obtain ⟨hl, hr, hmid⟩ := annular_bump_support w hF.1 (by linarith) hLl hLu hder hψc hφ hψ₀
  let T := LEANANN3.concrete_fitted_parents w hsb hbD hk' hm' hF.1 hFunit hΔs hδ
    hlocal hcoarse hφ hder hψ hψ₁ hc₂ hK hφcap hψcap hψ₁cap hψ₂cap
  exact mixed_centered_score_of_stationary_parents row μ hbase hC h₀ h₁ hJ hcap w hsb hbD hk hm
    hdepth hn hΔ hL hscale heff (by positivity) hlog hF hlegal hstationary
    (annularScore_measurable hψc) (annularScore_bound hψcap) hl hr hmid
    (fun i => (T i).1) (fun i => (T i).2) hcount

theorem mixed_centered_annular_fit {n : ℕ} (row : CellSample n)
    (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {C : ℝ} (hC : 0 ≤ C) (h₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ C) (h₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ C)
    (hJ : Measurable J) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C)
    {y s b D L Δ δ K : ℝ} {k m : ℕ} {F φ ψ ψ₁ ψ₂ : ℝ → ℝ}
    (w : AnnularWindow y s D) (hsb : 8*s ≤ b) (hbD : b ≤ D)
    (hk : b ≤ (8*s)*2^k) (hm : D ≤ b*2^m) (hk' : (8*s)*2^k < 2*b) (hm' : b*2^m < 2*D)
    (hdepth : (k : ℝ)+m ≤ L) (hn : 0 < n) (hΔ : 0 < Δ) (hL : 1 ≤ L)
    (hscale : Δ*L^6 ≤ s) (heff : 1 ≤ (n : ℝ)*Δ^3) (hlog : 20*Real.log ((n : ℝ)+1) ≤ 40*L)
    (hF : F ∈ maximizingFits reducedLikelihood row) (hlegal : ∀ j, row j ∈ legalCells)
    (hΔs : Δ ≤ s/2) (hδ : δ ≤ b/8)
    (hlocal : ∀ t, |t-y| ≤ b → |F t-t| ≤ Δ)
    (hcoarse : ∀ t, |t-y| ∈ Icc b D → |F t-t| ≤ δ)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0) (hψ₀ : ∀ u, 2*s < |u-y| → ψ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hψ : ∀ u, HasDerivAt ψ (ψ₁ u) u)
    (hψ₁ : ∀ u, HasDerivAt ψ₁ (ψ₂ u) u) (hc₂ : Continuous ψ₂)
    (hK : 0 ≤ K) (hφcap : ∀ u, |φ u| ≤ K) (hψcap : ∀ u, |ψ u| ≤ K/s)
    (hψ₁cap : ∀ u, |ψ₁ u| ≤ K/(s*s)) (hψ₂cap : ∀ u, |ψ₂ u| ≤ K/(s*s^2))
    (hcount : RectangleCounts μ row) :
    let A := 8+4/D
    let V := 972*K + 18*(3*K/(D/4)) + (1+A+A+A*A)*(3*K)/(D/4)
    |(∫ c, weakScore (LEANTILT2.score ψ) F c ∂cellLaw μ) / s| ≤
      (200*V*(Real.sqrt (4096*C)+1))*(7*(Δ/(L*Real.sqrt L))+6*(Δ/L^11)) := by
  exact mixed_centered_annular_fit_of_stationary row μ hbase hC h₀ h₁ hJ hcap
    w hsb hbD hk hm hk' hm' hdepth hn hΔ hL hscale heff hlog hF.1 hlegal hΔs hδ hlocal hcoarse
    hφ hψ₀ hder hψ hψ₁ hc₂ hK hφcap hψcap hψ₁cap hψ₂cap hcount
    (mixed_sample_annular_score_zero w hF hlegal hφ hder
      (continuous_iff_continuousAt.mpr fun u => (hψ u).continuousAt) hψcap)

#print axioms mixed_centered_annular_fit_of_stationary
#print axioms mixed_centered_annular_fit
#print axioms mixed_sample_annular_score_zero

end GW.LEANFULLA
