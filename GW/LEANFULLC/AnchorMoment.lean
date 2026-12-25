import GW.LEANANCH2.Cutoffs
import GW.LEANFULLC.HolderAnchor

/-! The smooth starting moment and its comparison with the sharp radial
moment use only the local energy and the bounded density on the square. -/

open MeasureTheory Set

namespace GW.LEANFULLC

open LEANANC LEANANCH LEANFBALL LEANG1 LEANJ4A LEANMIX LEANTILT LEANUNIF
open private cutoff_integrable from GW.LEANANCH2.Event

/-- The signed starting value in (R4), on the original visit coordinate. -/
noncomputable def cutoffMoment (J : ℝ × ℝ → ℝ) (χ ω F : ℝ → ℝ)
    (y s : ℝ) : ℝ :=
  ∫ x, (F x-x) * cutoffForcing (fun t u => J (t,u)) χ ω y s x ∂rowMeasure

set_option maxHeartbeats 400000 in
theorem cutoff_moment_error_on_fitting_ball
    (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y D s K c Δ E : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ p ∈ LEANANC.unitInterval ×ˢ LEANANC.unitInterval, |J p| ≤ K)
    (hs : 0 < s) (hsD : 2*s ≤ D) (hlo : 0 < y-2*D) (hhi : y+2*D < 1)
    (hc : 0 < c)
    (hfloor : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc (y-2*D) (y+2*D)),
      c ≤ visitWeight J x)
    {F χ ω : ℝ → ℝ} (hF : ValidCDF F) (hE : weightedError (twoVisitDesign μ) F ≤ E)
    (hΔ : 0 ≤ Δ) (hlocal : ∀ t, |t-y| ≤ 2*s → |F t-t| ≤ Δ)
    (hmχ : Measurable χ) (hmω : Measurable ω)
    (hχ : ∀ d, χ d ∈ LEANANC.unitInterval) (hω : ∀ d, ω d ∈ LEANANC.unitInterval)
    (hχ₀ : ∀ d ∈ LEANANC.unitInterval, χ d = 0) (hχ₁ : ∀ d, 2 ≤ d → χ d = 1)
    (hω₁ : ∀ d, d ≤ D → ω d = 1) (hω₀ : ∀ d, 2*D < d → ω d = 0) :
    |radialTilt (foldedRow (fun t u => J (t,u)) F y) D s - cutoffMoment J χ ω F y s| ≤
      4*K*Δ + (K/D)*(E/Real.sqrt c) := by
  let P := (LEANANC.unitInterval ×ˢ LEANANC.unitInterval).indicator J
  have hmP : Measurable P := hJ.indicator (measurableSet_Icc.prod measurableSet_Icc)
  have hD : 0 ≤ D := by linarith
  have hy : y ∈ LEANANC.unitInterval := ⟨by linarith,by linarith⟩
  have hPcap (x) : |P (y,x)| ≤ K := by
    by_cases hx : x ∈ LEANANC.unitInterval
    · simpa only [P, indicator_of_mem (show (y,x) ∈ LEANANC.unitInterval ×ˢ LEANANC.unitInterval from ⟨hy,hx⟩)]
        using hcap (y,x) ⟨hy,hx⟩
    · have h : (y,x) ∉ LEANANC.unitInterval ×ˢ LEANANC.unitInterval := fun hp => hx hp.2
      simpa only [P, indicator_of_not_mem h, abs_zero] using hK
  have hPc (x) (hx : x ∈ LEANANC.unitInterval) : P (y,x) = J (y,x) :=
    indicator_of_mem (show (y,x) ∈ LEANANC.unitInterval ×ˢ LEANANC.unitInterval from ⟨hy,hx⟩) _
  obtain ⟨ha,hb⟩ := cutoff_integrable (S := fun t u => P (t,u)) (D := D) hmP hF hs hK hPcap hmχ hmω hχ hω hχ₀
  have hcapT (p) (hp : p ∈ closedTriangle) : J p ≤ K :=
    (le_abs_self _).trans (hcap p ⟨hp.1,hp.2.1⟩)
  obtain ⟨hW,henergy⟩ := cutoff_supported_energy_of_weighted_ball μ hJ hμ hK hcapT hF hE
    hc hD hlo hhi hfloor
  have h := cutoff_anchor_from_local_energy (J := fun t u => P (t,u))
    hs hsD hK hΔ hχ hω hχ₀ hχ₁ hω₁ hω₀ (fun x _ => hPcap x) (fun x _ => hlocal x)
    hW henergy ha hb
  rw [← LEANANCH2.radial_eq_sharp (S := fun t u => P (t,u)) hmP hF hs (by linarith) (by linarith) (by linarith) hK hPcap] at h
  have hrad : radialTilt (foldedRow (fun t u => P (t,u)) F y) D s =
      radialTilt (foldedRow (fun t u => J (t,u)) F y) D s := by
    unfold radialTilt
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : s ≤ D)]
    intro d hd
    have hp : y+d ∈ LEANANC.unitInterval := ⟨by linarith [hd.1],by linarith [hd.2]⟩
    have hm : y-d ∈ LEANANC.unitInterval := ⟨by linarith [hd.2],by linarith [hd.1]⟩
    simp only [foldedRow, hPc _ hp, hPc _ hm]
  have hcut : (∫ x, (F x-x) * cutoffForcing (fun t u => P (t,u)) χ ω y s x ∂rowMeasure) =
      cutoffMoment J χ ω F y s := by
    unfold cutoffMoment
    apply integral_congr_ae
    filter_upwards [ae_mem_interval] with x hx
    simp only [cutoffForcing, hPc x hx]
  rw [hrad, hcut] at h
  exact h

#print axioms cutoff_moment_error_on_fitting_ball

end GW.LEANFULLC
