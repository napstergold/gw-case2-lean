import GW.LEANFULLC.PrefixExterior
import GW.LEANFULLC.PrefixExteriorRate

/-! The rough exterior estimate at the cutoffs of the ordinary halving grid. -/

open Filter MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

open LEANANCH LEANFBALL LEANFBALL2 LEANG1 LEANHALV2 LEANJ4A LEANMIX LEANTERM
  LEANTILT LEANUNIF

set_option maxHeartbeats 650000 in
/-- Above the cubic floor a small signed tilt gives the needed exterior
margin at every real cut in the preliminary comparison window. -/
theorem eventual_rough_preliminary_exterior
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {M C f w D r B ε : ℝ} {A γ : ℝ≥0}
    (hM : 0 ≤ M) (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, J p ∈ Icc 0 M)
    (hreg : HolderOnWith A γ J (diagonalStrip w)) (hγ : 0 < γ) (hf : 0 < f)
    (hD : 0 < D) (hD₁ : D ≤ 1) (hDw : 2*D ≤ w) (hr : 0 < r) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ row : Sample n,
      RectangleCounts (observationLaw μ id) row (20*Real.log ((n:ℝ)+1)) →
      ∀ (y : ℝ), 0 < y-D → y+D < 1 →
        (∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
          x ∈ Icc (y-D) (y+D) → RowIntegralBound J x C) →
        (∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc (y-D) (y+D)), f ≤ visitWeight J x) →
      ∀ F : ℝ → ℝ, ValidCDF F →
        weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n →
        (∀ v, |v-y| ≤ D → |F v-v| ≤ coarseRadius n) →
      ∀ Δ ∈ Icc (fitScale n) (coarseRadius n),
        (∀ v, |v-y| ≤ halvingBuffer r n → |F v-v| ≤ Δ) →
        let a := Δ*(Real.log n)^(2/5:ℝ)
        |radialTilt (foldedRow (fun x u => J (x,u)) F y) D a| ≤ ε/16*(Δ*Real.log n) →
        ∀ c ∈ Icc y (y+3*Δ),
          -(ε*((n:ℝ)*Δ^2*Real.log ((n:ℝ)+1))) ≤ fittedExterior row F y Δ a c := by
  have hg : 0 < r/32 := by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ), eventual_preliminary_band_geometry hr hD hD₁,
    eventual_rough_exterior_budget (g := r/32) (D := D) (C := C)
      (A := A) hg hB hM hf hε hγ] with n hn hgeom hbudget
  intro row hrect y hy₀ hy₁ hR2 hfloor F hF hFball hcoarse Δ hΔ hlocal a hTilt c hc
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hΔ₀ : 0 < Δ := (Real.rpow_pos_of_pos hn₀ _).trans_le hΔ.1
  let b := halvingBuffer r n
  obtain ⟨ha,hab,hbD,hbuf,hK,hH⟩ := hgeom Δ ⟨hΔ₀,hΔ.2⟩
  have hU : 0 ≤ 20*Real.log ((n:ℝ)+1) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hlen : c-(y-Δ/8) ∈ Icc 0 (4*Δ) := ⟨by linarith [hc.1],by linarith [hc.2]⟩
  have hB' : 0 ≤ preliminaryRadius B n := by unfold preliminaryRadius; positivity
  have hb : b = (r/32)/Real.log n := by rw [div_div]; rfl
  have h := hbudget Δ hΔ (preliminaryRadius B n) ⟨hB',le_rfl⟩ _ hlen _ le_rfl
  change 32*Δ ≤ a at ha
  change a ≤ b at hab
  change b ≤ D at hbD
  have hstrip : D+3*Δ ≤ w := by linarith
  refine rough_fittedExterior_of_sharp_tilt μ hJ hμ hsym hM hcap hreg hf hF hΔ₀ hc
    ha hab hbD (hΔ₀.le.trans hΔ.2) hbuf hy₀ hy₁ hstrip _ _ hK hH hU hrect
    hlocal hcoarse hFball hR2 hfloor hTilt ?_
  simpa only [← hb] using h

#print axioms eventual_rough_preliminary_exterior

end GW.LEANFULLC
