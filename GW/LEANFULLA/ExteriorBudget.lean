import GW.LEANFULLA.ExteriorTilt
import GW.LEANFULLA.ExteriorFar

/-! The full fitted-exterior cost at the preliminary halving scales. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANFBALL LEANFBALL2 LEANQR LEANTILT
open private validCDF_of_isCDF from GW.LEANFULLB.ScoreCentering

/-- The fitted correction is bounded from below by the signed radial
term and the explicit population and rectangle costs for all three zones. -/
theorem mixed_fittedExterior_of_sharp_tilt {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) [IsProbabilityMeasure (cellLaw μ)]
    (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo 0 1) (hpos : 0 < J (y₀,y₀))
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hs₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ M) (hs₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ M)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1, |J p-J q| ≤ L*dist p q) :
    ∃ C > 0, ∀ {n : ℕ} {cells : CellSample n}, RectangleCounts μ cells →
      ∀ {row : LEANG1.Sample n}, reduce ∘ row = cells →
      ∀ {F : ℝ → ℝ}, LEANFULLB.IsCDF F →
      ∀ {y Δ c b d D m τ budget : ℝ}, 0 < Δ → c ∈ Icc y (y+3*Δ) →
        32*Δ ≤ b → b ≤ d → d ≤ D → 0 ≤ m → 8*(3*Δ+m) ≤ d → 0 < y-D → y+D < 1 →
      ∀ K H : ℕ, d ≤ FG_GWC2.dyad b K → D ≤ FG_GWC2.dyad d H →
        (∀ v, |v-y| ≤ d → |F v-v| ≤ Δ) → (∀ v, |v-y| ≤ D → |F v-v| ≤ m) →
        |radialTilt (foldedRow (symmetricRow J) F y) D b| ≤ τ →
        let U := 20 * Real.log ((n:ℝ)+1)
        let len := c-(y-Δ/8)
        let pop a e := 2*(12*e*(3*Δ+e)*(3*M*len)/a)+2*len*((L+M)*(3*Δ)*e/a)
        let far := ((7*D/8)^2)⁻¹ * (n*(C*(2*Δ)*weightedError μ F) +
          8*(2*Real.sqrt (n*((3*M)*((y+2*(2*Δ))-(y-2*(2*Δ))))*U) + 5*U))
        let centered a e := 11*Real.sqrt (U*e*n*(10*M*Δ)/a)+18*U/a
        n*(len*τ+pop b Δ+pop d m)+2*far+2*centered b Δ+2*centered d m ≤ budget →
        -budget ≤ fittedExterior row F y Δ b c := by
  have hcap p hp := (le_abs_self (J p)).trans (hJM p hp)
  obtain ⟨C,hC,hfar⟩ := mixed_far_exterior_bound hμ hbase hM hs₀ hs₁ hcap
  refine ⟨C,hC,?_⟩
  intro n cells hrect row hrow F hF y Δ c b d D m τ budget hΔ hc hb hbd hdD hm hbuf hyl hyu
    K H hK hH hlocal hcoarse hTilt U len pop far centered hbudget
  have hv := validCDF_of_isCDF hF
  have hcut : 0 < b := by linarith
  have hD := (hcut.trans_le hbd).trans_le hdD
  have hfit := mixed_fittedExterior_lower_of_dyadic_budgets hJ hbase hM hcap hrow hv.1
    (c := c) hrect hΔ hm (show 24*Δ ≤ b by linarith) hbd hdD
    (show 8*(2*Δ+m) ≤ d by linarith) hlocal hcoarse K H hK hH
    (Pop := n*(len*τ+pop b Δ+pop d m)) (Far := 2*far)
  refine (neg_le_neg hbudget).trans (hfit ?_ ?_)
  · have h := mixed_preliminary_two_annuli_tilt hμ hJ hy₀ hpos hM hL hJ₀ hJM hreg hΔ hc
      hcut hbd hdD hm hb hbuf hyl hyu K H hK hH hv hlocal hcoarse
    dsimp only at h ⊢
    have hlen : 0 ≤ len := by dsimp [len]; linarith [hc.1]
    have hτ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hTilt) hlen
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp h).1 (Nat.cast_nonneg (α := ℝ) n)
    have h₂ := mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg (α := ℝ) n)
    dsimp only [len,pop] at h₂ ⊢
    nlinarith only [h₁,h₂]
  · have h (upper : Bool) := hfar hrect hrow hF (c := c) hΔ hD hyl hyu
      (show 8*(2*Δ+m) ≤ D by linarith) hcoarse upper
    have h₀ := neg_le_of_abs_le (h false)
    have h₁ := neg_le_of_abs_le (h true)
    change -far ≤ _ at h₀ h₁
    dsimp only
    linarith only [h₀,h₁]

#print axioms mixed_fittedExterior_of_sharp_tilt

end GW.LEANFULLA
