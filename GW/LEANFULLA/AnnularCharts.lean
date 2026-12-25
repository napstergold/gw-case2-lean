import GW.LEANFULLA.AnnularScore
import GW.LEANANN2.Population

/-! Separate the signed annular chart integrals from the two tails and the
remaining middle cells. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANK1B
open LEANG1 (orderedTriangle originalDesign)

/-- The two directional charts apply to middle cells of the mixed law.
The terms outside those charts retain the first and last visit intensities. -/
theorem mixed_annular_partner_decomposition (μ : Design) [IsFiniteMeasure (cellBase μ)]
    [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hs₀ : Measurable s₀) (hs₁ : Measurable s₁) (hJ : Measurable J)
    (hs₀_nonneg : ∀ x ∈ Ioo 0 1, 0 ≤ s₀ x) (hs₁_nonneg : ∀ x ∈ Ioo 0 1, 0 ≤ s₁ x)
    (hJ_nonneg : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    {y s D : ℝ} (hs : 0 < s) (hD : 8*s ≤ D) (hy₀ : 0 < y-D) (hy₁ : y+D < 1)
    {F φ ψ : ℝ → ℝ} (hF : ValidCDF F) (hder : ∀ x, HasDerivAt φ (ψ x) x)
    (hψ : Continuous ψ) (h₀ : φ 0 = 0) (h₁ : φ 1 = 0)
    {C K : ℝ} (hC : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ C) (hK : ∀ x, |ψ x| ≤ K)
    (hremote : ∀ v, 8*s < |v-y| → φ (F v) = 0)
    (hsep : ∀ t ∈ Icc (y-3*s) (y+3*s), ∀ v, |v-y| ∈ Ioc (8*s) D → F t ≠ F v) :
    let T := orderedTriangle 0 1
    let S := LEANTILT2.score ψ
    let e (t : ℝ) := F t - t
    let W := Icc (y-3*s) (y+3*s)
    let R := (W ×ˢ Ioc (y+8*s) (y+D)) ∪ (Ico (y-D) (y-8*s) ×ˢ W)
    let residual := (∫ x in Icc (0 : ℝ) 1, s₀ x * (e x * S 0 (F x))) -
      (∫ x in Icc (0 : ℝ) 1, s₁ x * (e x * S (F x) 1)) +
      (∫ p in T \ R, J p * (e p.2-e p.1) * S (F p.1) (F p.2))
    let right := ∫ t in W, ∫ d in Ioc (8*s) D,
      J (t,y+d) * (e t-e (y+d)) * (φ (F t) / |F (y+d) - F t|)
    let left := ∫ t in W, ∫ d in Ioc (8*s) D,
      J (y-d,t) * (e t-e (y-d)) * (φ (F t) / |F (y-d) - F t|);
    -(∫ c, weakScore S F c ∂cellLaw μ) = residual + (right + left) := by
  dsimp only
  have hscore := mixed_annular_population_score μ hbase hs₀ hs₁ hJ hs₀_nonneg hs₁_nonneg hJ_nonneg hF hder hψ h₀ h₁ hK
  have hsplit := LEANANN2.signed_middle_partner_split hs hD hy₀ hy₁ hF.1 hder hψ hremote hsep
    (mixed_annular_middle_integrable hJ hF hψ hC hK)
  dsimp only at hscore hsplit
  rw [hscore, hsplit, add_assoc]

#print axioms mixed_annular_partner_decomposition

end GW.LEANFULLA
