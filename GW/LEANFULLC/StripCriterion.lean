import GW.LEANFULLC.StripSchedule
import GW.LEANFULLC.StripShift
import GW.LEANFULLC.JacobianShift

/-! The visit-density hypotheses of S6.3 in the outer-variation case. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GW.LEANFULLC

open LEANG1

private abbrev unitInterval := Icc (0 : ℝ) 1
private abbrev square := unitInterval ×ˢ unitInterval

/-- The third alternative of Theorem 9 gives the strip modulus, (R1),
(R2), and the diagonal value for the actual probability-scale law. -/
theorem section_variation_schedule_bounds {a b target width : ℝ} (ht : target ∈ Ioo a b)
    (hwidth : 0 < width) {f : ℝ → ℝ} {k : ℝ × ℝ → ℝ} {Cf Ck α β c B : ℝ≥0}
    (hf : HolderOnWith Cf α f (Icc a b)) (hα : 0 < α)
    (hk : HolderOnWith Ck β k (orderedStrip a b width)) (hβ : 0 < β)
    (hc : 0 < c) (hfloor : ∀ x ∈ Icc a b, (c : ℝ) ≤ f x)
    (hkm : AEMeasurable k (volume.restrict (orderedTriangle a b)))
    (hcap : ∀ p ∈ closedOrdered a b, 0 ≤ k p ∧ k p ≤ (B : ℝ))
    (hdiag : 0 < k (target,target)) (hpool : pooledFloor a b k)
    (hm₁ : AEMeasurable (fun v => eVariationOn (fun z => k (z,v)) (Icc a b ∩ Iio (v-width)))
      (volume.restrict (Icc a b)))
    (hm₂ : AEMeasurable (fun v => eVariationOn (fun z => k (v,z)) (Icc a b ∩ Ioi (v+width)))
      (volume.restrict (Icc a b)))
    (hfinite : (∫⁻ v in Icc a b, eVariationOn (fun z => k (z,v)) (Icc a b ∩ Iio (v-width))) +
      (∫⁻ v in Icc a b, eVariationOn (fun z => k (v,z)) (Icc a b ∩ Ioi (v+width))) < ⊤)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure (originalDesign a b k)]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f)) :
    let μ := compactScheduleLaw a b k (cdf ν)
    let y := cdf ν target
    IsProbabilityMeasure μ ∧ y ∈ Ioo 0 1 ∧
    ∃ (J : ℝ × ℝ → ℝ) (C γ : ℝ≥0) (δ K A : ℝ),
      Measurable J ∧ 0 < δ ∧ 0 < γ ∧ γ ≤ 1 ∧ HolderOnWith C γ J (diagonalStrip δ) ∧ 0 < K ∧
      (∀ p ∈ square, 0 ≤ J p ∧ J p ≤ K) ∧
      (∀ x u, J (x,u) = J (u,x)) ∧ μ.map visitPair = originalDesign 0 1 J ∧
      J (y,y) = k (target,target) / f target ^ 2 ∧ 0 < J (y,y) ∧
      (∀ t, 0 < t → t < 1 → (∫ x in Icc 0 (1-t), ∫ v in unitInterval,
        |J (x+t,v) - J (x,v)|) ≤ A * t ^ (γ : ℝ)) ∧
      ∀ x ∈ unitInterval, RowIntegralBound J x K := by
  intro μ y
  obtain ⟨hprob, hy, Q, w, k', J, C, γ, δ, K, hQ, ha, hb, hmap, hw, ⟨d, hd, hdFloor⟩, hQ', hwEq,
    hk', hkStrip, hkCap, hver, hJ, hEq, hδ, hγ, hγOne, hγα, hγβ, hJreg, hK, hBound,
    hSym, hLaw, hDiag, hDiagPos, hR2⟩ :=
    holder_strip_schedule_bounds ht hwidth hf hα hk hβ hc hfloor hkm hcap hdiag hpool ν hν
  have hphysCap (p : ℝ × ℝ) : |k' p| ≤ (B : ℝ) := by
    simpa only [abs_of_nonneg (hkCap p).1] using (hkCap p).2
  obtain ⟨A, _, hA⟩ := reflected_physical_integrated_shift hwidth hQ ha hb hmap hw
    (fun x _ => hQ' x) hd hdFloor hk hk' hkStrip hver B.coe_nonneg hphysCap hm₁ hm₂ hfinite hγOne hγβ
  let R := k' ∘ sortVisits ∘ Prod.map Q Q
  have hRm : Measurable R := hk'.comp (lipschitzWith_sorted_clock hQ).continuous.measurable
  have hJw : EqOn J (fun p => R p * (w p.1 * w p.2)) square := by
    intro p hp
    change J p = R p * (w p.1 * w p.2)
    rw [hEq hp, hwEq p.1 hp.1, hwEq p.2 hp.2]
    rfl
  have hwcap (x : ℝ) (hx : x ∈ unitInterval) : |w x| ≤ (c : ℝ)⁻¹ := by
    have hfpos := (NNReal.coe_pos.mpr hc).trans_le (hfloor _ (hmap hx))
    rw [hwEq x hx, abs_of_nonneg (inv_nonneg.mpr hfpos.le)]
    exact (inv_le_inv₀ hfpos (NNReal.coe_pos.mpr hc)).mpr (hfloor _ (hmap hx))
  have hfw : HolderOnWith (Cf * (c⁻¹ : ℝ≥0) ^ (α : ℝ)) α (f ∘ Q) unitInterval := by
    simpa only [mul_one] using hf.comp (hQ.holderWith.holderOnWith unitInterval) hmap
  have hwreg := holder_inverse_of_floor hfw hc (fun x hx => hfloor (Q x) (hmap hx))
  have hwreg' : HolderOnWith (c⁻¹ * c⁻¹ * (Cf * (c⁻¹ : ℝ≥0) ^ (α : ℝ))) α w unitInterval := by
    intro x hx z hz
    rw [hwEq x hx, hwEq z hz]
    exact hwreg x hx z hz
  have hR1 := integrated_shift_with_jacobian hRm hJ hJw B.coe_nonneg
    (inv_nonneg.mpr c.coe_nonneg) (fun p _ => hphysCap (sortVisits (Prod.map Q Q p))) hwcap hwreg' hγα hA
  exact ⟨hprob, hy, J, C, γ, δ, K, _, hJ, hδ, hγ, hγOne, hJreg, hK, hBound,
    hSym, hLaw, hDiag, hDiagPos, hR1, hR2⟩

#print axioms section_variation_schedule_bounds

end GW.LEANFULLC
