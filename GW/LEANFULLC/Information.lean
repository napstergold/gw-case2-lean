import GW.LEANFULLC.WeakScore

/-! The information operator in the displayed form of ESM (R3). -/

open MeasureTheory Set

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANANC LEANINT9 LEANJ4A LEANFBALL

noncomputable def roughInformation (J : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  let S := fun x v => J (x,v)
  (upperMass S x / x + lowerMass S x / (1 - x)) * φ x +
    ∫ v in Icc (0 : ℝ) 1, J (x,v) * ((φ x - φ v) / |x - v|)

/-- Equation (R3) for any smooth test vanishing at the endpoints, on the
simultaneous rectangle and weighted fitting events. -/
theorem rough_weak_score_r3 (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hsym : ∀ x v, J (x,v) = J (v,x))
    (hμ : μ.map visitPair = originalDesign 0 1 J) {K : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, J p ∈ Icc 0 K)
    {n : ℕ} (hn : 2 ≤ n) {row : Sample n} (hrect : RectangleCounts μ row)
    {F φ : ℝ → ℝ} (hF : F ∈ fits row) {E T : ℝ}
    (hE : weightedError (twoVisitDesign μ) F ≤ E) (hφ : ContDiff ℝ 3 φ)
    (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 0) (hT : 0 ≤ T)
    (hder : ∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv j φ x| ≤ T) :
    let f := fun x => (F x - x) * roughInformation J φ x
    Integrable f LEANANC.rowMeasure ∧
      |∫ x, f x ∂LEANANC.rowMeasure| ≤
        2571 * T * (E ^ 2 + (n : ℝ) ^ (-1/2 : ℝ) * (Real.log n) ^ (1/2 : ℝ)) := by
  intro f
  let u (x : ℝ) := φ x / GW.q x
  let S := fun x v => J (x,v)
  have hprod (x : ℝ) : GW.q x * u x = φ x := by
    by_cases hx : GW.q x = 0
    · rcases mul_eq_zero.mp (show x * (1 - x) = 0 from hx) with h | h
      · simp [h, hφ₀, GW.q]
      · have h₁ : x = 1 := by linarith
        simp [h₁, hφ₁, GW.q]
    · exact mul_div_cancel₀ (φ x) hx
  have hfun : (fun x => GW.q x * u x) = φ := funext hprod
  obtain ⟨hi, hb⟩ := rough_information_weak_score μ hJ hsym hμ hK hcap hn hrect hF hE
    (hfun.symm ▸ hφ) hT (by simpa only [hfun] using hder)
  have hunit : ∀ᵐ x ∂LEANANC.rowMeasure, x ∈ Ioo (0 : ℝ) 1 := by
    change ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1), x ∈ Ioo (0 : ℝ) 1
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0 : ℝ) 1 =ᵐ[volume] Icc 0 1)]
    exact ae_restrict_mem measurableSet_Ioo
  have heq : (fun x => (F x - x) * infoOnProduct S (upperMass S) (lowerMass S) u x)
      =ᵐ[LEANANC.rowMeasure] f := hunit.mono fun x hx => by
    change (F x - x) * infoOnProduct S (upperMass S) (lowerMass S) u x =
      (F x - x) * roughInformation J φ x
    have ht : ((1 - x) * upperMass S x + x * lowerMass S x) * u x =
        (upperMass S x / x + lowerMass S x / (1 - x)) * φ x := by
      have hupper : upperMass S x / x * GW.q x = (1 - x) * upperMass S x := by
        rw [GW.q, ← mul_assoc, div_mul_cancel₀ _ hx.1.ne', mul_comm]
      have hlower : lowerMass S x / (1 - x) * GW.q x = x * lowerMass S x := by
        rw [GW.q, mul_comm x (1 - x), ← mul_assoc,
          div_mul_cancel₀ _ (sub_pos.mpr hx.2).ne', mul_comm]
      calc
        _ = (upperMass S x / x * GW.q x + lowerMass S x / (1 - x) * GW.q x) * u x := by
          rw [hupper, hlower]
        _ = _ := by rw [← add_mul, mul_assoc, hprod]
    simp only [infoOnProduct, roughInformation, hprod, ht, S]
  exact ⟨hi.congr heq, by rwa [← integral_congr_ae heq]⟩

#print axioms rough_weak_score_r3

end GW.LEANFULLC
