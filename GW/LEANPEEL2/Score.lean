import GW.LEANPEEL2.Population
import GW.LEANPEEL2.Remote

/-! The signed exterior correction with the fitted-energy and tilt terms. -/

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace GW.LEANPEEL2

open LEANG1 LEANMIX LEANBRK FG_GWC4 LEANPEEL LEANQR

noncomputable section

/-- The two-orientation score bound on a real prefix of a concrete parent.
The remote term uses the weighted energy and the middle mean uses only
the sum of the two signed annulus tilts. The same statement applies to a
clipped fixed-window prefix and to a growing prefix. -/
theorem exterior_prefix_of_energy_and_tilt (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M K : ℝ} (hM₀ : 0 ≤ M) (hK : 0 ≤ K)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hJreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1, |J p-J q| ≤ K * dist p q)
    {n : ℕ} (row : Sample n) {l t u y a b d D m U T C E : ℝ}
    (hlt : l ≤ t) (htu : t ≤ u) (hlo : y-a ≤ l) (hhi : t ≤ y+a)
    (hm : 0 ≤ m) (hb : 0 < b) (hbd : b ≤ d) (hdD : d ≤ D)
    (hbuf : 8*(a+m) ≤ b) (hD₀ : 0 < y-D) (hD₁ : y+D < 1)
    (N H : ℕ) (hN : d ≤ FG_GWC2.dyad b N) (hH : D ≤ FG_GWC2.dyad d H)
    {F w weight : ℝ → ℝ} (hF : ValidCDF F) (hw : Monotone w) (hlevel : ∀ t', |w t'-y| ≤ a)
    (hball : ∀ v, |v-y| ≤ D → |F v-v| ≤ m)
    (hU : 0 ≤ U) (hrect : EligibleCounts (observationLaw μ id) row U)
    (hinner : ∀ upper, innerCount upper (Ioc l u) (partnerBand upper y b d) b N row ≤ T)
    (hC : 0 ≤ C)
    (hrow : ∀ upper p, p ∈ orderedTriangle 0 1 → (Real.toNNReal (J p) : ℝ) ≤
      C * Real.sqrt (weight (orient upper p).2))
    (hE : MemLp (fun v => (F v-v) * Real.sqrt (weight v)) 2 (volume.restrict (Ioo 0 1)))
    (hEn : Real.sqrt (∫ v in Ioo (0 : ℝ) 1, ((F v-v) * Real.sqrt (weight v))^2) ≤ E) :
    let ℓ := C*(t-l)*E
    |exteriorCorrection row F w (Ioc l t) y b -
        n * ((t-l) * LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D d)| ≤
      2 * ((64/49*m*T) + (11 * Real.sqrt (U*m*n*(3*M*(t-l))/d) + 18*U/d) +
        (((7*D/8)^2)⁻¹ * (2 * Real.sqrt (U*(n*ℓ)) + 5*U + n*ℓ))) +
      n * (2 * (12*m*(a+m)*(3*M*(t-l))/d) + 2 * (t-l) * ((K+M)*a*m/d)) := by
  dsimp only
  let P := observationLaw μ id
  let mean (upper : Bool) :=
    ∑ j : Fin H, ∫ o, cellScore upper (Ioc l t) (partnerBand upper y d D j) F w o ∂P
  have hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M :=
    fun p hp => (le_abs_self _).trans (hJM p hp)
  have hℓ (upper : Bool) :
      ∫ o in eligible upper (Ioc l t) (exterior upper y D),
        |F (visits upper o).2 - (visits upper o).2| ∂P ≤ C*(t-l)*E := by
    have hV : MeasurableSet (exterior upper y D) := by
      cases upper
      · exact measurableSet_Ico
      · exact measurableSet_Ioc
    exact marked_remote_error_of_energy μ hJ hμ upper hlt hC hV hF (hrow upper) hE hEn
  have hpop (upper : Bool) :
      |(∑ j : Fin H, n * ∫ o, cellScore upper (Ioc l t)
        (partnerBand upper y d D j) F w o ∂P) - n * mean upper| ≤ 0 := by
    rw [← Finset.mul_sum]
    simp [mean]
  have hside := signed_prefix_both μ hJ hμ hM₀ hM row hlt htu hlo hhi
    hm hb hbd hdD hbuf hD₀ hD₁ N H hN hH hF hw hlevel hball hU hrect
    hinner hℓ (fun upper => n * mean upper) hpop
  have htilt := clipped_middle_tilt μ hJ hμ hM₀ hK hJ₀ hJM hJreg hlt hlo hhi
    (hb.trans_le hbd) hdD hm (hbuf.trans hbd) hD₀ hD₁ H hH hF.1.measurable hw.measurable
    hlevel (fun v hv => hball v hv.2)
  let target := (t-l) * LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D d
  let X := exteriorCorrection row F w (Ioc l t) y b
  have hpop' : |(n : ℝ)*mean false + n*mean true - n*target| ≤
      n * (2*(12*m*(a+m)*(3*M*(t-l))/d) + 2*(t-l)*((K+M)*a*m/d)) := by
    rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left htilt (Nat.cast_nonneg n)
  change |X - n*target| ≤ _
  rw [show X - n*target = (X - (n*mean false+n*mean true)) +
    (n*mean false+n*mean true - n*target) by ring]
  refine (abs_add_le _ _).trans ?_
  simpa only [add_zero] using add_le_add hside hpop'

#print axioms exterior_prefix_of_energy_and_tilt

end
end GW.LEANPEEL2
