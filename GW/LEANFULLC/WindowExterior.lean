import GW.LEANFULLC.PrefixAnnuli
import GW.LEANFULLC.PrefixRemote
import GW.LEANUNIF.Exterior

/-! Fitted prefix scores under the strip Hölder and integrated row bounds. -/

open MeasureTheory Set
open scoped BigOperators Interval NNReal

namespace GW.LEANFULLC

open FG_GWC4 LEANANN3 LEANBRK LEANFBALL LEANG1 LEANJ4A LEANMIX LEANPEEL LEANPEEL2 LEANQR LEANTILT

private abbrev I := Icc (0 : ℝ) 1

open private prefix_second_moment_le_first from GW.LEANFULLC.PrefixAnnuli

private theorem radial_first_moment_of_uniform_bound {e : ℝ → ℝ} {d D m : ℝ}
    (hd : 0 < d) (hdD : d ≤ D) (hm : 0 ≤ m) (he : Measurable e)
    (hfit : ∀ s ∈ Icc d D, |e s| ≤ m) :
    (∫ s in Icc d D, |e s|/s) ≤ m*Real.log (D/d) := by
  have hi := (radial_integrability hd hdD he hm hm hfit).2.2.2
  have hcont : ContinuousOn (fun s : ℝ => m*s⁻¹) (uIcc d D) := by
    rw [uIcc_of_le hdD]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun s hs => (hd.trans_le hs.1).ne')
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hdD,
    ← integral_inv_of_pos hd (hd.trans_le hdD), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hdD hi hcont.intervalIntegrable fun s hs => ?_
  simpa only [div_eq_mul_inv] using
    div_le_div_of_nonneg_right (hfit s hs) (hd.trans_le hs.1).le

set_option maxHeartbeats 900000 in
/-- The middle dyadic bands keep their signed mean. On almost every row
of the local prefix, (R2) bounds the distant mean by the weighted error. -/
theorem rough_window_exterior_prefix
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {M C width : ℝ} {A γ : ℝ≥0} (hM : 0 ≤ M)
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hreg : HolderOnWith A γ J (diagonalStrip width))
    {n : ℕ} (row : Sample n) {l t u y a b d D m U T E : ℝ}
    (hlt : l ≤ t) (htu : t ≤ u) (hlo : y-a ≤ l) (hhi : t ≤ y+a)
    (hm : 0 ≤ m) (hb : 0 < b) (hbd : b ≤ d) (hdD : d ≤ D)
    (hbuf : 8*(a+m) ≤ b) (hy₀ : 0 < y-D) (hy₁ : y+D < 1) (hwidth : D+a ≤ width)
    (N H : ℕ) (hN : d ≤ FG_GWC2.dyad b N) (hH : D ≤ FG_GWC2.dyad d H)
    {F w : ℝ → ℝ} (hF : ValidCDF F) (hw : Monotone w) (hlevel : ∀ x, |w x-y| ≤ a)
    (hball : ∀ v, |v-y| ≤ D → |F v-v| ≤ m)
    (hU : 0 ≤ U) (hrect : EligibleCounts (observationLaw μ id) row U)
    (hinner : ∀ upper, innerCount upper (Ioc l u) (partnerBand upper y b d) b N row ≤ T)
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict I, x ∈ Ioc l t → RowIntegralBound J x C)
    (hE : weightedError (twoVisitDesign μ) F ≤ E) :
    let ℓ := (t-l)*(Real.sqrt C*(Real.sqrt 2*E))
    let cost := (2*(A : ℝ)*a^(γ : ℝ) + M*a/d)*(m*Real.log (D/d))
    |exteriorCorrection row F w (Ioc l t) y b -
        n * ((t-l)*radialTilt (foldedRow (fun x u => J (x,u)) F y) D d)| ≤
      2 * ((64/49*m*T) + (11*Real.sqrt (U*m*n*(3*M*(t-l))/d) + 18*U/d) +
        (((7*D/8)^2)⁻¹ * (2*Real.sqrt (U*(n*ℓ)) + 5*U + n*ℓ))) +
      n * (2*(12*m*(a+m)*(3*M*(t-l))/d) + (t-l)*(2*cost)) := by
  intro ℓ cost
  let P := observationLaw μ id
  let mean (upper : Bool) :=
    ∑ j : Fin H, ∫ o, cellScore upper (Ioc l t) (partnerBand upper y d D j) F w o ∂P
  have ha := (abs_nonneg _).trans (hlevel 0)
  have hd := hb.trans_le hbd
  have hSI : Ioc l t ⊆ I := by
    intro x hx
    change l < x ∧ x ≤ t at hx
    have haD : a ≤ D := by linarith
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hsub : orderedTriangle 0 1 ⊆ I ×ˢ I :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1⟩
  have hcap' p hp : |J p| ≤ M := (abs_of_nonneg (hcap p hp).1).trans_le (hcap p hp).2
  have hℓ (upper : Bool) :
      (∫ o in eligible upper (Ioc l t) (exterior upper y D),
        |F (visits upper o).2 - (visits upper o).2| ∂P) ≤ ℓ := by
    have hV : MeasurableSet (exterior upper y D) := by
      cases upper
      · exact measurableSet_Ico
      · exact measurableSet_Ioc
    simpa only [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlt), ℓ]
      using marked_partner_error_of_row_bound μ hJ hμ hsym hM hcap
        measurableSet_Ioc hSI hV hR2 hF hE upper
  have hmean (upper : Bool) :
      |(∑ j : Fin H, n * ∫ o, cellScore upper (Ioc l t)
        (partnerBand upper y d D j) F w o ∂P) - n * mean upper| ≤ 0 := by
    rw [← Finset.mul_sum]
    simp [mean]
  have hside := signed_prefix_both μ hJ hμ hM (fun p hp => (hcap p (hsub hp)).2)
    row hlt htu hlo hhi hm hb hbd hdD hbuf hy₀ hy₁ N H hN hH hF hw hlevel hball hU hrect
    hinner hℓ (fun upper => n * mean upper) hmean
  let v (upper : Bool) (s : ℝ) := if upper then y-s else y+s
  let e (upper : Bool) (s : ℝ) := F (v upper s)-v upper s
  have hcost (upper : Bool) :
      2*(A : ℝ)*a^(γ : ℝ)*(∫ s in Icc d D, |e upper s|/s)+
        M*a*(∫ s in Icc d D, |e upper s|/s^2) ≤ cost := by
    have hv : Measurable (v upper) := by
      cases upper
      · exact measurable_const.add measurable_id
      · exact measurable_const.sub measurable_id
    have he : Measurable (e upper) := (hF.1.measurable.comp hv).sub hv
    have hbnd (s : ℝ) (hs : s ∈ Icc d D) : |e upper s| ≤ m := by
      apply hball
      have hs₀ := hd.le.trans hs.1
      cases upper
      · simpa only [v, Bool.false_eq_true, if_false, add_sub_cancel_left, abs_of_nonneg hs₀] using hs.2
      · change |y-s-y| ≤ D
        rw [show y-s-y = -s by ring, abs_neg, abs_of_nonneg hs₀]
        exact hs.2
    have h₁ := radial_first_moment_of_uniform_bound hd hdD hm he hbnd
    have h₂ := (prefix_second_moment_le_first hd hdD hm he hbnd).trans
      (div_le_div_of_nonneg_right h₁ hd.le)
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hM ha))).trans_eq (by dsimp [cost]; ring)
  have ht := rough_clipped_middle_tilt μ hJ hμ hsym hlt hlo hhi hd hdD hM hm
    (hbuf.trans hbd) hy₀ hy₁ hwidth (fun p hp => (hcap p (hsub hp)).1) hcap' hreg H hH
    hF.1.measurable hw.measurable hlevel (fun x hx => hball x hx.2)
  dsimp only at ht
  change |mean false + mean true - (t-l)*radialTilt (foldedRow (fun x u => J (x,u)) F y) D d| ≤ _ at ht
  have hpop := ht.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (show _ ≤ 2*cost from (add_le_add (hcost false) (hcost true)).trans_eq (two_mul _).symm)
    (sub_nonneg.mpr hlt)) _)
  let target := (t-l)*radialTilt (foldedRow (fun x u => J (x,u)) F y) D d
  let X := exteriorCorrection row F w (Ioc l t) y b
  change |X - n*target| ≤ _
  rw [show X-n*target = (X-(n*mean false+n*mean true)) +
    n*(mean false+mean true-target) by ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
  simpa only [add_zero] using add_le_add hside
    (mul_le_mul_of_nonneg_left hpop (Nat.cast_nonneg n))

#print axioms rough_window_exterior_prefix

end GW.LEANFULLC
