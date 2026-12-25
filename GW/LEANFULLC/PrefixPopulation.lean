import GW.LEANFULLC.PrefixChart
import GW.LEANFULLC.PrefixMoment
import GW.LEANHALV2.Population

/-! The two marked prefix orientations share one signed radial tilt. -/

open MeasureTheory Set
open scoped Interval NNReal

namespace GW.LEANFULLC

open FG_GWC4 LEANFBALL LEANFBALL2 LEANG1 LEANMIX LEANPEEL LEANPEEL2 LEANQR LEANTILT

open private cell_mean_cut clippedLevel from GW.LEANHALV2.Population

set_option maxHeartbeats 600000 in
/-- Keep the checked reciprocal linearization for the actual clipped
dyadic means, and use the Hölder visit-density bound for their linear part. -/
theorem rough_clipped_middle_tilt (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {y l t b D a width M m : ℝ} {A γ : ℝ≥0}
    (hlt : l ≤ t) (hlo : y-a ≤ l) (hhi : t ≤ y+a) (hb : 0 < b) (hD : b ≤ D)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hbuf : 8*(a+m) ≤ b)
    (hL : 0 < y-D) (hR : y+D < 1) (hwidth : D+a ≤ width)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, |J p| ≤ M)
    (hreg : HolderOnWith A γ J (diagonalStrip width))
    (N : ℕ) (hN : D ≤ FG_GWC2.dyad b N)
    {F w : ℝ → ℝ} (hF : Measurable F) (hw : Measurable w)
    (hlevel : ∀ x, |w x-y| ≤ a) (hfit : ∀ v, |v-y| ∈ Icc b D → |F v-v| ≤ m) :
    let v (upper : Bool) (d : ℝ) := if upper then y-d else y+d
    let e (upper : Bool) (d : ℝ) := F (v upper d)-v upper d
    let cost (upper : Bool) := 2*(A : ℝ)*a^(γ : ℝ)*(∫ d in Icc b D, |e upper d| / d)+
      M*a*(∫ d in Icc b D, |e upper d| / d^2)
    let mean (upper : Bool) := ∑ j : Fin N, ∫ o,
      FG_GWC4.cellScore upper (Ioc l t) (partnerBand upper y b D j) F w o ∂observationLaw μ id
    |mean false + mean true - (t-l)*radialTilt (foldedRow (fun x u => J (x,u)) F y) D b| ≤
      2*(12*m*(a+m)*(3*M*(t-l))/b)+(t-l)*(cost false+cost true) := by
  intro v e cost mean
  have ha := (abs_nonneg _).trans (hlevel 0)
  have hlocal (x : ℝ) (hx : x ∈ Ioc l t) : |x-y| < b ∧ |x-y| ≤ a := by
    have h := abs_le.mpr ⟨show -a ≤ x-y by linarith [hx.1],show x-y ≤ a by linarith [hx.2]⟩
    exact ⟨h.trans_lt (by linarith),h⟩
  have hJM (p) (hp : p ∈ orderedTriangle 0 1) : J p ≤ M :=
    (le_abs_self _).trans (hcap _ ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1⟩)
  let frozen (upper : Bool) (d : ℝ) := J (y,v upper d)*e upper d/d
  let lin (upper : Bool) := ∫ o, annulusSide upper y l t b D F o ∂observationLaw μ id
  have hn (upper : Bool) : |mean upper-lin upper| ≤ 12*m*(a+m)*(3*M*(t-l))/b :=
    clipped_middle_mean μ hJ hμ hM hJM upper hlt hlo hhi hb hm hbuf N hN hF hw hlevel hfit
  have hf (upper : Bool) :
      |lin upper-(t-l)*(∫ d in b..D, frozen upper d)| ≤ (t-l)*cost upper :=
    rough_annulus_side_freeze μ hJ hμ hsym hlt hb hD ha hM hm hL hR hwidth
      hJ₀ hcap hreg hF hfit hlocal upper
  have hI (upper : Bool) : IntervalIntegrable (frozen upper) volume b D := by
    have hv : Measurable (v upper) := by
      cases upper
      · exact measurable_const.add measurable_id
      · exact measurable_const.sub measurable_id
    have hf : Measurable (frozen upper) :=
      ((hJ.comp (measurable_const.prodMk hv)).mul ((hF.comp hv).sub hv)).div measurable_id
    refine LEANANN3.intervalIntegrable_of_measurable_bound (K := M*m/b) hD hf fun d hd => ?_
    have hd₀ := hb.trans_le hd.1
    have hdist : |v upper d-y| = d := by
      cases upper
      · change |y+d-y| = d
        rw [show y+d-y=d by ring, abs_of_pos hd₀]
      · change |y-d-y| = d
        rw [show y-d-y= -d by ring, abs_neg, abs_of_pos hd₀]
    have hpartner := abs_le.mp (hdist.le.trans hd.2)
    have hrow := hcap (y,v upper d) ⟨⟨by linarith,by linarith⟩,
      ⟨by linarith [hpartner.1],by linarith [hpartner.2]⟩⟩
    have hfit' := hfit (v upper d) (by rwa [hdist])
    change |J (y,v upper d)*e upper d/d| ≤ _
    rw [abs_div, abs_mul, abs_of_pos hd₀]
    exact div_le_div₀ (mul_nonneg hM hm)
      (mul_le_mul hrow hfit' (abs_nonneg _) hM) hb hd.1
  have hfold : radialTilt (foldedRow (fun x u => J (x,u)) F y) D b =
      (∫ d in b..D, frozen false d)+(∫ d in b..D, frozen true d) := by
    rw [← intervalIntegral.integral_add (hI false) (hI true)]
    unfold radialTilt foldedRow
    simp only [add_div]
    rfl
  rw [hfold]
  have heq : mean false+mean true- (t-l)*((∫ d in b..D, frozen false d)+
      (∫ d in b..D, frozen true d)) =
      ((mean false-lin false)+(mean true-lin true))+
      ((lin false-(t-l)*(∫ d in b..D, frozen false d))+
        (lin true-(t-l)*(∫ d in b..D, frozen true d))) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (hn false) (hn true)))
    ((abs_add_le _ _).trans (add_le_add (hf false) (hf true)))).trans_eq (by ring))

#print axioms rough_clipped_middle_tilt

/-- Use the preceding bound for the actual preliminary prefix cut.
Only the population integral can ignore the deterministic endpoints. -/
theorem rough_preliminary_band_population_tilt
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {y Δ c b D width M m : ℝ} {A γ : ℝ≥0}
    (hΔ : 0 < Δ) (hc : c ∈ Icc y (y+3*Δ)) (hb : 0 < b) (hD : b ≤ D)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hbuf : 8*(3*Δ+m) ≤ b)
    (hL : 0 < y-D) (hR : y+D < 1) (hwidth : D+3*Δ ≤ width)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, |J p| ≤ M)
    (hreg : HolderOnWith A γ J (diagonalStrip width))
    (N : ℕ) (hN : D ≤ FG_GWC2.dyad b N)
    {F : ℝ → ℝ} (hF : Measurable F) (hfit : ∀ v, |v-y| ∈ Icc b D → |F v-v| ≤ m) :
    let len := c-(y-Δ/8)
    let v (upper : Bool) (d : ℝ) := if upper then y-d else y+d
    let e (upper : Bool) (d : ℝ) := F (v upper d)-v upper d
    let cost (upper : Bool) := 2*(A : ℝ)*(3*Δ)^(γ : ℝ)*(∫ d in Icc b D, |e upper d| / d)+
      M*(3*Δ)*(∫ d in Icc b D, |e upper d| / d^2)
    let mean (upper : Bool) := ∑ j : Fin N, ∫ o,
      cellScore upper (preliminaryPrefix y Δ c) (partnerBand upper y b D j) F (comparisonLevel y Δ) o
        ∂observationLaw μ id
    |mean false + mean true - len*radialTilt (foldedRow (fun x u => J (x,u)) F y) D b| ≤
      2*(12*m*(3*Δ+m)*(3*M*len)/b)+len*(cost false+cost true) := by
  dsimp only
  simp_rw [cell_mean_cut μ hμ hc.2]
  have hlev (t : ℝ) : |clippedLevel y Δ t-y| ≤ 3*Δ := by
    unfold clippedLevel
    have hlo := le_min (show y-2*Δ ≤ y+2*Δ by linarith)
      (le_max_left (y-2*Δ) (comparisonLevel y Δ t))
    have hhi := min_le_left (y+2*Δ) (max (y-2*Δ) (comparisonLevel y Δ t))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hw : Measurable (clippedLevel y Δ) := by
    unfold clippedLevel comparisonLevel
    exact measurable_const.min (measurable_const.max ((measurable_id.add measurable_const).div_const _))
  exact rough_clipped_middle_tilt μ hJ hμ hsym (by linarith [hc.1])
    (show y-3*Δ ≤ y-Δ/8 by linarith) hc.2 hb hD hM hm hbuf hL hR hwidth hJ₀ hcap hreg N hN hF hw hlev hfit

#print axioms rough_preliminary_band_population_tilt

end GW.LEANFULLC
