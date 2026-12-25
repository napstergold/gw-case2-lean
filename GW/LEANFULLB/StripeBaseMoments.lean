import GW.LEANFULLB.StripeBaseOracle
import GW.LEANFULLB.MarkedIntensity

/-! The baseline second moment and the probability of a discarded mark. -/

open Classical MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANCEX2 (triangle triangleMeasure)
open private triangle_measurable from GW.LEANCEX2.Design
open private measurePreserving_first_gap measurePreserving_second_gap marked_inverse_gap_integral
  from GW.LEANFULLB.MarkedIntensity

noncomputable section

private def endpointGapWeight (W G : Set ℝ) (H : ℝ → ℝ≥0∞) (t d : ℝ) : ℝ≥0∞ :=
  W.indicator (fun _ => 1) t * G.indicator H d

private theorem measurable_endpointGapWeight {W G : Set ℝ} (hW : MeasurableSet W)
    (hG : MeasurableSet G) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun p : ℝ × ℝ => endpointGapWeight W G H p.1 p.2) :=
  ((measurable_const.indicator hW).comp measurable_fst).mul
    ((hH.indicator hG).comp measurable_snd)

private theorem endpoint_gap_integral_le {a c : ℝ} {G : Set ℝ} (hG : MeasurableSet G)
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) (right : Bool) :
    (∫⁻ p, endpointGapWeight (Ioc a c) G H (if right then p.2 else p.1) (p.2-p.1)
      ∂triangleMeasure) ≤ ENNReal.ofReal (c-a) * ∫⁻ d in G, H d := by
  let f := fun p : ℝ × ℝ => endpointGapWeight (Ioc a c) G H p.1 p.2
  have hf : Measurable f := measurable_endpointGapWeight measurableSet_Ioc hG hH
  have hprod : (∫⁻ p, f p ∂(volume : Measure ℝ).prod volume) =
      ENNReal.ofReal (c-a) * ∫⁻ d in G, H d := by
    unfold f endpointGapWeight
    rw [lintegral_prod_mul (measurable_const.indicator measurableSet_Ioc).aemeasurable
      (hH.indicator hG).aemeasurable, lintegral_indicator measurableSet_Ioc,
      setLIntegral_const, one_mul, Real.volume_Ioc, lintegral_indicator hG]
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
  cases right
  · exact (measurePreserving_first_gap.lintegral_comp hf).trans hprod
  · exact (measurePreserving_second_gap.lintegral_comp hf).trans hprod

private theorem lintegral_two_endpoints {a c : ℝ} {G : Set ℝ} (hG : MeasurableSet G)
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p, endpointGapWeight (Ioc a c) G H p.1 (p.2-p.1) +
      endpointGapWeight (Ioc a c) G H p.2 (p.2-p.1) ∂triangleMeasure) ≤
      2 * (ENNReal.ofReal (c-a) * ∫⁻ d in G, H d) := by
  have hm := measurable_endpointGapWeight (W := Ioc a c) measurableSet_Ioc hG hH
  have hl : Measurable (fun p : ℝ × ℝ => endpointGapWeight (Ioc a c) G H p.1 (p.2-p.1)) :=
    hm.comp measurePreserving_first_gap.measurable
  rw [lintegral_add_left hl, two_mul]
  exact add_le_add (endpoint_gap_integral_le hG hH false) (endpoint_gap_integral_le hG hH true)

/-- The discarded middle scores can touch either local endpoint. -/
def stripeBaseDiscarded (W : Set ℝ) (b : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 ∈ W ∧ |p.2-1/2| < b) ∨ (p.2 ∈ W ∧ |p.1-1/2| < b)}

theorem measurableSet_stripeBaseDiscarded {W : Set ℝ} (hW : MeasurableSet W) (b : ℝ) :
    MeasurableSet (stripeBaseDiscarded W b) :=
  ((measurable_fst hW).inter (measurableSet_lt
    (continuous_abs.measurable.comp (measurable_snd.sub_const (1/2))) measurable_const)).union
  ((measurable_snd hW).inter (measurableSet_lt
    (continuous_abs.measurable.comp (measurable_fst.sub_const (1/2))) measurable_const))

/-- The baseline middle mark has density equal to the true inspection
gap. A discarded mark touches a rectangle of gap width at most `2b`. -/
theorem stripe_base_discarded_mass {a c b : ℝ} (hac : a ≤ c) (hb : 0 < b)
    (hW : ∀ t ∈ Ioc a c, |t - 1/2| ≤ b/4) :
    (triangleMeasure.withDensity (fun p => ENNReal.ofReal (p.2-p.1)))
      (stripeBaseDiscarded (Ioc a c) b) ≤ ENNReal.ofReal (8*(c-a)*b^2) := by
  let W := Ioc a c
  let S := stripeBaseDiscarded W b
  let G := Icc (0 : ℝ) (2*b)
  let H := fun _ : ℝ => ENNReal.ofReal (2*b)
  have hS : MeasurableSet S := measurableSet_stripeBaseDiscarded measurableSet_Ioc b
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  refine (lintegral_mono_ae ?_).trans
    ((lintegral_two_endpoints (a := a) (c := c) (G := G) (H := H)
      measurableSet_Icc measurable_const).trans_eq ?_)
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod volume) triangle_measurable]
      with p hp
    have ht : 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 := hp
    have hd : 0 ≤ p.2-p.1 := sub_nonneg.mpr ht.2.1.le
    by_cases hs : p ∈ S
    · rw [indicator_of_mem hs]
      have hd₂ : p.2-p.1 ≤ 2*b := by
        rcases hs with ⟨hl, hr⟩ | ⟨hr, hl⟩
        · have h₁ := (abs_le.mp (hW _ hl)).1
          have h₂ := (abs_lt.mp hr).2
          linarith
        · have h₁ := (abs_lt.mp hl).1
          have h₂ := (abs_le.mp (hW _ hr)).2
          linarith
      have hG : p.2-p.1 ∈ G := ⟨hd, hd₂⟩
      have he := ENNReal.ofReal_le_ofReal hd₂
      rcases hs with ⟨hl, _⟩ | ⟨hr, _⟩
      · exact he.trans (le_add_right (le_of_eq (by change _ = endpointGapWeight W G H p.1 (p.2-p.1); simp [endpointGapWeight, hl, hG, H])))
      · exact he.trans (le_add_left (le_of_eq (by change _ = endpointGapWeight W G H p.2 (p.2-p.1); simp [endpointGapWeight, hr, hG, H])))
    · rw [indicator_of_not_mem hs]
      exact zero_le _
  · rw [show G = Icc 0 (2*b) from rfl, show H = fun _ => ENNReal.ofReal (2*b) from rfl,
      setLIntegral_const, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*b), ← ENNReal.ofReal_mul (sub_nonneg.mpr hac),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring

/-- The exact raw conditional second moment on the baseline. -/
def stripeBaseOracleSquare (W : Set ℝ) (b : ℝ) (w : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let s := stripeBaseScores W b w p
  p.1 * s.1^2 + (1-p.2) * s.2.1^2 + (p.2-p.1) * (s.2.2.1 + s.2.2.2)^2

private theorem inv_gap_square_bound {b d q : ℝ} (hb : 0 < b) (hd : 3*b/4 ≤ d)
    (hq : d/2 ≤ q) : d * (q⁻¹)^2 ≤ 4*d⁻¹ := by
  have hd₀ : 0 < d := by linarith
  have hq₀ : 0 < q := by linarith
  have hi : q⁻¹ ≤ 2*d⁻¹ := by
    rw [← one_div q, ← div_eq_mul_inv 2 d, div_le_div_iff₀ hq₀ hd₀]
    linarith
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr hq₀.le) hi 2) hd₀.le).trans_eq ?_
  field_simp
  ring

private theorem stripe_base_oracle_square_pointwise {W : Set ℝ} {b : ℝ} (hb : 0 < b)
    {w : ℝ → ℝ} (hW : ∀ t ∈ W, |t - 1/2| ≤ b/4)
    (hw : ∀ t ∈ W, w t ∈ Icc (1/4) (3/4) ∧ |t-w t| ≤ b/4)
    {p : ℝ × ℝ} (hp : p ∈ triangle) :
    let T := endpointGapWeight W (Icc 0 1) (fun _ => 16)
    let M := endpointGapWeight W (Icc (b/2) 1) (fun d => ENNReal.ofReal (4*d⁻¹))
    ENNReal.ofReal (stripeBaseOracleSquare W b w p) ≤
      (T p.1 (p.2-p.1) + T p.2 (p.2-p.1)) + (M p.1 (p.2-p.1) + M p.2 (p.2-p.1)) := by
  let d := p.2-p.1
  let T := endpointGapWeight W (Icc 0 1) (fun _ => 16)
  let M := endpointGapWeight W (Icc (b/2) 1) (fun d => ENNReal.ofReal (4*d⁻¹))
  change ENNReal.ofReal (stripeBaseOracleSquare W b w p) ≤ (T p.1 d + T p.2 d) + (M p.1 d + M p.2 d)
  have ht : 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 := hp
  have hd : 0 < d := sub_pos.mpr ht.2.1
  have hd₁ : d ≤ 1 := by dsimp [d]; linarith [ht.1, ht.2.2]
  have hD : d ∈ Icc (0 : ℝ) 1 := ⟨hd.le, hd₁⟩
  have hinv {q : ℝ} (hq : 1/4 ≤ q) : q⁻¹ ≤ 4 := by
    have hq₀ : 0 < q := by linarith
    rw [← one_div, div_le_iff₀ hq₀]
    linarith
  let s := stripeBaseScores W b w p
  have hL : ENNReal.ofReal (p.1*s.1^2) ≤ T p.1 d := by
    by_cases h : p.1 ∈ W
    · simp only [s, stripeBaseScores, h, if_true, T, endpointGapWeight, hD,
        indicator_of_mem, one_mul]
      have h₀ : 0 ≤ (w p.1)⁻¹ := inv_nonneg.mpr (by linarith [(hw _ h).1.1])
      have hc := mul_le_mul (pow_le_pow_left₀ h₀ (hinv (hw _ h).1.1) 2)
        (show p.1 ≤ 1 by linarith [ht.2.1, ht.2.2]) ht.1.le (by positivity)
      rw [← ENNReal.ofReal_ofNat 16]
      apply ENNReal.ofReal_le_ofReal
      rwa [mul_comm p.1, show (16 : ℝ) = 4^2*1 by norm_num]
    · simp [s, stripeBaseScores, h]
  have hR : ENNReal.ofReal ((1-p.2)*s.2.1^2) ≤ T p.2 d := by
    by_cases h : p.2 ∈ W
    · simp only [s, stripeBaseScores, h, if_true, neg_sq, T, endpointGapWeight, hD,
        indicator_of_mem, one_mul]
      have hq : 1/4 ≤ 1-w p.2 := by linarith [(hw _ h).1.2]
      have h₀ : 0 ≤ (1-w p.2)⁻¹ := inv_nonneg.mpr (by linarith)
      have hc := mul_le_mul (pow_le_pow_left₀ h₀ (hinv hq) 2)
        (show 1-p.2 ≤ 1 by linarith [ht.1, ht.2.1]) (sub_nonneg.mpr ht.2.2.le) (by positivity)
      rw [← ENNReal.ofReal_ofNat 16]
      apply ENNReal.ofReal_le_ofReal
      rwa [mul_comm (1-p.2), show (16 : ℝ) = 4^2*1 by norm_num]
    · simp [s, stripeBaseScores, h]
  have hmid : ENNReal.ofReal (d*(s.2.2.1+s.2.2.2)^2) ≤ M p.1 d + M p.2 d := by
    by_cases hl : p.1 ∈ W ∧ b ≤ |p.2-1/2|
    · have hr : ¬(p.2 ∈ W ∧ b ≤ |p.1-1/2|) := by
        intro hr
        linarith [hr.2, hW _ hl.1]
      have hg := stripe_retained_gap (hW _ hl.1) hl.2
      rw [abs_of_nonneg hd.le] at hg
      have hG : d ∈ Icc (b/2) 1 := ⟨by linarith, hd₁⟩
      have hq : d/2 ≤ p.2-w p.1 := by
        dsimp [d] at hg ⊢
        linarith [(abs_le.mp (hw _ hl.1).2).1]
      calc
        _ ≤ ENNReal.ofReal (4*d⁻¹) := by
          simp only [s, stripeBaseScores, hl, hr, if_true, if_false, true_and, add_zero, neg_sq]
          exact ENNReal.ofReal_le_ofReal (inv_gap_square_bound hb hg hq)
        _ ≤ _ := le_add_right (le_of_eq (by simp [M, endpointGapWeight, hl.1, hG]))
    · by_cases hr : p.2 ∈ W ∧ b ≤ |p.1-1/2|
      · have hg := stripe_retained_gap (hW _ hr.1) hr.2
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2.1.le), neg_sub] at hg
        have hG : d ∈ Icc (b/2) 1 := ⟨by linarith, hd₁⟩
        have hq : d/2 ≤ w p.2-p.1 := by
          dsimp [d] at hg ⊢
          linarith [(abs_le.mp (hw _ hr.1).2).2]
        calc
          _ ≤ ENNReal.ofReal (4*d⁻¹) := by
            simp only [s, stripeBaseScores, hl, hr, if_true, if_false, true_and, zero_add]
            exact ENNReal.ofReal_le_ofReal (inv_gap_square_bound hb hg hq)
          _ ≤ _ := le_add_left (le_of_eq (by simp [M, endpointGapWeight, hr.1, hG]))
      · simp only [s, stripeBaseScores, hl, hr, if_false, add_zero, zero_pow (by decide : 2 ≠ 0),
          mul_zero, ENNReal.ofReal_zero, zero_le]
  change ENNReal.ofReal (p.1*s.1^2 + (1-p.2)*s.2.1^2 + d*(s.2.2.1+s.2.2.2)^2) ≤ _
  have hl₀ : 0 ≤ p.1*s.1^2 := mul_nonneg ht.1.le (sq_nonneg _)
  have hr₀ : 0 ≤ (1-p.2)*s.2.1^2 := mul_nonneg (sub_nonneg.mpr ht.2.2.le) (sq_nonneg _)
  rw [ENNReal.ofReal_add (add_nonneg hl₀ hr₀) (mul_nonneg hd.le (sq_nonneg _)),
    ENNReal.ofReal_add hl₀ hr₀]
  exact add_le_add (add_le_add hL hR) hmid

/-- The tails cost a constant per visit. In the middle mark one
inverse gap cancels with the gap in its true density. -/
theorem stripe_base_oracle_second_moment {a c b : ℝ} (hac : a ≤ c) (hb : 0 < b) (hb₁ : b ≤ 1)
    {w : ℝ → ℝ}
    (hW : ∀ t ∈ Ioc a c, |t - 1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc a c, w t ∈ Icc (1/4) (3/4) ∧ |t-w t| ≤ b/4) :
    (∫⁻ p, ENNReal.ofReal (stripeBaseOracleSquare (Ioc a c) b w p) ∂triangleMeasure) ≤
      ENNReal.ofReal ((c-a)*(32+8*Real.log (1/(b/2)))) := by
  let W := Ioc a c
  let T := endpointGapWeight W (Icc 0 1) (fun _ => 16)
  let M := endpointGapWeight W (Icc (b/2) 1) (fun d => ENNReal.ofReal (4*d⁻¹))
  have hT := measurable_endpointGapWeight (W := W) (G := Icc 0 1)
    measurableSet_Ioc measurableSet_Icc (measurable_const (a := (16 : ℝ≥0∞)))
  have hM : Measurable (fun d : ℝ => ENNReal.ofReal (4*d⁻¹)) :=
    (measurable_const.mul measurable_id.inv).ennreal_ofReal
  have hd : b/2 ≤ 1 := by linarith
  calc
    _ ≤ ∫⁻ p, (T p.1 (p.2-p.1) + T p.2 (p.2-p.1)) +
        (M p.1 (p.2-p.1) + M p.2 (p.2-p.1)) ∂triangleMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod volume) triangle_measurable]
        with p hp
      exact stripe_base_oracle_square_pointwise hb hW hw hp
    _ ≤ 2 * (ENNReal.ofReal (c-a) * ∫⁻ _ in Icc (0 : ℝ) 1, 16) +
        2 * (ENNReal.ofReal (c-a) * ∫⁻ d in Icc (b/2) 1, ENNReal.ofReal (4*d⁻¹)) := by
      have hm : Measurable (fun p : ℝ × ℝ => T p.1 (p.2-p.1) + T p.2 (p.2-p.1)) :=
        (hT.comp measurePreserving_first_gap.measurable).add
          (hT.comp measurePreserving_second_gap.measurable)
      rw [lintegral_add_left hm]
      exact add_le_add (lintegral_two_endpoints measurableSet_Icc measurable_const)
        (lintegral_two_endpoints measurableSet_Icc hM)
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
        marked_inverse_gap_integral (by positivity : 0 < b/2) hd (by norm_num : (0 : ℝ) ≤ 4)]
      have hlog : 0 ≤ 4*Real.log (1/(b/2)) :=
        mul_nonneg (by norm_num) (Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith)))
      rw [← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (sub_nonneg.mpr hac),
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hac), ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (sub_nonneg.mpr hac) (by norm_num)))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (sub_nonneg.mpr hac) hlog))]
      congr 1
      ring

#print axioms measurableSet_stripeBaseDiscarded
#print axioms stripe_base_discarded_mass
#print axioms stripe_base_oracle_second_moment

end
end GW.LEANFULLB
