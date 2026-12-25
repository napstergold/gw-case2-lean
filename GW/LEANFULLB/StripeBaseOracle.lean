import GW.LEANCEX2.Design

/-! The baseline prefix scores in ESM S9, averaged over the three marks. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANCEX2 (triangle triangleMeasure)
open private triangle_measurable triangle_mass from GW.LEANCEX2.Design

noncomputable section

open Classical

/-- The baseline tail scores and the two signed middle scores.
The unperturbed partner uses its true value. -/
def stripeBaseScores (W : Set ℝ) (b : ℝ) (w : ℝ → ℝ) (p : ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  (if p.1 ∈ W then (w p.1)⁻¹ else 0,
   if p.2 ∈ W then -(1 - w p.2)⁻¹ else 0,
   if p.1 ∈ W ∧ b ≤ |p.2 - 1/2| then -(p.2 - w p.1)⁻¹ else 0,
   if p.2 ∈ W ∧ b ≤ |p.1 - 1/2| then (w p.2 - p.1)⁻¹ else 0)

/-- The exact conditional first moment for a baseline inspection pair. -/
def stripeBaseOracleMean (W : Set ℝ) (b : ℝ) (w : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let s := stripeBaseScores W b w p
  p.1 * s.1 + (1-p.2) * s.2.1 + (p.2-p.1) * (s.2.2.1 + s.2.2.2)

private theorem stripeBaseScores_measurable {W : Set ℝ} (hW : MeasurableSet W)
    (b : ℝ) {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (stripeBaseScores W b w) := by
  have h₁ : Measurable (fun p : ℝ × ℝ => w p.1) := hw.comp measurable_fst
  have h₂ : Measurable (fun p : ℝ × ℝ => w p.2) := hw.comp measurable_snd
  exact ((h₁.inv).ite (measurable_fst hW) measurable_const).prodMk
    ((((measurable_const.sub h₂).inv.neg).ite (measurable_snd hW) measurable_const).prodMk
    ((((measurable_snd.sub h₁).inv.neg).ite
      ((measurable_fst hW).inter (measurableSet_le measurable_const
        (continuous_abs.measurable.comp (measurable_snd.sub_const (1/2))))) measurable_const).prodMk
    (((h₂.sub measurable_fst).inv).ite
      ((measurable_snd hW).inter (measurableSet_le measurable_const
        (continuous_abs.measurable.comp (measurable_fst.sub_const (1/2))))) measurable_const)))

/-- On a retained middle mark the true difference is at least
`3b/4`. Only one of the two coordinates can contribute. -/
theorem stripe_retained_gap {b u v : ℝ}
    (hlocal : |u - 1/2| ≤ b/4) (hremote : b ≤ |v - 1/2|) :
    3*b/4 ≤ |v-u| := by
  have h := abs_add_le (v-u) (u-1/2)
  rw [show v-u+(u-1/2) = v-1/2 by ring] at h
  linarith

private theorem stripe_base_oracle_mean_pointwise {b : ℝ}
    {W : Set ℝ} {w : ℝ → ℝ}
    (hW : ∀ t ∈ W, |t - 1/2| ≤ b/4)
    (hw : ∀ t ∈ W, w t ∈ Icc (1/4) (3/4) ∧ w t ≤ t ∧ t-w t ≤ b/4)
    {p : ℝ × ℝ} (hp : p ∈ triangle) :
    -( (Icc (1/2-b) (1/2+b) ×ˢ W).indicator (fun _ : ℝ × ℝ => (1 : ℝ)) p) ≤
      stripeBaseOracleMean W b w p := by
  have hpair : 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 := hp
  have hleft : 0 ≤
      p.1 * (if p.1 ∈ W then (w p.1)⁻¹ else 0) +
      (p.2-p.1) * (if p.1 ∈ W ∧ b ≤ |p.2 - 1/2| then -(p.2-w p.1)⁻¹ else 0) := by
    by_cases h : p.1 ∈ W
    · have hpos : 0 < w p.1 := by linarith [(hw _ h).1.1]
      have htail : 1 ≤ p.1 * (w p.1)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
        exact (hw _ h).2.1
      have hgap : 0 < p.2-w p.1 := by linarith [(hw _ h).2.1]
      have hmiddle : (p.2-p.1) * (p.2-w p.1)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hgap, one_mul]
        linarith [(hw _ h).2.1]
      by_cases hk : b ≤ |p.2-1/2|
      · simp only [h, hk, true_and, if_true, mul_neg]
        linarith
      · simp only [h, hk, true_and, if_true, if_false, mul_zero, add_zero]
        linarith
    · simp [h]
  have hright :
      -((Icc (1/2-b) (1/2+b) ×ˢ W).indicator (fun _ : ℝ × ℝ => (1 : ℝ)) p) ≤
      (1-p.2) * (if p.2 ∈ W then -(1-w p.2)⁻¹ else 0) +
      (p.2-p.1) * (if p.2 ∈ W ∧ b ≤ |p.1 - 1/2| then (w p.2-p.1)⁻¹ else 0) := by
    by_cases h : p.2 ∈ W
    · have hpos : 0 < 1-w p.2 := by linarith [(hw _ h).1.2]
      have htail : (1-p.2) * (1-w p.2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hpos, one_mul]
        linarith [(hw _ h).2.1]
      by_cases hk : b ≤ |p.1-1/2|
      · have hg := stripe_retained_gap (hW _ h) hk
        rw [abs_of_nonpos (sub_nonpos.mpr hpair.2.1.le), neg_sub] at hg
        have hgap : 0 < w p.2-p.1 := by linarith [(hw _ h).2.2]
        have hmiddle : 1 ≤ (p.2-p.1) * (w p.2-p.1)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hgap, one_mul]
          linarith [(hw _ h).2.1]
        have hn : 0 ≤ (Icc (1/2-b) (1/2+b) ×ˢ W).indicator
            (fun _ : ℝ × ℝ => (1 : ℝ)) p := indicator_nonneg (fun _ _ => zero_le_one) _
        simp only [h, hk, true_and, if_true, mul_neg]
        linarith
      · have hi := abs_lt.mp (lt_of_not_ge hk)
        have hrect : p ∈ Icc (1/2-b) (1/2+b) ×ˢ W :=
          ⟨⟨by linarith [hi.1], by linarith [hi.2]⟩, h⟩
        simp only [h, hk, true_and, if_true, if_false, mul_neg, mul_zero, add_zero,
          indicator_of_mem hrect]
        linarith
    · have hrect : p ∉ Icc (1/2-b) (1/2+b) ×ˢ W := fun hmem => h hmem.2
      simp [h, hrect]
  unfold stripeBaseOracleMean stripeBaseScores
  dsimp only
  rw [mul_add]
  linarith

private theorem stripe_base_oracle_mean_bound {W : Set ℝ} {b : ℝ} (hb : 0 < b)
    {w : ℝ → ℝ} (hW : ∀ t ∈ W, |t - 1/2| ≤ b/4)
    (hw : ∀ t ∈ W, w t ∈ Icc (1/4) (3/4) ∧ w t ≤ t ∧ t-w t ≤ b/4)
    {p : ℝ × ℝ} (hp : p ∈ triangle) :
    ‖stripeBaseOracleMean W b w p‖ ≤ 8+4/b := by
  change 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 at hp
  have ht : ∀ t ∈ W, |(w t)⁻¹| ≤ 4 ∧ |(1-w t)⁻¹| ≤ 4 := by
    intro t ht
    have h₁ : 0 < w t := by linarith [(hw _ ht).1.1]
    have h₂ : 0 < 1-w t := by linarith [(hw _ ht).1.2]
    rw [abs_of_nonneg (inv_nonneg.mpr h₁.le), abs_of_nonneg (inv_nonneg.mpr h₂.le)]
    constructor <;> rw [← one_div, div_le_iff₀ (by assumption)] <;>
      linarith [(hw _ ht).1.1, (hw _ ht).1.2]
  have hl : |if p.1 ∈ W then (w p.1)⁻¹ else 0| ≤ 4 := by
    split_ifs with h
    · exact (ht _ h).1
    · norm_num
  have hr : |if p.2 ∈ W then -(1-w p.2)⁻¹ else 0| ≤ 4 := by
    split_ifs with h
    · rw [abs_neg]; exact (ht _ h).2
    · norm_num
  have hbound {d : ℝ} (hd : b/2 ≤ d) : |d⁻¹| ≤ 2/b := by
    have hd₀ : 0 < d := by linarith
    rw [abs_of_nonneg (inv_nonneg.mpr hd₀.le), ← one_div, div_le_div_iff₀ hd₀ hb]
    linarith
  have hml : |if p.1 ∈ W ∧ b ≤ |p.2-1/2| then -(p.2-w p.1)⁻¹ else 0| ≤ 2/b := by
    split_ifs with h
    · rw [abs_neg]
      apply hbound
      have hd := stripe_retained_gap (hW _ h.1) h.2
      rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1.le)] at hd
      linarith [(hw _ h.1).2.1]
    · simpa only [abs_zero] using (by positivity : 0 ≤ 2/b)
  have hmr : |if p.2 ∈ W ∧ b ≤ |p.1-1/2| then (w p.2-p.1)⁻¹ else 0| ≤ 2/b := by
    split_ifs with h
    · apply hbound
      have hd := stripe_retained_gap (hW _ h.1) h.2
      rw [abs_of_nonpos (sub_nonpos.mpr hp.2.1.le), neg_sub] at hd
      linarith [(hw _ h.1).2.2]
    · simpa only [abs_zero] using (by positivity : 0 ≤ 2/b)
  rw [Real.norm_eq_abs]
  dsimp only [stripeBaseOracleMean, stripeBaseScores]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (sub_pos.mpr hp.2.1)]
  refine (add_le_add (abs_add_le _ _) (mul_le_mul_of_nonneg_left (abs_add_le _ _)
    (sub_nonneg.mpr hp.2.1.le))).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hp.1, abs_of_pos (sub_pos.mpr hp.2.2)]
  have h₁ := mul_le_mul hl (show p.1 ≤ 1 by linarith [hp.2.1, hp.2.2])
    hp.1.le (by norm_num : (0 : ℝ) ≤ 4)
  have h₂ := mul_le_mul hr (show 1-p.2 ≤ 1 by linarith [hp.1, hp.2.1])
    (sub_nonneg.mpr hp.2.2.le) (by norm_num : (0 : ℝ) ≤ 4)
  have h₃ := mul_le_mul (add_le_add hml hmr)
    (show p.2-p.1 ≤ 1 by linarith [hp.1, hp.2.2]) (sub_nonneg.mpr hp.2.1.le)
    (by positivity : 0 ≤ 2/b+2/b)
  rw [mul_comm p.1, mul_comm (1-p.2), mul_comm (p.2-p.1)]
  calc
    _ ≤ 4*1 + 4*1 + (2/b+2/b)*1 := add_le_add (add_le_add h₁ h₂) h₃
    _ = 8+4/b := by ring

/-- The uniform baseline loses at most the area of one partner strip.
Multiply by `2/3` to obtain its contribution to the mixture. -/
theorem stripe_base_oracle_mean_lower {a c b : ℝ} (hac : a ≤ c) (hb : 0 < b)
    {w : ℝ → ℝ} (hwm : Measurable w)
    (hW : ∀ t ∈ Ioc a c, |t - 1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc a c, w t ∈ Icc (1/4) (3/4) ∧ w t ≤ t ∧ t-w t ≤ b/4) :
    -(2*b*(c-a)) ≤ ∫ p, stripeBaseOracleMean (Ioc a c) b w p ∂triangleMeasure := by
  classical
  let W := Ioc a c
  let R := Icc (1/2-b) (1/2+b) ×ˢ W
  let f := stripeBaseOracleMean W b w
  let g := R.indicator (fun _ : ℝ × ℝ => (1 : ℝ))
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Ioc
  letI : IsFiniteMeasure triangleMeasure := ⟨by rw [triangle_mass]; exact ENNReal.ofReal_lt_top⟩
  have hg : Integrable g triangleMeasure := (integrable_const _).indicator hR
  have hm := stripeBaseScores_measurable (W := W) measurableSet_Ioc b hwm
  have hf : Measurable f := by
    unfold f stripeBaseOracleMean
    exact ((measurable_fst.mul (measurable_fst.comp hm)).add
      ((measurable_const.sub measurable_snd).mul (measurable_fst.comp (measurable_snd.comp hm)))).add
      ((measurable_snd.sub measurable_fst).mul
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hm))).add
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hm)))))
  have hfb : ∀ᵐ p ∂triangleMeasure, ‖f p‖ ≤ 8+4/b := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod volume) triangle_measurable]
      with p hp
    exact stripe_base_oracle_mean_bound hb hW hw hp
  have hfi : Integrable f triangleMeasure := (integrable_const (8+4/b)).mono' hf.aestronglyMeasurable hfb
  have hmono : ∫ p, -g p ∂triangleMeasure ≤ ∫ p, f p ∂triangleMeasure := by
    apply integral_mono_ae hg.neg hfi
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod volume) triangle_measurable]
      with p hp
    exact stripe_base_oracle_mean_pointwise hW hw hp
  rw [integral_neg, show (∫ p, g p ∂triangleMeasure) = triangleMeasure.real R by
    rw [show g = R.indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator hR, setIntegral_const, smul_eq_mul, mul_one]] at hmono
  apply le_trans _ hmono
  rw [neg_le_neg_iff, measureReal_def]
  have hmass : triangleMeasure R ≤ ENNReal.ofReal (2*b*(c-a)) := calc
    _ ≤ ((volume : Measure ℝ).prod volume) R := Measure.restrict_le_self _
    _ = _ := by
      rw [show R = Icc (1/2-b) (1/2+b) ×ˢ W from rfl, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioc,
        ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1/2+b-(1/2-b))]
      congr 1
      ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr hac)))

#print axioms stripe_retained_gap
#print axioms stripe_base_oracle_mean_lower

end
end GW.LEANFULLB
