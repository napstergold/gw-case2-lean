import GW.LEANANC.Anchor
import Mathlib.Tactic.LinearCombination

open Set MeasureTheory Filter
open scoped Topology Interval NNReal

namespace GW.LEANANC

private abbrev I := Icc (0 : ℝ) 1

/-- Upper and lower adjacent-visit masses. The diagonal is omitted. -/
noncomputable def upperMass (J : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v in I, (Ioi x).indicator (J x) v

noncomputable def lowerMass (J : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v in I, (Iio x).indicator (J x) v

/-- The manuscript's fixed multiplication coefficient, with no singular
quotient, including at either endpoint. -/
noncomputable def anchorBeta (J : ℝ → ℝ → ℝ) (s₀ s₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * s₀ x + (1 - x) * s₁ x + ∫ v in I, J x v * |x - v|

/-- The information operator applied to `q * f`. The tail terms use their
canceled expressions so that they also have the intended endpoint values. -/
noncomputable def infoOnProduct (J : ℝ → ℝ → ℝ) (s₀ s₁ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((1 - x) * s₀ x + x * s₁ x) * f x +
    ∫ v in I, J x v * ((q x * f x - q v * f v) / |x - v|)

/-- The regularization affects the jump kernel only. -/
noncomputable def anchorOperator (J : ℝ → ℝ → ℝ) (s₀ s₁ : ℝ → ℝ) (ε : ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  anchorBeta J s₀ s₁ x * f x +
    ∫ v in I, J x v * q v * ((f x - f v) / (|x - v| + ε))

theorem upperMass_as_intervalIntegral (J : ℝ → ℝ → ℝ) {x : ℝ} (hx : x ∈ I) :
    upperMass J x = ∫ v in x..1, J x v := by
  have hi : Ioi x ∩ I = Ioc x 1 := by
    ext v
    constructor
    · exact fun hv => ⟨hv.1, hv.2.2⟩
    · exact fun hv => ⟨hv.1, hx.1.trans hv.1.le, hv.2⟩
  rw [upperMass, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    intervalIntegral.integral_of_le hx.2, hi]

theorem lowerMass_as_intervalIntegral (J : ℝ → ℝ → ℝ) {x : ℝ} (hx : x ∈ I) :
    lowerMass J x = ∫ v in (0 : ℝ)..x, J x v := by
  rw [lowerMass, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc (μ := volume)]
  suffices (Iio x ∩ I : Set ℝ) = Ico 0 x by
    rw [this, ← integral_Icc_eq_integral_Ico]
  ext v
  constructor
  · exact fun hv => ⟨hv.2.1, hv.1⟩
  · exact fun hv => ⟨hv.2, hv.1, hv.2.le.trans hx.2⟩

theorem rowMass_partition {J : ℝ → ℝ → ℝ} {x : ℝ}
    (hx : x ∈ I) (hJ : IntegrableOn (J x) I) :
    lowerMass J x + upperMass J x = ∫ v in I, J x v := by
  rw [lowerMass_as_intervalIntegral J hx, upperMass_as_intervalIntegral J hx,
    intervalIntegral.integral_add_adjacent_intervals, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  · exact integral_Icc_eq_integral_Ioc.symm
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr
      (hJ.mono_set fun _ hv => ⟨hv.1.le, hv.2.trans hx.2⟩)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2).mpr
      (hJ.mono_set fun _ hv => ⟨hx.1.trans hv.1.le, hv.2⟩)

private theorem distRow_integrableOn {J : ℝ → ℝ → ℝ} {x : ℝ}
    (hx : x ∈ I) (hJ : IntegrableOn (J x) I) :
    IntegrableOn (fun v => J x v * |x - v|) I := by
  apply hJ.norm.mono'
  · exact hJ.aestronglyMeasurable.mul
      (continuous_const.sub continuous_id).abs.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet I)] with v hv
    have h : |x - v| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hv.2], by linarith [hx.2, hv.1]⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) h

private theorem tail_integrableOn {J : ℝ → ℝ → ℝ} {x : ℝ}
    (hJ : IntegrableOn (J x) I) : IntegrableOn (fun v => J x v * tail x v) I := by
  have hi := ((hJ.indicator (measurableSet_Ioi (a := x))).const_mul (1 - x)).add
    ((hJ.indicator (measurableSet_Iio (a := x))).const_mul x)
  refine hi.congr (Filter.Eventually.of_forall fun v => ?_)
  rcases lt_trichotomy x v with h | rfl | h
  · simp [tail, h, not_lt.mpr h.le, mul_comm]
  · simp [tail]
  · simp [tail, h, not_lt.mpr h.le, mul_comm]

private theorem pairRow_integral {J : ℝ → ℝ → ℝ} {x : ℝ}
    (hx : x ∈ I) (hJ : IntegrableOn (J x) I) :
    IntegrableOn (fun v => J x v * pair 0 x v) I ∧
      B J 0 x = (∫ v in I, J x v * |x - v|) + x * upperMass J x + (1 - x) * lowerMass J x := by
  have hplus := (hJ.indicator (measurableSet_Ioi (a := x))).const_mul x
  have hminus := (hJ.indicator (measurableSet_Iio (a := x))).const_mul (1 - x)
  have heq (v : ℝ) : J x v * pair 0 x v =
      J x v * |x - v| + x * (Ioi x).indicator (J x) v +
        (1 - x) * (Iio x).indicator (J x) v := by
    rw [pair_zero]
    rcases lt_trichotomy x v with h | rfl | h
    · simp [endpoint, h, not_lt.mpr h.le, abs_of_neg (sub_neg.mpr h)]
      ring
    · simp [endpoint]
    · simp [endpoint, h, not_lt.mpr h.le, abs_of_pos (sub_pos.mpr h)]
      ring
  have hd := distRow_integrableOn hx hJ
  refine ⟨((hd.add hplus).add hminus).congr (Filter.Eventually.of_forall fun v => (heq v).symm), ?_⟩
  rw [B]
  simp_rw [heq]
  unfold upperMass lowerMass
  rw [← integral_const_mul, ← integral_const_mul]
  have houter := integral_add (hd.add hplus) hminus
  have hinner := integral_add hd hplus
  simpa only [Pi.add_apply, hinner] using houter

private theorem integral_tail {J : ℝ → ℝ → ℝ} {x : ℝ}
    (hJ : IntegrableOn (J x) I) :
    (∫ v in I, J x v * tail x v) = (1 - x) * upperMass J x + x * lowerMass J x := by
  have heq (v : ℝ) : J x v * tail x v =
      (1 - x) * (Ioi x).indicator (J x) v + x * (Iio x).indicator (J x) v := by
    rcases lt_trichotomy x v with h | rfl | h
    · simp [tail, h, not_lt.mpr h.le, mul_comm]
    · simp [tail]
    · simp [tail, h, not_lt.mpr h.le, mul_comm]
  simp only [heq, integral_add ((hJ.indicator (measurableSet_Ioi (a := x))).const_mul (1 - x))
    ((hJ.indicator (measurableSet_Iio (a := x))).const_mul x), integral_const_mul, upperMass, lowerMass]

/-- Flow balance identifies the two signed tail excesses and converts the
M2I coefficient into the manuscript coefficient. -/
theorem anchorBeta_eq_B_add_excess {J : ℝ → ℝ → ℝ} {s₀ s₁ : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ I) (hJ : IntegrableOn (J x) I)
    (hflow : s₀ x + lowerMass J x = s₁ x + upperMass J x) :
    anchorBeta J s₀ s₁ x = B J 0 x + (s₀ x - upperMass J x) := by
  unfold anchorBeta
  rw [(pairRow_integral hx hJ).2]
  linear_combination (x - 1) * hflow

/-- The fixed multiplication term lies between zero and the full visit mass. -/
theorem anchorBeta_mem_Icc {J : ℝ → ℝ → ℝ} {s₀ s₁ : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ I) (hJ : IntegrableOn (J x) I)
    (hJ₀ : ∀ v ∈ I, 0 ≤ J x v) (hs₀ : 0 ≤ s₀ x) (hs₁ : 0 ≤ s₁ x) :
    anchorBeta J s₀ s₁ x ∈ Icc 0 (s₀ x + s₁ x + ∫ v in I, J x v) := by
  have hxc : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  unfold anchorBeta
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg hx.1 hs₀) (mul_nonneg hxc hs₁))
      (setIntegral_nonneg measurableSet_Icc fun v hv => mul_nonneg (hJ₀ v hv) (abs_nonneg _))
  · apply add_le_add (add_le_add (mul_le_of_le_one_left hs₀ hx.2)
      (mul_le_of_le_one_left hs₁ (by linarith [hx.1]))) _
    apply setIntegral_mono_on (distRow_integrableOn hx hJ) hJ measurableSet_Icc
    intro v hv
    exact mul_le_of_le_one_right (hJ₀ v hv)
      (abs_le.mpr ⟨by linarith [hx.1, hv.2], by linarith [hx.2, hv.1]⟩)

/-- The unsmoothed conjugated operator is exactly the information operator
applied to `q * f`, including the canceled tail expressions at 0 and 1. -/
theorem anchorOperator_zero_eq_infoOnProduct
    {J : ℝ → ℝ → ℝ} {s₀ s₁ f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ I) (hJ : IntegrableOn (J x) I)
    (hflow : s₀ x + lowerMass J x = s₁ x + upperMass J x)
    (hjump : IntegrableOn (fun v => J x v * q v * ((f x - f v) / |x - v|)) I) :
    anchorOperator J s₀ s₁ 0 f x = infoOnProduct J s₀ s₁ f x := by
  let a : ℝ → ℝ := fun v => J x v * tail x v * f x
  let b : ℝ → ℝ := fun v => J x v * ((q x * f x - q v * f v) / |x - v|)
  let c : ℝ → ℝ := fun v => J x v * q v * ((f x - f v) / |x - v|)
  have ha : IntegrableOn a I := (tail_integrableOn hJ).mul_const _
  have hab : IntegrableOn (fun v => a v + b v) I := by
    have hi := ((pairRow_integral hx hJ).1.mul_const (f x)).add hjump
    refine hi.congr (Filter.Eventually.of_forall fun v => ?_)
    simp only [a, b, Pi.add_apply, pair, add_zero, div_eq_mul_inv]
    ring
  have hb : IntegrableOn b I := by
    refine (hab.sub ha).congr (Filter.Eventually.of_forall fun v => ?_)
    simp
  have hc : (∫ v in I, a v + b v) = B J 0 x * f x + ∫ v in I, c v := by
    have hconj := GW.conjugation J f 0 x (pairRow_integral hx hJ).1 (by simpa using hjump)
    simp only [add_zero] at hconj
    change _ = _ + ∫ v in I, J x v * q v * ((f x - f v) / |x - v|)
    rw [← hconj]
    apply setIntegral_congr_fun measurableSet_Icc
    intro v _
    simp only [a, b, mul_add, mul_assoc]
  rw [integral_add ha hb] at hc
  have htail : (∫ v in I, a v) = ((1 - x) * upperMass J x + x * lowerMass J x) * f x := by
    change (∫ v in I, J x v * tail x v * f x) = _
    rw [integral_mul_const, integral_tail hJ]
  rw [htail] at hc
  have hβ := anchorBeta_eq_B_add_excess hx hJ hflow
  simp only [anchorOperator, add_zero, infoOnProduct]
  change anchorBeta J s₀ s₁ x * f x + (∫ v in I, c v) =
    ((1 - x) * s₀ x + x * s₁ x) * f x + ∫ v in I, b v
  linear_combination -hc + f x * hβ + (x * f x) * hflow

/-- On the interior the canceled tail multiplier equals the manuscript's
tail weight times the product (q f). -/
theorem tail_product_interior (s₀ s₁ f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (s₀ x / x + s₁ x / (1 - x)) * (q x * f x) =
      ((1 - x) * s₀ x + x * s₁ x) * f x := by
  unfold q
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

/-- The endpoint conventions for the information tail follow from actual
one-sided limits on the interior. -/
theorem tail_product_endpoint_limits {s₀ s₁ f : ℝ → ℝ}
    (hs₀ : ContinuousOn s₀ I) (hs₁ : ContinuousOn s₁ I) (hf : ContinuousOn f I) :
    (Tendsto (fun x => (s₀ x / x + s₁ x / (1 - x)) * (q x * f x))
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (s₀ 0 * f 0))) ∧
    (Tendsto (fun x => (s₀ x / x + s₁ x / (1 - x)) * (q x * f x))
      (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (s₁ 1 * f 1))) := by
  have hc : ContinuousOn (fun x => ((1 - x) * s₀ x + x * s₁ x) * f x) I :=
    ((((continuousOn_const.sub continuousOn_id).mul hs₀).add (continuousOn_id.mul hs₁))).mul hf
  have heq (a : ℝ) :
      (fun x => ((1 - x) * s₀ x + x * s₁ x) * f x) =ᶠ[𝓝[Ioo (0 : ℝ) 1] a]
        (fun x => (s₀ x / x + s₁ x / (1 - x)) * (q x * f x)) :=
    (show ∀ᶠ x in 𝓝[Ioo (0 : ℝ) 1] a, x ∈ Ioo 0 1 from self_mem_nhdsWithin).mono
      fun _ hx => (tail_product_interior s₀ s₁ f hx).symm
  have h₀ : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  constructor
  · simpa using (tendsto_nhdsWithin_mono_left Ioo_subset_Icc_self (hc 0 h₀).tendsto).congr' (heq 0)
  · simpa using (tendsto_nhdsWithin_mono_left Ioo_subset_Icc_self (hc 1 h₁).tendsto).congr' (heq 1)

/-- Lipschitz inputs make the unregularized jump row integrable. The
diagonal value uses Lean's zero quotient, which does not affect the integral. -/
theorem unregularized_jump_integrableOn
    {J : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {x : ℝ} {L : ℝ≥0}
    (hx : x ∈ I) (hJ : IntegrableOn (J x) I) (hf : LipschitzOnWith L f I) :
    IntegrableOn (fun v => J x v * q v * ((f x - f v) / |x - v|)) I := by
  have hq : Continuous (q : ℝ → ℝ) := continuous_id.mul (continuous_const.sub continuous_id)
  apply (hJ.norm.mul_const (L : ℝ)).mono'
  · have hm : AEStronglyMeasurable f (volume.restrict I) :=
        hf.continuousOn.aestronglyMeasurable measurableSet_Icc
    have hd : Continuous (fun v : ℝ => |x - v|) := (continuous_const.sub continuous_id).abs
    have ha : AEStronglyMeasurable (fun v => f x - f v) (volume.restrict I) :=
      aestronglyMeasurable_const.sub hm
    have hquot : AEMeasurable (fun v => (f x - f v) / |x - v|) (volume.restrict I) :=
      ha.aemeasurable.div hd.measurable.aemeasurable
    exact ((hJ.aemeasurable.mul hq.measurable.aemeasurable).mul hquot).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet I)] with v hv
    have hL : |(f x - f v) / (|x - v|)| ≤ L := by
      by_cases h : x = v
      · subst v
        simp
      · rw [abs_div, abs_abs, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))]
        simpa [Real.dist_eq] using hf.dist_le_mul x hx v hv
    have hqv : 0 ≤ q v := mul_nonneg hv.1 (sub_nonneg.mpr hv.2)
    have hqv' : q v ≤ 1 := by
      unfold q
      exact (mul_le_of_le_one_right hv.1 (by linarith [hv.1])).trans hv.2
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hqv]
    calc
      |J x v| * q v * |(f x - f v) / (|x - v|)| ≤ |J x v| * |(f x - f v) / (|x - v|)| :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hqv') (abs_nonneg _)
      _ ≤ |J x v| * L := mul_le_mul_of_nonneg_left hL (abs_nonneg _)

theorem anchorOperator_zero_eq_infoOnProduct_of_lipschitz
    {J : ℝ → ℝ → ℝ} {s₀ s₁ f : ℝ → ℝ} {x : ℝ} {L : ℝ≥0}
    (hx : x ∈ I) (hJ : IntegrableOn (J x) I)
    (hflow : s₀ x + lowerMass J x = s₁ x + upperMass J x)
    (hf : LipschitzOnWith L f I) :
    anchorOperator J s₀ s₁ 0 f x = infoOnProduct J s₀ s₁ f x :=
  anchorOperator_zero_eq_infoOnProduct hx hJ hflow (unregularized_jump_integrableOn hx hJ hf)

/-- Substituting the constant multiplier gives the identity `A q = β`. -/
theorem infoOn_q_eq_anchorBeta {J : ℝ → ℝ → ℝ} {s₀ s₁ : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ I) (hJ : IntegrableOn (J x) I)
    (hflow : s₀ x + lowerMass J x = s₁ x + upperMass J x) :
    infoOnProduct J s₀ s₁ (fun _ => 1) x = anchorBeta J s₀ s₁ x := by
  simpa [anchorOperator] using
    (anchorOperator_zero_eq_infoOnProduct (f := fun _ => 1) hx hJ hflow (by simp)).symm

/-- The flow-balanced multiplication coefficient inherits a continuous
within-interval derivative from the tails and the smooth half-rows of J. -/
theorem anchorBeta_C1
    {J dJ : ℝ → ℝ → ℝ} {s₀ s₁ d₀ d₁ : ℝ → ℝ} {A L B : ℝ≥0}
    (h₀ : ∀ x ∈ I, HasDerivWithinAt s₀ (d₀ x) I x)
    (h₁ : ∀ x ∈ I, HasDerivWithinAt s₁ (d₁ x) I x)
    (hc₀ : ContinuousOn d₀ I) (hc₁ : ContinuousOn d₁ I)
    (hrow : ∀ x ∈ I, ContinuousOn (J x) I)
    (hA : ∀ x ∈ I, ∀ v ∈ I, |J x v| ≤ (A : ℝ))
    (hL : ∀ v ∈ I, LipschitzOnWith L (fun x => J x v) I)
    (hd : ∀ x ∈ I, ∀ v ∈ I, v ≠ x → HasDerivWithinAt
      (fun y => J y v) (dJ x v) I x)
    (hm : ∀ x ∈ I, AEStronglyMeasurable (dJ x) rowMeasure)
    (hB : ∀ x ∈ I, ∀ v ∈ I, v ≠ x → |dJ x v| ≤ (B : ℝ))
    (hcd : ∀ x ∈ I, ∀ v ∈ I, v ≠ x → ContinuousWithinAt (fun y => dJ y v) I x) :
    ∃ b, ContinuousOn b I ∧ ∀ x ∈ I, HasDerivWithinAt (anchorBeta J s₀ s₁) (b x) I x := by
  let D (x v : ℝ) := dJ x v * |x - v| + J x v * (SignType.sign (x - v) : ℝ)
  have habs {x v : ℝ} (hx : x ∈ I) (hv : v ∈ I) : |x - v| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx.1, hv.2], by linarith [hx.2, hv.1]⟩
  have hDc : ContinuousOn (fun x => ∫ v, D x v ∂rowMeasure) I := by
    refine continuousOn_row_integral (M := (B : ℝ) + A) ?_ ?_ ?_
    · intro x hx
      exact ((hm x hx).mul (continuous_const.sub continuous_id).abs.aestronglyMeasurable).add
        ((hrow x hx).integrableOn_Icc.aestronglyMeasurable.mul
          (measurable_distance_sign x).aestronglyMeasurable)
    · intro x hx
      filter_upwards [ae_mem_interval, ae_off_diagonal x] with v hv hne
      dsimp only [D]
      rw [Real.norm_eq_abs]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_abs]
      exact add_le_add ((mul_le_mul (hB x hx v hv hne) (habs hx hv) (abs_nonneg _)
        B.coe_nonneg).trans_eq (mul_one _))
        ((mul_le_mul (hA x hx v hv) (abs_sign_le_one (x - v)) (abs_nonneg _)
          A.coe_nonneg).trans_eq (mul_one _))
    · intro x hx
      filter_upwards [ae_mem_interval, ae_off_diagonal x] with v hv hne
      exact ((hcd x hx v hv hne).mul
        (continuous_id.sub continuous_const).abs.continuousWithinAt).add
        (((hL v hv).continuousOn x hx).mul (continuousAt_distance_sign hne.symm).continuousWithinAt)
  have hDd x (hx : x ∈ I) : HasDerivWithinAt
      (fun y => ∫ v in I, J y v * |y - v|) (∫ v, D x v ∂rowMeasure) I x := by
    refine hasDerivWithinAt_row_integral (L := L + A) hx
      (fun y hy => distRow_integrableOn hy (hrow y hy).integrableOn_Icc) ?_ ?_
    · filter_upwards [ae_mem_interval] with v hv
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      have hJ := (hL v hv).dist_le_mul y hy z hz
      rw [Real.dist_eq, Real.dist_eq] at hJ
      have hdif : abs (|y - v| - |z - v|) ≤ |y - z| := by
        simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (y - v) (z - v)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_add]
      have hid : J y v * |y - v| - J z v * |z - v| =
          (J y v - J z v) * |y - v| + J z v * (|y - v| - |z - v|) := by ring
      rw [hid]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_abs]
      calc
        _ ≤ (↑L * |y - z|) * 1 + (A : ℝ) * |y - z| :=
          add_le_add (mul_le_mul hJ (habs hy hv) (abs_nonneg _) (by positivity))
            (mul_le_mul (hA z hz v hv) hdif (abs_nonneg _) A.coe_nonneg)
        _ = _ := by ring
    · filter_upwards [ae_mem_interval, ae_off_diagonal x] with v hv hne
      exact (hd x hx v hv hne).mul (hasDerivAt_distance hne.symm).hasDerivWithinAt
  have hs₀ : ContinuousOn s₀ I := fun x hx => (h₀ x hx).continuousWithinAt
  have hs₁ : ContinuousOn s₁ I := fun x hx => (h₁ x hx).continuousWithinAt
  refine ⟨fun x => (s₀ x + x * d₀ x) + (-s₁ x + (1 - x) * d₁ x) +
    ∫ v, D x v ∂rowMeasure, ?_, ?_⟩
  · exact ((hs₀.add (continuousOn_id.mul hc₀)).add
      (hs₁.neg.add ((continuousOn_const.sub continuousOn_id).mul hc₁))).add hDc
  · intro x hx
    have hdx := (hasDerivAt_id x).hasDerivWithinAt (s := I)
    have h := ((hdx.mul (h₀ x hx)).add
      (((hasDerivWithinAt_const x I (1 : ℝ)).sub hdx).mul (h₁ x hx))).add (hDd x hx)
    simpa only [anchorBeta, id_eq, one_mul, zero_sub, neg_one_mul, add_comm (x * d₀ x),
      add_comm ((1 - x) * d₁ x)] using h

#print axioms upperMass_as_intervalIntegral
#print axioms lowerMass_as_intervalIntegral
#print axioms rowMass_partition
#print axioms distRow_integrableOn
#print axioms tail_integrableOn
#print axioms pairRow_integral
#print axioms integral_tail
#print axioms anchorBeta_eq_B_add_excess
#print axioms anchorBeta_mem_Icc
#print axioms anchorOperator_zero_eq_infoOnProduct
#print axioms tail_product_interior
#print axioms tail_product_endpoint_limits
#print axioms unregularized_jump_integrableOn
#print axioms anchorOperator_zero_eq_infoOnProduct_of_lipschitz
#print axioms infoOn_q_eq_anchorBeta
#print axioms anchorBeta_C1

end GW.LEANANC
