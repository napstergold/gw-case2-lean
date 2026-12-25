import GW.LEANFULLB.FixedTruthConditionalSecondMoment
import GW.LEANFULLA.VisitDensity

/-! The conditional mean in S15.4. The positive and negative score
intensities balance before deleting partners within the cutoff. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal ProbabilityTheory Topology

namespace GW.LEANFULLB

open LEANMIX (Design)
open LEANFULLA (cellLaw)
open LEANQR (symmetricRow)
open LEANG1 (orderedTriangle)
open private precedingWindowWidth_le_cutoff from GW.LEANFULLB.FixedTruthRecordedBudgets

noncomputable section

private def partnerSide (upper : Bool) (x : ℝ) : Set ℝ :=
  if upper then Ioo 0 x else Ioo x 1

private def partnerGap (upper : Bool) (x v : ℝ) : ℝ :=
  if upper then x-v else v-x

private def retainedPartners (upper : Bool) (x D : ℝ) : Set ℝ :=
  partnerSide upper x ∩ {v | D < partnerGap upper x v}

private theorem measurableSet_partnerSide (upper : Bool) (x : ℝ) :
    MeasurableSet (partnerSide upper x) := by
  cases upper <;> exact measurableSet_Ioo

private theorem measurableSet_retainedPartners (upper : Bool) (x D : ℝ) :
    MeasurableSet (retainedPartners upper x D) := by
  apply (measurableSet_partnerSide upper x).inter
  cases upper
  · exact measurableSet_lt measurable_const (measurable_id.sub measurable_const)
  · exact measurableSet_lt measurable_const (measurable_const.sub measurable_id)

open private orderedPair_mem symmetricRow_continuousOn from GW.LEANFULLA.VisitDensity

private theorem symmetricRow_integrableOn {J : ℝ × ℝ → ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1)) {x : ℝ} (hx : x ∈ Icc 0 1)
    (upper : Bool) : IntegrableOn (symmetricRow J x) (partnerSide upper x) := by
  refine ((symmetricRow_continuousOn hJ hx).integrableOn_compact isCompact_Icc).mono_set ?_
  intro v hv
  cases upper
  · exact ⟨hx.1.trans hv.1.le, hv.2.le⟩
  · exact ⟨hv.1.le, hv.2.le.trans hx.2⟩

private theorem symmetricRow_nonneg_on_side {J : ℝ × ℝ → ℝ}
    (hJ : ∀ p ∈ closedTriangle 0 1, 0 ≤ J p) {x : ℝ}
    (hx : x ∈ Icc 0 1) {upper : Bool} {v : ℝ} (hv : v ∈ partnerSide upper x) :
    0 ≤ symmetricRow J x v := by
  apply hJ _ (orderedPair_mem hx ?_)
  cases upper
  · exact ⟨hx.1.trans hv.1.le, hv.2.le⟩
  · exact ⟨hv.1.le, hv.2.le.trans hx.2⟩

private theorem partnerSide_mass {J : ℝ × ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Icc 0 1) (upper : Bool) :
    (∫ v in partnerSide upper x, symmetricRow J x v) =
      if upper then LEANANC.lowerMass (symmetricRow J) x
        else LEANANC.upperMass (symmetricRow J) x := by
  cases upper
  · simp only [partnerSide, Bool.false_eq_true, if_false, LEANANC.upperMass_as_intervalIntegral _ hx,
      intervalIntegral.integral_of_le hx.2]
    exact integral_Ioc_eq_integral_Ioo.symm
  · simp only [partnerSide, if_true, LEANANC.lowerMass_as_intervalIntegral _ hx,
      intervalIntegral.integral_of_le hx.1]
    exact integral_Ioc_eq_integral_Ioo.symm

private theorem retainedPartners_loss {f : ℝ → ℝ} {x D M : ℝ} (upper : Bool)
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hf : IntegrableOn f (partnerSide upper x))
    (h0 : ∀ v ∈ partnerSide upper x, 0 ≤ f v)
    (hM' : ∀ v ∈ partnerSide upper x, partnerGap upper x v ≤ D → f v ≤ M) :
    0 ≤ (∫ v in partnerSide upper x, f v) - (∫ v in retainedPartners upper x D, f v) ∧
    (∫ v in partnerSide upper x, f v) - (∫ v in retainedPartners upper x D, f v) ≤ M*D := by
  let S := partnerSide upper x
  let R := retainedPartners upper x D
  let I := if upper then Icc (x-D) x else Icc x (x+D)
  have hR := measurableSet_retainedPartners upper x D
  have hS := measurableSet_partnerSide upper x
  have hsub : R ⊆ S := inter_subset_left
  have hd := hS.diff hR
  have hdiff : S \ R ⊆ I := by
    rintro v ⟨hv,hvr⟩
    have hgap : partnerGap upper x v ≤ D := le_of_not_gt (fun hg => hvr ⟨hv,hg⟩)
    cases upper
    · exact ⟨hv.1.le, by change v-x ≤ D at hgap; linarith⟩
    · exact ⟨by change x-v ≤ D at hgap; linarith, hv.2.le⟩
  have hI : volume I = ENNReal.ofReal D := by
    cases upper <;> simp [I, Real.volume_Icc]
  have hi := integral_add_compl (μ := volume.restrict S) hR hf
  rw [Measure.restrict_restrict hR, inter_eq_left.mpr hsub,
    Measure.restrict_restrict hR.compl, inter_comm Rᶜ S] at hi
  change (∫ v in R, f v) + (∫ v in S \ R, f v) = (∫ v in S, f v) at hi
  rw [← hi, add_sub_cancel_left]
  refine ⟨setIntegral_nonneg hd (fun v hv => h0 v hv.1),?_⟩
  have hIfin : volume I ≠ ∞ := by rw [hI]; exact ENNReal.ofReal_ne_top
  have hreal : (volume (S \ R)).toReal ≤ D := by
    simpa only [hI, ENNReal.toReal_ofReal hD] using
      ENNReal.toReal_mono hIfin (measure_mono hdiff)
  calc
    _ ≤ ∫ _ in S \ R, M := setIntegral_mono_on (hf.mono_set diff_subset)
      (integrableOn_const.mpr (Or.inr ((measure_mono hdiff).trans_lt (hI ▸ ENNReal.ofReal_lt_top)))) hd
      (fun v hv => hM' v hv.1 (le_of_not_gt (fun hg => hv.2 ⟨hv.1,hg⟩)))
    _ = (volume (S \ R)).toReal * M := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def]
    _ ≤ D * M := mul_le_mul_of_nonneg_right hreal hM
    _ = _ := mul_comm _ _

private def scorePart (positive : Bool) (z : ℝ) : ℝ :=
  max (if positive then z else -z) 0

private theorem measurable_scorePart (positive : Bool) : Measurable (scorePart positive) := by
  cases positive
  · exact measurable_id.neg.max measurable_const
  · exact measurable_id.max measurable_const

private theorem scorePart_nonneg (positive : Bool) (z : ℝ) :
    0 ≤ scorePart positive z := le_max_right _ _

@[simp] private theorem scorePart_zero (positive : Bool) : scorePart positive 0 = 0 := by
  cases positive <;> simp [scorePart]

private theorem scorePart_le_abs (positive : Bool) (z : ℝ) :
    scorePart positive z ≤ |z| := by
  cases positive
  · exact max_le (neg_le_abs _) (abs_nonneg _)
  · exact max_le (le_abs_self _) (abs_nonneg _)

private theorem scorePart_reciprocal (positive upper : Bool) {d : ℝ} (hd : 0 < d) :
    scorePart positive ((if upper then 1 else -1)/d) =
      if positive = upper then 1/d else 0 := by
  have hpos : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  cases positive <;> cases upper <;>
    simp [scorePart, div_eq_mul_inv, max_eq_left hpos, max_eq_right (neg_nonpos.mpr hpos)]

private theorem density_mul_reciprocal (s : ℝ) {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal (s*d) * ENNReal.ofReal (1/d) = ENNReal.ofReal s := by
  rw [← ENNReal.ofReal_mul' (one_div_nonneg.mpr hd.le)]
  congr 1
  field_simp [hd.ne']

private theorem tail_first_part {s : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo 0 1)
    (positive right : Bool) :
    fixedTruthScoreTailDensity s right x *
        ENNReal.ofReal (scorePart positive
          ((if right then -1 else 1)/(if right then 1-x else x))) =
      if positive = !right then ENNReal.ofReal (s x) else 0 := by
  have hp : 0 < 1-x := sub_pos.mpr hx.2
  have hl : scorePart positive (1/x) = if positive = true then 1/x else 0 :=
    scorePart_reciprocal positive true hx.1
  have hr : scorePart positive (-1/(1-x)) = if positive = false then 1/(1-x) else 0 :=
    scorePart_reciprocal positive false hp
  cases right
  · simp only [fixedTruthScoreTailDensity, indicator_of_mem hx, Bool.false_eq_true, if_false, hl, Bool.not_false]
    split_ifs <;> simp only [density_mul_reciprocal _ hx.1, ENNReal.ofReal_zero, mul_zero]
  · simp only [fixedTruthScoreTailDensity, indicator_of_mem hx, if_true, hr, Bool.not_true]
    split_ifs <;> simp only [density_mul_reciprocal _ hp, ENNReal.ofReal_zero, mul_zero]

private theorem middle_first_part_pair {J : ℝ × ℝ → ℝ} {W : Set ℝ} {D : ℝ}
    (positive upper : Bool) (p : ℝ × ℝ) :
    fixedTruthMiddleDensity J p * fixedTruthMiddleTest W D
      (fun z => ENNReal.ofReal (scorePart positive z)) upper p =
      if positive = upper ∧ p ∈ orderedTriangle 0 1 ∧
          (if upper then p.1 else p.2) ∉ W ∧ D < p.2-p.1 then ENNReal.ofReal (J p) else 0 := by
  by_cases hp : p ∈ orderedTriangle (0 : ℝ) 1
  · have hg : 0 < p.2-p.1 := sub_pos.mpr hp.2.2
    by_cases hv : (if upper then p.1 else p.2) ∈ W
    · simp [fixedTruthMiddleTest, hv]
    by_cases hD : D < p.2-p.1
    · rw [fixedTruthMiddleDensity, indicator_of_mem hp, fixedTruthMiddleTest,
        if_neg hv, if_pos hD, scorePart_reciprocal positive upper hg]
      by_cases hs : positive = upper
      · rw [if_pos hs, if_pos ⟨hs,hp,hv,hD⟩, density_mul_reciprocal _ hg]
      · simp [hs]
    · simp [fixedTruthMiddleTest, hv, hD]
  · simp [fixedTruthMiddleDensity, hp]

private theorem middle_first_part {J : ℝ × ℝ → ℝ} {W : Set ℝ} {D x : ℝ}
    (hx : x ∈ Ioo 0 1) (hWD : ∀ v ∈ W, |v-x| ≤ D) (positive upper : Bool) (v : ℝ) :
    let p := if upper then (v,x) else (x,v)
    fixedTruthMiddleDensity J p * fixedTruthMiddleTest W D
      (fun z => ENNReal.ofReal (scorePart positive z)) upper p =
      if positive = upper then
        (retainedPartners upper x D).indicator (fun v => ENNReal.ofReal (symmetricRow J x v)) v
      else 0 := by
  have hlo : (v,x) ∈ orderedTriangle (0 : ℝ) 1 ↔ v ∈ Ioo 0 x := by
    constructor
    · exact fun h => ⟨h.1.1,h.2.2⟩
    · exact fun h => ⟨⟨h.1,h.2.trans hx.2⟩,hx,h.2⟩
  have hup : (x,v) ∈ orderedTriangle (0 : ℝ) 1 ↔ v ∈ Ioo x 1 := by
    constructor
    · exact fun h => ⟨h.2.2,h.2.1.2⟩
    · exact fun h => ⟨hx,⟨hx.1.trans h.1,h.2⟩,h.1⟩
  have hl (hg : D < x-v) : v ∉ W := fun hv =>
    (not_lt_of_ge ((le_abs_self (x-v)).trans
      (show |x-v| ≤ D by rw [abs_sub_comm]; exact hWD v hv))) hg
  have hr (hg : D < v-x) : v ∉ W := fun hv =>
    (not_lt_of_ge ((le_abs_self _).trans (hWD v hv))) hg
  dsimp only
  rw [middle_first_part_pair]
  cases upper
  · by_cases h : v ∈ Ioo x 1
    · by_cases hD : D < v-x <;>
        simp [hup, h, hD, hr, retainedPartners, partnerSide, partnerGap, indicator_apply,
          symmetricRow, min_eq_left h.1.le, max_eq_right h.1.le]
    · simp [hup, h, retainedPartners, partnerSide, partnerGap, indicator_apply]
  · by_cases h : v ∈ Ioo 0 x
    · by_cases hD : D < x-v <;>
        simp [hlo, h, hD, hl, retainedPartners, partnerSide, partnerGap, indicator_apply,
          symmetricRow, min_eq_right h.2.le, max_eq_left h.2.le]
    · simp [hlo, h, retainedPartners, partnerSide, partnerGap, indicator_apply]

private def retainedFirstMass (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ)
    (positive : Bool) (x D : ℝ) : ℝ :=
  (if positive then s₀ x else s₁ x) +
    ∫ v in retainedPartners positive x D, symmetricRow J x v

private theorem first_part_density {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {W : Set ℝ} {D x : ℝ}
    (hx : x ∈ W) (hx₀ : x ∈ Ioo 0 1) (hWD : ∀ v ∈ W, |v-x| ≤ D) (positive : Bool) :
    fixedTruthRecordDensity s₀ s₁ J W D (fun z => ENNReal.ofReal (scorePart positive z)) x =
      ENNReal.ofReal (retainedFirstMass s₀ s₁ J positive x D) ∧
    0 ≤ retainedFirstMass s₀ s₁ J positive x D := by
  have hxc := Ioo_subset_Icc_self hx₀
  let R := retainedPartners positive x D
  let f := symmetricRow J x
  have hR := measurableSet_retainedPartners positive x D
  have hi : IntegrableOn f R := (symmetricRow_integrableOn hμ.2.2.2.2.2.1.continuousOn
    hxc positive).mono_set inter_subset_left
  have hn : 0 ≤ᵐ[volume.restrict R] f := (ae_restrict_mem hR).mono fun v hv =>
    symmetricRow_nonneg_on_side hμ.2.2.2.2.2.2.1 hxc hv.1
  have hInt : (∫⁻ v, R.indicator (fun v => ENNReal.ofReal (f v)) v) =
      ENNReal.ofReal (∫ v in R, f v) := by
    rw [lintegral_indicator hR, ofReal_integral_eq_lintegral_ofReal hi hn]
  have hnn := integral_nonneg_of_ae hn
  have h₀ := hμ.2.2.2.1 x hxc
  have h₁ := hμ.2.2.2.2.1 x hxc
  have hplus := tail_first_part (s := s₀) hx₀ positive false
  have hminus := tail_first_part (s := s₁) hx₀ positive true
  change fixedTruthScoreTailDensity s₀ false x * ENNReal.ofReal (scorePart positive (1/x)) = _ at hplus
  change fixedTruthScoreTailDensity s₁ true x * ENNReal.ofReal (scorePart positive (-1/(1-x))) = _ at hminus
  rw [fixedTruthRecordDensity, indicator_of_mem hx, hplus, hminus]
  simp_rw [show ∀ v, fixedTruthMiddleDensity J (x,v) * fixedTruthMiddleTest W D
    (fun z => ENNReal.ofReal (scorePart positive z)) false (x,v) = _ from middle_first_part hx₀ hWD positive false]
  simp_rw [show ∀ v, fixedTruthMiddleDensity J (v,x) * fixedTruthMiddleTest W D
    (fun z => ENNReal.ofReal (scorePart positive z)) true (v,x) = _ from middle_first_part hx₀ hWD positive true]
  cases positive
  · simpa [retainedFirstMass, ← ENNReal.ofReal_add hnn h₁, add_comm _ (s₁ x), R, f]
      using And.intro (congrArg (fun t => t + ENNReal.ofReal (s₁ x)) hInt) (add_nonneg h₁ hnn)
  · simpa [retainedFirstMass, ← ENNReal.ofReal_add h₀ hnn, R, f]
      using And.intro (congrArg (fun t => ENNReal.ofReal (s₀ x) + t) hInt) (add_nonneg h₀ hnn)

private theorem retained_first_mass_difference {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {w D K y x : ℝ}
    (hx : x ∈ Icc 0 1) (hxy : |x-y| ≤ w) (hw : 0 ≤ w) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hJ : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1))) :
    |retainedFirstMass s₀ s₁ J true x D - retainedFirstMass s₀ s₁ J false x D| ≤
      K*(w+D)*D := by
  have hcont := hμ.2.2.2.2.2.1.continuousOn
  have hJ₀ := hμ.2.2.2.2.2.2.1
  have hbal := (LEANFULLA.mixed_visit_density μ hμ.2.2.2.2.2.2.2.1 hμ.2.2.2.2.2.2.2.2.1
    hμ.2.2.2.2.2.2.2.2.2.1 hμ.2.1.continuousOn hμ.2.2.1.continuousOn hcont
    hμ.2.2.2.1 hμ.2.2.2.2.1 hJ₀).1 hx
  change s₀ x + LEANANC.lowerMass (symmetricRow J) x =
    s₁ x + LEANANC.upperMass (symmetricRow J) x at hbal
  have hloss (upper : Bool) := retainedPartners_loss upper hD
    (show 0 ≤ K*(w+D) by positivity) (symmetricRow_integrableOn hcont hx upper)
    (fun _ hv => symmetricRow_nonneg_on_side hJ₀ hx hv) (by
      intro v hv hg
      cases upper
      · have hv' : v ∈ Ioo x 1 := hv
        have hp : (x,v) ∈ closedTriangle 0 1 := ⟨hx,⟨hx.1.trans hv'.1.le,hv'.2.le⟩,hv'.1.le⟩
        simpa only [symmetricRow, min_eq_left hv'.1.le, max_eq_right hv'.1.le] using
          (hJ _ hp).1.trans (mul_le_mul_of_nonneg_left (add_le_add hxy hg) hK)
      · have hv' : v ∈ Ioo 0 x := hv
        have hp : (v,x) ∈ closedTriangle 0 1 := ⟨⟨hv'.1.le,hv'.2.le.trans hx.2⟩,hx,hv'.2.le⟩
        simpa only [symmetricRow, min_eq_right hv'.2.le, max_eq_left hv'.2.le] using
          (hJ _ hp).2.trans (mul_le_mul_of_nonneg_left (add_le_add hxy hg) hK))
  have hu := hloss true
  have hd := hloss false
  rw [partnerSide_mass hx true, if_pos rfl] at hu
  rw [partnerSide_mass hx false, if_neg Bool.false_ne_true] at hd
  simp only [retainedFirstMass, if_true, Bool.false_eq_true, if_false]
  exact abs_le.mpr ⟨by linarith [hu.2, hd.1], by linarith [hu.1, hd.2]⟩

/-- At the paper's window and cutoff the first moment of the conditional
score is bounded by a constant times the cube-root rate. -/
theorem eventual_fixed_truth_conditional_mean {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y+s₁ y) (hzero : J (y,y) = 0) :
    letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
      rw [cellLaw, LEANFULLA.withDensity_eq_occupied,
        LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      let W := Ioc (y-precedingWindowWidth n) y
      let D := precedingGapCutoff n
      let d := fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1)
      ∀ᵐ x ∂(volume.withDensity d),
        Integrable (fun z => z) (fixedTruthScoreKernel μ W D (.inl x)) ∧
        |∫ z, z ∂fixedTruthScoreKernel μ W D (.inl x)| ≤ C*cubeRate n := by
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, LEANFULLA.withDensity_eq_occupied,
      LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
  obtain ⟨r,hr,k,hk,hden⟩ := fixed_truth_record_density_lower hμ hy htail
  obtain ⟨K,hK,hJ⟩ := fixed_truth_diagonal_density hμ.2.2.2.2.2.1 (Ioo_subset_Icc_self hy) hzero
  obtain ⟨_, _, hsecond⟩ := eventual_fixed_truth_conditional_second_moment hμ hy htail hzero
  have hw : Tendsto precedingWindowWidth atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11/18)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨2*K/k+1, by positivity,?_⟩
  filter_upwards [hw.eventually_le_const (lt_min hr (half_pos hy.1)),
    eventually_ge_atTop (1 : ℕ), hsecond] with n hw hn hsecond
  let w := precedingWindowWidth n
  let W := Ioc (y-w) y
  let D := precedingGapCutoff n
  let d := fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1)
  let Q := fun x => fixedTruthScoreKernel μ W D (.inl x)
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hw₀ : 0 ≤ w := by unfold w precedingWindowWidth; positivity
  have hD : 0 < D := Real.rpow_pos_of_pos hnr _
  have hwD : w ≤ D := precedingWindowWidth_le_cutoff hn
  have hW : MeasurableSet W := measurableSet_Ioc
  have he (positive : Bool) := (withDensity_absolutelyContinuous volume d).ae_le
    (fixed_truth_conditional_lintegral_density hμ hW D
      (measurable_scorePart positive).ennreal_ofReal)
  change ∀ᵐ x ∂(volume.withDensity d), Integrable (fun z => z) (Q x) ∧
    |∫ z, z ∂Q x| ≤ (2*K/k+1)*cubeRate n
  filter_upwards [fixed_truth_record_density_ae_pos_finite hμ hW D, hsecond, he true, he false]
    with x hrec hs hplus hminus
  obtain ⟨hx,h0,htop⟩ := hrec
  have hx' : x ∈ Ioc (y-w) y := hx
  have hxu : x ∈ Ioo 0 1 := ⟨by linarith [hx'.1, hw.trans (min_le_right r (y/2)), hy.1],
    hx'.2.trans_lt hy.2⟩
  have hxl : x ∈ Icc (y-r) (y+r) :=
    ⟨by linarith [hx'.1, hw.trans (min_le_left r (y/2))], by linarith [hx'.2]⟩
  have hxy : |x-y| ≤ w := abs_le.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hWD (v : ℝ) (hv : v ∈ W) : |v-x| ≤ D := by
    have hv' : v ∈ Ioc (y-w) y := hv
    exact (abs_le.mpr ⟨by linarith [hx'.2, hv'.1], by linarith [hx'.1, hv'.2]⟩).trans hwD
  have hdk := hden W D x hx hxl
  have hdk' : k ≤ (d x).toReal := by
    simpa only [ENNReal.toReal_ofReal hk.le] using ENNReal.toReal_mono htop hdk
  have hId : Integrable (fun z => z) (Q x) := by
    apply ((integrable_const (1 : ℝ)).add hs.1).mono' measurable_id.aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    change |z| ≤ 1 + z^2
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]; nlinarith [sq_nonneg (z-1)]
    · rw [abs_of_nonpos hz]; nlinarith [sq_nonneg (z+1)]
  refine ⟨hId,?_⟩
  have hi (positive : Bool) : Integrable (scorePart positive) (Q x) :=
    hId.mono (measurable_scorePart positive).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (scorePart_nonneg positive z)]
        exact scorePart_le_abs positive z)
  have hPart (positive : Bool) (h :
      d x * (∫⁻ z, ENNReal.ofReal (scorePart positive z) ∂Q x) =
        fixedTruthRecordDensity s₀ s₁ J W D (fun z => ENNReal.ofReal (scorePart positive z)) x) :
      (∫ z, scorePart positive z ∂Q x) = retainedFirstMass s₀ s₁ J positive x D / (d x).toReal := by
    obtain ⟨hMass,hMass₀⟩ := first_part_density hμ hx hxu hWD positive
    have hq := (ENNReal.eq_div_iff h0 htop).mpr (h.trans hMass)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (scorePart_nonneg positive))
      (hi positive).aestronglyMeasurable, hq, ENNReal.toReal_div, ENNReal.toReal_ofReal hMass₀]
  have hid : (fun z : ℝ => z) = (fun z => scorePart true z - scorePart false z) := by
    funext z
    change z = max z 0 - max (-z) 0
    rcases le_total 0 z with hz | hz
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), sub_zero]
    · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz), zero_sub, neg_neg]
  rw [hid, integral_sub (hi true) (hi false), hPart true hplus, hPart false hminus,
    ← sub_div, abs_div, abs_of_nonneg ENNReal.toReal_nonneg]
  have hmass := retained_first_mass_difference hμ (Ioo_subset_Icc_self hxu) hxy hw₀ hD.le hK hJ
  have hrate : D^2 = cubeRate n := by
    unfold D precedingGapCutoff cubeRate
    rw [pow_two, ← Real.rpow_add hnr]
    congr 1
    norm_num
  calc
    _ ≤ K*(w+D)*D/k :=
      (div_le_div_of_nonneg_right hmass ENNReal.toReal_nonneg).trans
        (div_le_div_of_nonneg_left (by positivity) hk hdk')
    _ ≤ 2*K/k*cubeRate n := by
      rw [← hrate]
      calc
        _ ≤ K*(D+D)*D/k := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add_right hwD _) hK) hD.le) hk.le
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by rw [← hrate]; positivity)

#print axioms eventual_fixed_truth_conditional_mean

end
end GW.LEANFULLB
