import GW.LEANFULLB.FixedTruthConditionalScore
import GW.LEANFULLB.MarkedLaw
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! The density of the coordinate record, with a test function of the
truncated score inserted. Both orientations retain the mass of short
gaps as score zero. A partner in the window removes the record itself. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace GW.LEANFULLB

open LEANMIX (Cell Design cellMass)
open LEANFULLA (cellLaw withDensity_eq_occupied)
open LEANG1 (orderedTriangle)

noncomputable section

private abbrev U := Ioo (0 : ℝ) 1
private abbrev T := orderedTriangle (0 : ℝ) 1

private theorem measurableSet_orderedUnit : MeasurableSet T :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))

private theorem orderedUnit_subset_closed : T ⊆ closedTriangle 0 1 :=
  fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩

def fixedTruthScoreTailDensity (s : ℝ → ℝ) (right : Bool) (x : ℝ) : ℝ≥0∞ :=
  U.indicator (fun x => ENNReal.ofReal (s x * if right then 1-x else x)) x

def fixedTruthMiddleDensity (J : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  T.indicator (fun p => ENNReal.ofReal (J p * (p.2-p.1))) p

def fixedTruthMiddleTest (W : Set ℝ) (D : ℝ) (g : ℝ → ℝ≥0∞)
    (upper : Bool) (p : ℝ × ℝ) : ℝ≥0∞ := by
  classical
  exact if (if upper then p.1 else p.2) ∈ W then 0
    else g (if D < p.2-p.1 then (if upper then 1 else -1)/(p.2-p.1) else 0)

def fixedTruthRecordDensity (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ)
    (W : Set ℝ) (D : ℝ) (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  W.indicator (fun x =>
    fixedTruthScoreTailDensity s₀ false x * g (1/x) +
    (∫⁻ v, fixedTruthMiddleDensity J (x,v) * fixedTruthMiddleTest W D g false (x,v)) +
    (∫⁻ v, fixedTruthMiddleDensity J (v,x) * fixedTruthMiddleTest W D g true (v,x)) +
    fixedTruthScoreTailDensity s₁ true x * g (-1/(1-x))) x

theorem measurable_fixedTruthScoreTailDensity {s : ℝ → ℝ}
    (hs : ContinuousOn s (Icc 0 1)) (right : Bool) :
    Measurable (fixedTruthScoreTailDensity s right) := by
  classical
  have hfactor : Continuous (fun x : ℝ => if right then 1-x else x) := by
    cases right
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  have hm : Measurable (U.indicator (fun x => s x * if right then 1-x else x)) := by
    rw [← piecewise_eq_indicator]
    exact ((hs.mono Ioo_subset_Icc_self).mul hfactor.continuousOn).measurable_piecewise
      continuousOn_const measurableSet_Ioo
  convert hm.ennreal_ofReal using 1
  funext x
  by_cases hx : x ∈ U <;> simp [fixedTruthScoreTailDensity, hx]

theorem measurable_fixedTruthMiddleDensity {J : ℝ × ℝ → ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1)) : Measurable (fixedTruthMiddleDensity J) := by
  classical
  have hm : Measurable (T.indicator (fun p => J p * (p.2-p.1))) := by
    rw [← piecewise_eq_indicator]
    exact ((hJ.mono orderedUnit_subset_closed).mul
      (continuous_snd.sub continuous_fst).continuousOn).measurable_piecewise
        continuousOn_const measurableSet_orderedUnit
  convert hm.ennreal_ofReal using 1
  funext p
  by_cases hp : p ∈ T <;> simp [fixedTruthMiddleDensity, hp]

theorem measurable_fixedTruthMiddleTest {W : Set ℝ} (hW : MeasurableSet W) (D : ℝ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (upper : Bool) :
    Measurable (fixedTruthMiddleTest W D g upper) := by
  classical
  have hd : Measurable (fun p : ℝ × ℝ => p.2-p.1) := measurable_snd.sub measurable_fst
  have hm (k : ℝ) : Measurable (fun p : ℝ × ℝ =>
      g (if D < p.2-p.1 then k/(p.2-p.1) else 0)) :=
    hg.comp ((measurable_const.div hd).ite (measurableSet_lt measurable_const hd) measurable_const)
  cases upper
  · exact measurable_const.ite (measurable_snd hW) (hm (-1))
  · exact measurable_const.ite (measurable_fst hW) (hm 1)

theorem measurable_fixedTruthRecordDensity {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (h₀ : ContinuousOn s₀ (Icc 0 1)) (h₁ : ContinuousOn s₁ (Icc 0 1))
    (hJ : ContinuousOn J (closedTriangle 0 1)) {W : Set ℝ} (hW : MeasurableSet W)
    (D : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fixedTruthRecordDensity s₀ s₁ J W D g) := by
  have hm (upper : Bool) := (measurable_fixedTruthMiddleDensity hJ).mul
    (measurable_fixedTruthMiddleTest hW D hg upper)
  unfold fixedTruthRecordDensity
  exact (((((measurable_fixedTruthScoreTailDensity h₀ false).mul
    (hg.comp (measurable_const.div measurable_id))).add
    ((hm false).lintegral_prod_right' (ν := volume))).add
    ((hm true).lintegral_prod_left' (μ := volume))).add
    ((measurable_fixedTruthScoreTailDensity h₁ true).mul
      (hg.comp (measurable_const.div (measurable_const.sub measurable_id))))).indicator hW

private def coordinateTest (h : ℝ → ℝ≥0∞) : ℝ ⊕ Unit → ℝ≥0∞ :=
  Sum.elim h (fun _ => 0)

private theorem measurable_coordinateTest {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (coordinateTest h) := hh.sumElim measurable_const

private theorem recordTest_cellLaw {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {W : Set ℝ} (hW : MeasurableSet W) (D : ℝ)
    {g h : ℝ → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ c, coordinateTest h (fixedTruthRecord W c) * g (fixedTruthRecordedScore W D c)
      ∂cellLaw μ) =
    ∫⁻ x, h x * fixedTruthRecordDensity s₀ s₁ J W D g x := by
  classical
  let k := W.indicator h
  let w₀ := fixedTruthScoreTailDensity s₀ false
  let w₁ := fixedTruthScoreTailDensity s₁ true
  let w := fixedTruthMiddleDensity J
  let m (upper : Bool) := fixedTruthMiddleTest W D g upper
  let f := fun c => coordinateTest h (fixedTruthRecord W c) * g (fixedTruthRecordedScore W D c)
  let l : ℝ → Cell := Sum.inl
  let r : ℝ → Cell := fun x => .inr (.inr x)
  let mid : ℝ × ℝ → Cell := fun p => .inr (.inl p)
  have hl : Measurable l := measurable_inl
  have hr : Measurable r := measurable_inr.comp measurable_inr
  have hmidM : Measurable mid := measurable_inr.comp measurable_inl
  have hf : Measurable f := ((measurable_coordinateTest hh).comp
    (measurable_fixedTruthRecord hW)).mul (hg.comp (measurable_fixedTruthRecordedScore hW D))
  have hk : Measurable k := hh.indicator hW
  have hw₀ : Measurable w₀ := measurable_fixedTruthScoreTailDensity hμ.2.1.continuousOn false
  have hw₁ : Measurable w₁ := measurable_fixedTruthScoreTailDensity hμ.2.2.1.continuousOn true
  have hw : Measurable w := measurable_fixedTruthMiddleDensity hμ.2.2.2.2.2.1.continuousOn
  have hm (upper : Bool) : Measurable (m upper) := measurable_fixedTruthMiddleTest hW D hg upper
  have hd₀ : densityOn U (fun x => s₀ x*x) = volume.withDensity w₀ := by
    unfold densityOn w₀ fixedTruthScoreTailDensity
    rw [withDensity_indicator measurableSet_Ioo]
    rfl
  have hd₁ : densityOn U (fun x => s₁ x*(1-x)) = volume.withDensity w₁ := by
    unfold densityOn w₁ fixedTruthScoreTailDensity
    rw [withDensity_indicator measurableSet_Ioo]
    rfl
  have hd : (volume.restrict T).withDensity (fun p => ENNReal.ofReal (J p*(p.2-p.1))) =
      volume.withDensity w := (withDensity_indicator measurableSet_orderedUnit _).symm
  have hlaw : cellLaw μ = (volume.withDensity w₀).map l + (volume.withDensity w).map mid +
      (volume.withDensity w₁).map r := by
    rw [cellLaw, withDensity_eq_occupied, mixed_marked_law hμ, hd₀, hd, hd₁]
  have hleft (x : ℝ) : f (l x) = k x * g (1/x) := by
    by_cases hx : x ∈ W <;>
      simp [f, l, k, coordinateTest, fixedTruthRecord, fixedTruthRecordedScore,
        blockRowScore, blockDirection, cellSlope, cellMass, hx]
  have hright (x : ℝ) : f (r x) = k x * g (-1/(1-x)) := by
    by_cases hx : x ∈ W <;>
      simp [f, r, k, coordinateTest, fixedTruthRecord, fixedTruthRecordedScore,
        blockRowScore, blockDirection, cellSlope, cellMass, hx]
  have hmid (p : ℝ × ℝ) : f (mid p) = k p.1 * m false p + k p.2 * m true p := by
    obtain ⟨t,u⟩ := p
    by_cases ht : t ∈ W <;> by_cases hu : u ∈ W <;> by_cases hg' : D < u-t <;>
      simp [f, mid, k, m, coordinateTest, fixedTruthRecord, fixedTruthRecordedScore,
        fixedTruthMiddleTest, blockRowScore, blockDirection, cellSlope, cellMass, ht, hu, hg']
  let A : ℝ × ℝ → ℝ≥0∞ := fun p => w p * m false p
  let B : ℝ × ℝ → ℝ≥0∞ := fun p => w p * m true p
  have hA : Measurable A := hw.mul (hm false)
  have hB : Measurable B := hw.mul (hm true)
  have hsplit (p : ℝ × ℝ) : w p * f (mid p) = k p.1 * A p + k p.2 * B p := by
    rw [hmid, mul_add]
    congr 1 <;> simp only [A, B] <;> ac_rfl
  have hmul (x : ℝ) : h x * fixedTruthRecordDensity s₀ s₁ J W D g x =
      k x * (w₀ x * g (1/x)) + k x * (∫⁻ v, A (x,v)) +
      k x * (∫⁻ v, B (v,x)) + k x * (w₁ x * g (-1/(1-x))) := by
    by_cases hx : x ∈ W <;> simp [fixedTruthRecordDensity, k, hx, A, B, w, m, w₀, w₁, mul_add]
  change (∫⁻ c, f c ∂cellLaw μ) = _
  rw [hlaw, lintegral_add_measure, lintegral_add_measure,
    lintegral_map hf hr, lintegral_map hf hmidM, lintegral_map hf hl,
    lintegral_withDensity_eq_lintegral_mul volume (g := fun x => f (l x)) hw₀ (hf.comp hl),
    lintegral_withDensity_eq_lintegral_mul volume (g := fun x => f (mid x)) hw (hf.comp hmidM),
    lintegral_withDensity_eq_lintegral_mul volume (g := fun x => f (r x)) hw₁ (hf.comp hr)]
  simp only [Pi.mul_apply, hleft, hright, hsplit, hmul]
  have hAf : Measurable (fun p : ℝ × ℝ => k p.1 * A p) := (hk.comp measurable_fst).mul hA
  have hBf : Measurable (fun p : ℝ × ℝ => k p.2 * B p) := (hk.comp measurable_snd).mul hB
  rw [Measure.volume_eq_prod, lintegral_add_left hAf,
    lintegral_prod _ hAf.aemeasurable, lintegral_prod_symm _ hBf.aemeasurable]
  have hAs (x : ℝ) : Measurable (fun v => A (x,v)) :=
    hA.comp (measurable_const.prodMk measurable_id)
  have hBs (x : ℝ) : Measurable (fun v => B (v,x)) :=
    hB.comp (measurable_id.prodMk measurable_const)
  simp_rw [lintegral_const_mul _ (hAs _), lintegral_const_mul _ (hBs _)]
  have hL : Measurable (fun x => k x * (w₀ x * g (1/x))) :=
    hk.mul (hw₀.mul (hg.comp (measurable_const.div measurable_id)))
  have hR : Measurable (fun x => k x * (w₁ x * g (-1/(1-x)))) :=
    hk.mul (hw₁.mul (hg.comp (measurable_const.div (measurable_const.sub measurable_id))))
  have hL' : (∫⁻ a, w₀ a * (k a * g (1/a))) = ∫⁻ a, k a * (w₀ a * g (1/a)) :=
    lintegral_congr (fun _ => mul_left_comm _ _ _)
  have hR' : (∫⁻ a, w₁ a * (k a * g (-1/(1-a)))) = ∫⁻ a, k a * (w₁ a * g (-1/(1-a))) :=
    lintegral_congr (fun _ => mul_left_comm _ _ _)
  have hIA : Measurable (fun x => ∫⁻ v, A (x,v)) := hA.lintegral_prod_right'
  rw [hL', hR', lintegral_add_right _ hR, lintegral_add_left (hL.add (hk.mul hIA)),
    lintegral_add_left hL]
  simp only [add_assoc]

/-- The real-valued part of the record has a density. The cemetery
atom is ignored by the test function on the sum type. -/
private theorem record_lintegral {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {W : Set ℝ} (hW : MeasurableSet W) (D : ℝ)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ x, coordinateTest h x ∂(cellLaw μ).map (fixedTruthRecord W)) =
      ∫⁻ x, h x * fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1) x := by
  rw [lintegral_map (measurable_coordinateTest hh) (measurable_fixedTruthRecord hW)]
  simpa only [mul_one] using recordTest_cellLaw hμ hW D (g := fun _ => 1) measurable_const hh

/-- Restricting to real records removes the cemetery atom. The remaining
law is the image of the density on the real line. -/
theorem fixed_truth_record_law_real {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {W : Set ℝ} (hW : MeasurableSet W) (D : ℝ) :
    ((cellLaw μ).map (fixedTruthRecord W)).restrict (range Sum.inl) =
      (volume.withDensity (fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1))).map Sum.inl := by
  classical
  let P := (cellLaw μ).map (fixedTruthRecord W)
  let d := fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1)
  ext S hS
  let A := Sum.inl ⁻¹' S
  have hA : MeasurableSet A := measurable_inl hS
  let h := A.indicator (fun _ : ℝ => (1 : ℝ≥0∞))
  have hl := record_lintegral hμ hW D (h := h) (measurable_const.indicator hA)
  change (∫⁻ x, coordinateTest h x ∂P) = ∫⁻ x, h x * d x at hl
  have he : coordinateTest h = (S ∩ range Sum.inl).indicator (1 : (ℝ ⊕ Unit) → ℝ≥0∞) := by
    funext x
    cases x <;> simp [coordinateTest, h, A, indicator_apply]
  have he' : (fun x => h x * d x) = A.indicator d := by
    funext x
    by_cases hx : x ∈ A <;> simp [h, hx]
  rw [he, lintegral_indicator_one (hS.inter measurableSet_range_inl),
    he', lintegral_indicator hA] at hl
  exact (Measure.restrict_apply hS).trans (hl.trans
    ((Measure.map_apply measurable_inl hS).trans (withDensity_apply _ hA)).symm)

/-- The real-record density is positive and finite at almost every
real record. This makes normalization legitimate under the model law. -/
theorem fixed_truth_record_density_ae_pos_finite {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {W : Set ℝ} (hW : MeasurableSet W) (D : ℝ) :
    let d := fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1)
    ∀ᵐ x ∂(volume.withDensity d), x ∈ W ∧ d x ≠ 0 ∧ d x ≠ ∞ := by
  let d := fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1)
  let P := (cellLaw μ).map (fixedTruthRecord W)
  have hd : Measurable d := measurable_fixedTruthRecordDensity hμ.2.1.continuousOn
    hμ.2.2.1.continuousOn hμ.2.2.2.2.2.1.continuousOn hW D measurable_const
  have h := record_lintegral hμ hW D (h := fun _ => 1) measurable_const
  simp only [one_mul] at h
  have hfin : (∫⁻ x, d x) < ∞ := by
    rw [← h]
    calc
      _ ≤ ∫⁻ _ : ℝ ⊕ Unit, (1 : ℝ≥0∞) ∂P := lintegral_mono (fun x => by
        cases x <;> simp [coordinateTest])
      _ < ∞ := by simpa only [lintegral_one] using measure_lt_top P univ
  change ∀ᵐ x ∂volume.withDensity d, x ∈ W ∧ d x ≠ 0 ∧ d x ≠ ∞
  rw [ae_withDensity_iff hd]
  filter_upwards [ae_lt_top hd hfin.ne] with x ht hx
  refine ⟨?_, hx, ht.ne⟩
  by_contra hnot
  exact hx (indicator_of_not_mem hnot _)

/-- On the non-cemetery records, the record density times the
conditional expectation is the density with the score test inserted. -/
theorem fixed_truth_conditional_lintegral_density {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {W : Set ℝ} (hW : MeasurableSet W) (D : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (fun x : ℝ => fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1) x *
      (∫⁻ z, g z ∂fixedTruthScoreKernel μ W D (.inl x))) =ᵐ[volume]
        fixedTruthRecordDensity s₀ s₁ J W D g := by
  let κ := fixedTruthScoreKernel μ W D
  let P := (cellLaw μ).map (fixedTruthRecord W)
  let d := fixedTruthRecordDensity s₀ s₁ J W D
  have hd {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable (d g) :=
    measurable_fixedTruthRecordDensity hμ.2.1.continuousOn hμ.2.2.1.continuousOn
      hμ.2.2.2.2.2.1.continuousOn hW D hg
  have hk : Measurable (fun x => ∫⁻ z, g z ∂κ x) := hg.lintegral_kernel
  have hk₀ : Measurable (fun x => ∫⁻ z, g z ∂κ (.inl x)) := hk.comp measurable_inl
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((hd measurable_const).mul hk₀)
    (hd hg) (fun S hS _ => ?_)
  let h := S.indicator (fun _ : ℝ => (1 : ℝ≥0∞))
  have hh : Measurable h := measurable_const.indicator hS
  let q : (ℝ ⊕ Unit) × ℝ → ℝ≥0∞ := fun p => coordinateTest h p.1 * g p.2
  have hq : Measurable q := ((measurable_coordinateTest hh).comp measurable_fst).mul
    (hg.comp measurable_snd)
  have h₁ := recordTest_cellLaw hμ hW D hg hh
  have h₂ : (∫⁻ p, q p ∂(P ⊗ₘ κ)) = ∫⁻ x, h x * (∫⁻ z, g z ∂κ (.inl x)) * d (fun _ => 1) x := by
    rw [Measure.lintegral_compProd hq]
    simp_rw [show ∀ x, (∫⁻ b, q (x, b) ∂κ x) =
        coordinateTest (fun x => h x * (∫⁻ z, g z ∂κ (.inl x))) x by
      intro x
      cases x with
      | inl x =>
        change (∫⁻ z, h x * g z ∂κ (.inl x)) = _
        rw [lintegral_const_mul _ hg]
        rfl
      | inr x => simp [q, coordinateTest]]
    exact record_lintegral hμ hW D (hh.mul hk₀)
  have h₃ : (∫⁻ p, q p ∂(P ⊗ₘ κ)) = ∫⁻ x, h x * d g x := by
    rw [show P ⊗ₘ κ =
        (cellLaw μ).map (fun c => (fixedTruthRecord W c, fixedTruthRecordedScore W D c)) from
      fixed_truth_score_kernel_disintegrates μ hW D,
      lintegral_map hq ((measurable_fixedTruthRecord hW).prodMk
        (measurable_fixedTruthRecordedScore hW D))]
    exact h₁
  change (∫⁻ x in S, d (fun _ => 1) x * (∫⁻ z, g z ∂κ (.inl x))) = ∫⁻ x in S, d g x
  rw [← lintegral_indicator hS, ← lintegral_indicator hS]
  calc
    _ = ∫⁻ x, h x * (∫⁻ z, g z ∂κ (.inl x)) * d (fun _ => 1) x := by
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ S <;> simp [h, hx, mul_comm]
    _ = ∫⁻ x, h x * d g x := h₂.symm.trans h₃
    _ = _ := by
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ S <;> simp [h, hx]

#print axioms measurable_fixedTruthRecordDensity
#print axioms fixed_truth_record_law_real
#print axioms fixed_truth_record_density_ae_pos_finite
#print axioms fixed_truth_conditional_lintegral_density

end
end GW.LEANFULLB
