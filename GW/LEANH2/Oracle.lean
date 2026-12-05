import GW.LEANG1.Design
import GW.LEANG4.Score
import GW.LEANFCLT3.MarkedPrefix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! The retained true-exterior score for the two-visit experiment. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANH2

open LEANG1 LEANMIX

/-- A score in the half-open observation interval `(a,b]`. Both tails
are retained. A middle cell is retained when its other visit is beyond
the cutoff around `y`. The left branch is immaterial if the interval is
within the cutoff and the cutoff is strictly positive. -/
noncomputable def retained (y c r w a b : ℝ) (p : ℝ × ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then
    if p.1 ∈ Ioc a b then r / w else 0
  else if i = 1 then
    if p.1 ∈ Ioc a b ∧ y + c ≤ p.2 then r / (w - p.2)
    else if p.2 ∈ Ioc a b ∧ p.1 ≤ y - c then r / (w - p.1) else 0
  else
    if p.2 ∈ Ioc a b then r / (w - 1) else 0

theorem measurable_retained (y c r w a b : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × Fin 3 => retained y c r w a b p.1 p.2) := by
  have hl : Measurable (fun p : (ℝ × ℝ) × Fin 3 => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hu : Measurable (fun p : (ℝ × ℝ) × Fin 3 => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hmark (i : Fin 3) : MeasurableSet {p : (ℝ × ℝ) × Fin 3 | p.2 = i} :=
    measurableSet_eq_fun measurable_snd measurable_const
  exact (Measurable.ite (hmark 0)
    (measurable_const.ite (hl measurableSet_Ioc) measurable_const)
    (Measurable.ite (hmark 1)
      ((measurable_const.div (measurable_const.sub hu)).ite
        ((hl measurableSet_Ioc).inter (measurableSet_le measurable_const hu))
        (((measurable_const.div (measurable_const.sub hl)).ite
          ((hu measurableSet_Ioc).inter (measurableSet_le hl measurable_const))
          measurable_const)))
      (measurable_const.ite (hu measurableSet_Ioc) measurable_const)))

/-- Retained middle scores and both tail scores satisfy the reciprocal cutoff.
The conditions on zero and one ensure that the interior cutoff lies in the
quantile interval. -/
theorem retained_bound {y c r w a b : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y)
    (p : ℝ × ℝ) (i : Fin 3) : |retained y c r w a b p i| ≤ 2 * r / c := by
  have hzero : |(0 : ℝ)| ≤ 2 * r / c := by rw [abs_zero]; positivity
  have hscore (v : ℝ) (hv : c ≤ |v - y|) : |r / (w - v)| ≤ 2 * r / c :=
    LEANG4.scaled_score_le hr hc hv hw
  unfold retained
  split
  · split
    · have h := hscore 0 (le_abs.mpr (Or.inr (by linarith)))
      simpa using h
    · exact hzero
  · split
    · split
      · rename_i h
        exact hscore _ (le_abs.mpr (Or.inl (by linarith [h.2])))
      · split
        · rename_i h
          exact hscore _ (le_abs.mpr (Or.inr (by linarith [h.2])))
        · exact hzero
    · split
      · exact hscore 1 (le_abs.mpr (Or.inl h1))
      · exact hzero

/-- The left-anchored sample score sums scaled jumps in `(y-rR,y+rs]`.
It has a zero left anchor even before excluding visits at the boundary. -/
noncomputable def oracle {n : ℕ} (y c r w R : ℝ) (sample : Sample n) (s : ℝ) : ℝ :=
  ∑ i, retained y c r w (y - r * R) (y + r * s) (visitPair (sample i).1) (sample i).2

theorem measurable_oracle {n : ℕ} (y c r w R s : ℝ) :
    Measurable (fun sample : Sample n => oracle y c r w R sample s) := by
  exact Finset.measurable_sum _ fun i _ => (measurable_retained ..).comp
    ((visitPair_embedding.measurable.comp measurable_fst).prodMk measurable_snd)
    |>.comp (measurable_pi_apply i)

theorem oracle_left_anchor {n : ℕ} (y c r w R : ℝ) (sample : Sample n) :
    oracle y c r w R sample (-R) = 0 := by
  have h : y + r * -R = y - r * R := by ring
  simp [oracle, h, retained]

theorem oracle_bddBelow {n : ℕ} {y c r w R : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y) (sample : Sample n) :
    BddBelow (oracle y c r w R sample '' Icc (-R) R) := by
  refine ⟨∑ _ : Fin n, -(2 * r / c), ?_⟩
  rintro _ ⟨t, _, rfl⟩
  exact Finset.sum_le_sum fun i _ =>
    (abs_le.mp (retained_bound hr hc hw h0 h1 (visitPair (sample i).1) (sample i).2)).1

/-- An interior interval reads at most one coordinate from each visit
pair. The selected coordinate and weight work simultaneously for every
subinterval, including intervals with repeated endpoints. -/
theorem retained_single_mark {y c r w : ℝ} (p : ℝ × ℝ) (i : Fin 3) :
    ∃ t Y : ℝ, ∀ a b, y - c ≤ a → b < y + c →
      retained y c r w a b p i = LEANFCLT3.markedInterval t Y a b := by
  by_cases h0 : i = 0
  · exact ⟨p.1, r / w, fun a b _ _ => by simp [retained, LEANFCLT3.markedInterval, h0]⟩
  by_cases h1 : i = 1
  · by_cases hu : y + c ≤ p.2
    · refine ⟨p.1, r / (w - p.2), fun a b _ hb => ?_⟩
      have hn : p.2 ∉ Ioc a b := fun h => (not_le_of_gt (hb.trans_le hu)) h.2
      simp [retained, LEANFCLT3.markedInterval, h0, h1, hu, hn]
    · by_cases hl : p.1 ≤ y - c
      · exact ⟨p.2, r / (w - p.1), fun a b _ _ => by
          simp [retained, LEANFCLT3.markedInterval, h0, h1, hu, hl]⟩
      · exact ⟨p.1, 0, fun a b _ _ => by
          simp [retained, LEANFCLT3.markedInterval, h0, h1, hu, hl]⟩
  · exact ⟨p.2, r / (w - 1), fun a b _ _ => by
      simp [retained, LEANFCLT3.markedInterval, h0, h1]⟩

/-- Raw cross-products vanish for disjoint cells of the cutoff window. -/
theorem retained_disjoint_mul {y c r w a b d e : ℝ}
    (ha : y - c ≤ a) (hd : b ≤ d) (hab : a ≤ b) (hde : d ≤ e) (he : e < y + c)
    (p : ℝ × ℝ) (i : Fin 3) :
    retained y c r w a b p i * retained y c r w d e p i = 0 := by
  obtain ⟨t, Y, h⟩ := retained_single_mark (y := y) (c := c) (r := r) (w := w) p i
  rw [h a b ha (lt_of_le_of_lt (hd.trans hde) he), h d e (ha.trans (hab.trans hd)) he]
  exact LEANFCLT3.markedInterval_mul_eq_zero hd

/-- Differences of the left-anchored sample path are the interval sums
to which the finite trace and prefix-oscillation estimates apply. -/
theorem oracle_increment {n : ℕ} {y c r w R s t : ℝ} (sample : Sample n) (hr : 0 ≤ r)
    (hR : y - c ≤ y - r * R) (hs : -R ≤ s) (hst : s ≤ t) (ht : y + r * t < y + c) :
    oracle y c r w R sample t - oracle y c r w R sample s =
      ∑ i, retained y c r w (y + r * s) (y + r * t)
        (visitPair (sample i).1) (sample i).2 := by
  have hleft : y - r * R ≤ y + r * s := by nlinarith [mul_le_mul_of_nonneg_left hs hr]
  have hright : y + r * s ≤ y + r * t := by
    linarith [mul_le_mul_of_nonneg_left hst hr]
  unfold oracle
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨v, Y, h⟩ := retained_single_mark (y := y) (c := c) (r := r) (w := w)
    (visitPair (sample i).1) (sample i).2
  rw [h _ _ hR ht, h _ _ hR (hright.trans_lt ht), h _ _ (hR.trans hleft) ht]
  by_cases hv : v ≤ y + r * s
  · have hn : v ∉ Ioc (y + r * s) (y + r * t) := fun hx => (not_lt_of_ge hv) hx.1
    simp [LEANFCLT3.markedInterval, mem_Ioc, hv, hv.trans hright, hn, not_lt_of_ge hv]
  · have hl : y - r * R < v := hleft.trans_lt (lt_of_not_ge hv)
    simp [LEANFCLT3.markedInterval, mem_Ioc, hv, hl, lt_of_not_ge hv]

private theorem mass_eq (v : Schedule 1) (i : Fin 3) :
    cellMass id (occupied v i) =
      if i = 0 then (visitPair v).1
      else if i = 1 then (visitPair v).2 - (visitPair v).1
      else 1 - (visitPair v).2 := by
  fin_cases i
  · rfl
  · change cellMass id (occupied v (0 : Fin 1).castSucc.succ) = _
    rw [occupied_middle]
    rfl
  · change cellMass id (occupied v (Fin.last 1).succ) = _
    rw [occupied_last]
    rfl

/-- Exact signed integral over the true observation law, with its three
quantile mark masses. Bounded transforms suffice for all retained moments. -/
theorem integral_observation (μ : Measure (Schedule 1)) [IsFiniteMeasure μ]
    {g : Observation → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ o, |g o| ≤ B) :
    (∫ o, g o ∂observationLaw μ id) =
      ∑ i : Fin 3, ∫ v, cellMass id (occupied v i) * g (v, i) ∂μ := by
  let m (o : Observation) := cellMass id (reduce o)
  have hm : Measurable m := (measurable_cellMass measurable_id).comp measurable_reduce
  have hm0 (o : Observation) : 0 ≤ m o := cellMass_nonneg validCDF_id o.1 o.2
  have hm1 (o : Observation) : m o ≤ 1 := by
    have h0 := o.1.property.2 0
    have h1 := o.1.property.2 1
    change cellMass id (occupied o.1 o.2) ≤ 1
    rw [mass_eq]
    change (if o.2 = 0 then o.1.val 0 else if o.2 = 1 then o.1.val 1 - o.1.val 0
      else 1 - o.1.val 1) ≤ 1
    split
    · exact h0.2.le
    · split <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have hd : observationLaw μ id =
      (observationBase μ).withDensity (fun o => (Real.toNNReal (m o) : ℝ≥0∞)) := by
    rfl
  rw [hd, integral_withDensity_eq_integral_smul hm.real_toNNReal]
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hm0 _)]
  let f (o : Observation) := m o * g o
  have hf : Measurable f := hm.mul hg
  have hi (i : Fin 3) : Integrable f (μ.map (fun v => (v, i))) := by
    haveI : IsFiniteMeasure (μ.map (fun v => (v, i))) := Measure.isFiniteMeasure_map ..
    refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := B) (Filter.Eventually.of_forall fun o => ?_)⟩
    show ‖f o‖ ≤ B
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm0 o)]
    exact (mul_le_mul_of_nonneg_right (hm1 o) (abs_nonneg _)).trans (by simpa using hB o)
  change (∫ o, f o ∂(∑ i : Fin 3, μ.map (fun v => (v, i)))) = _
  rw [integral_finset_sum_measure (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ =>
    integral_map (measurable_id.prodMk measurable_const).aemeasurable hf.aestronglyMeasurable

/-- Exact observation integrals in Lebesgue quantile coordinates. The
transform may be signed (mean), absolute, or an even power. -/
theorem integral_retained_quantile (μ : Measure (Schedule 1)) [IsFiniteMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y c r w a b : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y)
    {H : ℝ → ℝ} (hH : Measurable H) {B : ℝ}
    (hB : ∀ x, |x| ≤ 2 * r / c → |H x| ≤ B) :
    (∫ o : Observation, H (retained y c r w a b (visitPair o.1) o.2)
        ∂observationLaw μ id) =
      ∑ i : Fin 3, ∫ p in orderedTriangle 0 1,
        (Real.toNNReal (J p) : ℝ) *
          ((if i = 0 then p.1 else if i = 1 then p.2 - p.1 else 1 - p.2) *
            H (retained y c r w a b p i)) := by
  let g (o : Observation) := H (retained y c r w a b (visitPair o.1) o.2)
  have hg : Measurable g := hH.comp ((measurable_retained ..).comp
    ((visitPair_embedding.measurable.comp measurable_fst).prodMk measurable_snd))
  rw [integral_observation μ hg fun o => hB _ (retained_bound hr hc hw h0 h1 _ _)]
  apply Finset.sum_congr rfl
  intro i _
  let f (p : ℝ × ℝ) :=
    (if i = 0 then p.1 else if i = 1 then p.2 - p.1 else 1 - p.2) *
      H (retained y c r w a b p i)
  have hf : Measurable f := (by
    split_ifs
    · exact measurable_fst
    · exact measurable_snd.sub measurable_fst
    · exact measurable_const.sub measurable_snd : Measurable (fun p : ℝ × ℝ =>
      if i = 0 then p.1 else if i = 1 then p.2 - p.1 else 1 - p.2)).mul
      (hH.comp ((measurable_retained ..).comp (measurable_id.prodMk measurable_const)))
  simp only [g, mass_eq]
  change (∫ v, f (visitPair v) ∂μ) = _
  rw [← integral_map visitPair_embedding.measurable.aemeasurable hf.aestronglyMeasurable,
    hμ, originalDesign]
  exact integral_withDensity_eq_integral_smul hJ.real_toNNReal f

/-- The lower-visit density kernel before integrating out the partner.
The upper-visit kernel uses the opposite middle-score sign. -/
noncomputable def lowerKernel (H : ℝ → ℝ) (y c r w : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * H (r / w) + if y + c ≤ p.2 then (p.2 - p.1) * H (r / (w - p.2)) else 0

noncomputable def upperKernel (H : ℝ → ℝ) (y c r w : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - p.2) * H (r / (w - 1)) +
    if p.1 ≤ y - c then (p.2 - p.1) * H (r / (w - p.1)) else 0

/-- At the true test level the retained kernel is a signed omission
indicator. These identities apply at the diagonal test level itself. -/
theorem true_level_kernels {y c r : ℝ} {p : ℝ × ℝ} (hp : p ∈ orderedTriangle 0 1) :
    lowerKernel id y c r p.1 p = (if y + c ≤ p.2 then 0 else r) ∧
    upperKernel id y c r p.2 p = (if p.1 ≤ y - c then 0 else -r) := by
  have h₀ : p.1 ≠ 0 := ne_of_gt hp.1.1
  have h₁ : p.2 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hp.2.1.2)
  have hₗ : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp.2.2)
  have hᵤ : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hp.2.2)
  constructor
  · unfold lowerKernel
    split_ifs
    all_goals simp only [id_eq]
    all_goals field_simp [h₀, hᵤ]
    all_goals ring
  · unfold upperKernel
    split_ifs
    all_goals simp only [id_eq]
    all_goals field_simp [h₁, hₗ]
    all_goals ring

/-- Moving from the true test level to the common level `w` gives the
exact linear drift factor times a reciprocal secant. The cutoff condition
keeps each denominator nonzero on the branch where it is used. -/
theorem retained_mean_secants {y c r w : ℝ} {p : ℝ × ℝ} (hp : p ∈ orderedTriangle 0 1)
    (hc : 0 < c) (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y) :
    lowerKernel id y c r w p - lowerKernel id y c r p.1 p =
      r * (p.1 - w) * (1 / w + if y + c ≤ p.2 then 1 / (p.2 - w) else 0) ∧
    upperKernel id y c r w p - upperKernel id y c r p.2 p =
      r * (p.2 - w) * (1 / (1 - w) + if p.1 ≤ y - c then 1 / (w - p.1) else 0) := by
  have h := abs_le.mp hw
  have hw0 : w ≠ 0 := ne_of_gt (by linarith [h.1])
  have hw1 : w - 1 ≠ 0 := ne_of_lt (by linarith [h.2])
  have hw1' : 1 - w ≠ 0 := ne_of_gt (by linarith [h.2])
  obtain ⟨hl, hu⟩ := true_level_kernels (y := y) (c := c) (r := r) hp
  rw [hl, hu]
  constructor
  · unfold lowerKernel
    by_cases hv : y + c ≤ p.2
    · have hsep : w - p.2 ≠ 0 := ne_of_lt (by linarith [h.2])
      have hsep' : p.2 - w ≠ 0 := ne_of_gt (by linarith [h.2])
      simp only [hv, if_true, id_eq]
      field_simp [hw0, hsep, hsep']
      ring
    · simp only [hv, if_false, id_eq, add_zero]
      field_simp [hw0]
      ring
  · unfold upperKernel
    by_cases hv : p.1 ≤ y - c
    · have hsep : w - p.1 ≠ 0 := ne_of_gt (by linarith [h.1])
      simp only [hv, if_true, id_eq]
      field_simp [hw1, hw1', hsep]
      ring
    · simp only [hv, if_false, id_eq, add_zero]
      field_simp [hw1, hw1']
      ring

/-- The actual absolute-score kernels stay bounded after scaling by `r`,
uniformly in the cutoff. The retained-gap mass cancels the reciprocal
denominator in each of the four terms. -/
theorem absolute_kernels_le {y c r w : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ orderedTriangle 0 1) (hr : 0 ≤ r) (hc : 0 < c)
    (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y) :
    (|p.1 - y| ≤ c / 2 → |lowerKernel abs y c r w p| ≤ 6 * r) ∧
    (|p.2 - y| ≤ c / 2 → |upperKernel abs y c r w p| ≤ 6 * r) := by
  have hm {t v q : ℝ} (hq : q = |t - v|) (ht : |t - y| ≤ c / 2)
      (hv : c ≤ |v - y|) : q * |r / (w - v)| ≤ 3 * r := by
    rw [hq, abs_div, abs_of_nonneg hr]
    convert LEANG4.absolute_score_density_le hr hc hv ht hw using 1
    ring
  have hl := hp.1.1
  have hu := hp.2.1.2
  have hlt := hp.2.2
  have hgap : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hlt.le
  have hlast : 0 ≤ 1 - p.2 := sub_nonneg.mpr hu.le
  constructor
  · intro h
    have htail : p.1 * |r / w| ≤ 3 * r := by
      simpa only [sub_zero] using hm (t := p.1) (v := 0)
        (by rw [sub_zero, abs_of_pos hl]) h (le_abs.mpr (Or.inr (by linarith)))
    unfold lowerKernel
    have hmid : (if y + c ≤ p.2 then (p.2 - p.1) * |r / (w - p.2)| else 0) ≤ 3 * r := by
      split
      · rename_i hv
        exact hm (t := p.1) (by rw [abs_of_neg (sub_neg.mpr hlt)]; ring)
          h (le_abs.mpr (Or.inl (by linarith)))
      · positivity
    rw [abs_of_nonneg (by split_ifs <;> positivity)]
    linarith
  · intro h
    have htail : (1 - p.2) * |r / (w - 1)| ≤ 3 * r :=
      hm (t := p.2) (by rw [abs_of_neg (sub_neg.mpr hu)]; ring)
        h (le_abs.mpr (Or.inl h1))
    unfold upperKernel
    have hmid : (if p.1 ≤ y - c then (p.2 - p.1) * |r / (w - p.1)| else 0) ≤ 3 * r := by
      split
      · rename_i hv
        exact hm (t := p.2) (by rw [abs_of_pos (sub_pos.mpr hlt)])
          h (le_abs.mpr (Or.inr (by linarith)))
      · positivity
    rw [abs_of_nonneg (by split_ifs <;> positivity)]
    linarith

/-- The omitted middle partners lie in a strip of width `2c`, so the
actual true-level conditional drift density is bounded by `4 K r c`.
The first and second terms use the lower and upper kernels respectively. -/
theorem true_level_density_bias {J : ℝ × ℝ → ℝ} {K y c r t : ℝ}
    (hK : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (ht : t ∈ Ioo (y - c) (y + c)) :
    let T := orderedTriangle 0 1
    let L := T.indicator (fun p => (Real.toNNReal (J p) : ℝ) * lowerKernel id y c r t p)
    let U := T.indicator (fun p => (Real.toNNReal (J p) : ℝ) * upperKernel id y c r t p)
    |(∫ v in Ioo (0 : ℝ) 1, L (t, v)) +
      (∫ v in Ioo (0 : ℝ) 1, U (v, t))| ≤ 4 * K * r * c := by
  dsimp only
  let T := orderedTriangle 0 1
  let L := T.indicator (fun p => (Real.toNNReal (J p) : ℝ) * lowerKernel id y c r t p)
  let U := T.indicator (fun p => (Real.toNNReal (J p) : ℝ) * upperKernel id y c r t p)
  let S := Ioo (y - c) (y + c)
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK (1/4, 3/4) (by
    norm_num [orderedTriangle, mem_Ioo]))
  have hJ (p : ℝ × ℝ) (hp : p ∈ T) : |(Real.toNNReal (J p) : ℝ)| ≤ K := by
    rw [abs_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal']
    exact max_le ((le_abs_self _).trans (hK p hp)) hK₀
  have hl (v : ℝ) : |L (t, v)| ≤ K * r ∧ (v ∉ S → L (t, v) = 0) := by
    by_cases hp : (t, v) ∈ T
    · dsimp only [L]
      rw [indicator_of_mem hp, (true_level_kernels hp).1]
      by_cases hv : y + c ≤ v
      · simp [hv, mul_nonneg hK₀ hr]
      · refine ⟨?_, fun hn => False.elim (hn ⟨ht.1.trans hp.2.2, lt_of_not_ge hv⟩)⟩
        rw [if_neg hv, abs_mul, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_right (hJ _ hp) hr
    · dsimp only [L]
      rw [indicator_of_not_mem hp, abs_zero]
      exact ⟨mul_nonneg hK₀ hr, fun _ => rfl⟩
  have hu (v : ℝ) : |U (v, t)| ≤ K * r ∧ (v ∉ S → U (v, t) = 0) := by
    by_cases hp : (v, t) ∈ T
    · dsimp only [U]
      rw [indicator_of_mem hp, (true_level_kernels hp).2]
      by_cases hv : v ≤ y - c
      · simp [hv, mul_nonneg hK₀ hr]
      · refine ⟨?_, fun hn => False.elim (hn ⟨lt_of_not_ge hv, hp.2.2.trans ht.2⟩)⟩
        rw [if_neg hv, abs_mul, abs_neg, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_right (hJ _ hp) hr
    · dsimp only [U]
      rw [indicator_of_not_mem hp, abs_zero]
      exact ⟨mul_nonneg hK₀ hr, fun _ => rfl⟩
  have hcut (g : ℝ → ℝ) (hg : ∀ v, |g v| ≤ K * r ∧ (v ∉ S → g v = 0)) :
      |∫ v in Ioo (0 : ℝ) 1, g v| ≤ K * r * (2 * c) := by
    have heq : (∫ v in Ioo (0 : ℝ) 1, g v) =
        ∫ v in S, (Ioo (0 : ℝ) 1).indicator g v := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : v ∈ S
      · exact (indicator_of_mem hv _).symm
      · rw [indicator_of_not_mem hv, indicator_apply, (hg v).2 hv, ite_self]
    rw [heq, ← Real.norm_eq_abs]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S)
      measure_Ioo_lt_top (f := (Ioo (0 : ℝ) 1).indicator g) (C := K * r) (fun v _ => by
        rw [Real.norm_eq_abs, indicator_apply]
        split
        · exact (hg v).1
        · simpa using mul_nonneg hK₀ hr)
    simpa [S, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal,
      show y + c - (y - c) = 2 * c by ring, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc] using h
  change |(∫ v in Ioo (0 : ℝ) 1, L (t, v)) + (∫ v in Ioo (0 : ℝ) 1, U (v, t))| ≤ _
  exact (abs_add_le _ _).trans (by linarith [hcut _ hl, hcut _ hu])

/-- The conditional mark sum is the sum of the two visit kernels.
The middle mark is counted once. -/
theorem retained_kernel_sum {H : ℝ → ℝ} (hz : H 0 = 0)
    {y c r w a b : ℝ} (hb : b < y + c) (p : ℝ × ℝ) :
    (∑ i : Fin 3, (if i = 0 then p.1 else if i = 1 then p.2 - p.1 else 1 - p.2) *
        H (retained y c r w a b p i)) =
      (if p.1 ∈ Ioc a b then lowerKernel H y c r w p else 0) +
      (if p.2 ∈ Ioc a b then upperKernel H y c r w p else 0) := by
  classical
  by_cases hl : p.1 ∈ Ioc a b <;> by_cases hu : p.2 ∈ Ioc a b <;>
    by_cases hL : y + c ≤ p.2 <;> by_cases hU : p.1 ≤ y - c
  all_goals first
    | exfalso; linarith [hu.2]
    | simp [Fin.sum_univ_three, retained, lowerKernel, upperKernel, hl, hu, hL, hU, hz] <;> ring

/-- Exact score moments on the ordered triangle, in a form that separates
the visit whose coordinate is integrated over the prefix from its partner. -/
theorem integral_retained_kernels (μ : Measure (Schedule 1)) [IsFiniteMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K)
    {y c r w a b : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y) (hb : b < y + c)
    {H : ℝ → ℝ} (hH : Measurable H) (hz : H 0 = 0) {B : ℝ}
    (hB : ∀ x, |x| ≤ 2 * r / c → |H x| ≤ B) :
    (∫ o : Observation, H (retained y c r w a b (visitPair o.1) o.2)
        ∂observationLaw μ id) =
      ∫ p in orderedTriangle 0 1, (Real.toNNReal (J p) : ℝ) *
        ((if p.1 ∈ Ioc a b then lowerKernel H y c r w p else 0) +
         (if p.2 ∈ Ioc a b then upperKernel H y c r w p else 0)) := by
  classical
  let T := orderedTriangle 0 1
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hsub : T ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun _ h => ⟨h.1, h.2.1⟩
  haveI : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict T) := by
    constructor
    rw [Measure.restrict_apply_univ]
    refine (measure_mono hsub).trans_lt ?_
    change ((volume : Measure ℝ).prod volume) (Ioo 0 1 ×ˢ Ioo 0 1) < ∞
    rw [Measure.prod_prod]
    simp
  let m (i : Fin 3) (p : ℝ × ℝ) :=
    if i = 0 then p.1 else if i = 1 then p.2 - p.1 else 1 - p.2
  let f (i : Fin 3) (p : ℝ × ℝ) :=
    (Real.toNNReal (J p) : ℝ) * (m i p * H (retained y c r w a b p i))
  have hi (i : Fin 3) : Integrable (f i) (volume.restrict T) := by
    have hm : Measurable (m i) := by
      unfold m
      split_ifs
      · exact measurable_fst
      · exact measurable_snd.sub measurable_fst
      · exact measurable_const.sub measurable_snd
    have hf : Measurable (f i) := hJ.real_toNNReal.coe_nnreal_real.mul (hm.mul (hH.comp
      ((measurable_retained ..).comp (measurable_id.prodMk measurable_const))))
    refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := K * B) ?_⟩
    filter_upwards [ae_restrict_mem hT] with p hp
    have hM : |m i p| ≤ 1 := by
      have hl := hp.1
      have hu := hp.2.1
      have hlu := hp.2.2
      unfold m
      split_ifs <;> apply abs_le.mpr <;> constructor <;>
        linarith [hl.1, hl.2, hu.1, hu.2]
    have hH' := hB _ (retained_bound (a := a) (b := b) hr hc hw h0 h1 p i)
    have hJB : |(Real.toNNReal (J p) : ℝ)| ≤ K := by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      rw [Real.coe_toNNReal']
      exact max_le ((le_abs_self _).trans (hK p hp)) ((abs_nonneg _).trans (hK p hp))
    change ‖f i p‖ ≤ K * B
    rw [Real.norm_eq_abs]
    unfold f
    rw [abs_mul, abs_mul]
    calc
      _ ≤ K * (1 * B) := mul_le_mul hJB
        (mul_le_mul hM hH' (abs_nonneg _) zero_le_one) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        ((abs_nonneg _).trans hJB)
      _ = K * B := by rw [one_mul]
  rw [integral_retained_quantile μ hJ hμ hr hc hw h0 h1 hH hB]
  change (∑ i, ∫ p, f i p ∂volume.restrict T) = _
  rw [← integral_finset_sum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [f, ← Finset.mul_sum, m, retained_kernel_sum hz hb]

set_option maxHeartbeats 500000 in
/-- Integrate out each visit's partner in its own coordinate order.
The lower-visit kernel is integrated along the row and the upper-visit
kernel along the column. These densities include both tail marginals. -/
theorem integral_retained_fubini (μ : Measure (Schedule 1)) [IsFiniteMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K)
    {y c r w a b : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y) (hb : b < y + c)
    (hinside : Ioc a b ⊆ Ioo (0 : ℝ) 1)
    {H : ℝ → ℝ} (hH : Measurable H) (hz : H 0 = 0) {B : ℝ}
    (hB : ∀ x, |x| ≤ 2 * r / c → |H x| ≤ B) :
    let T := orderedTriangle 0 1
    let L := T.indicator (fun p => (Real.toNNReal (J p) : ℝ) * lowerKernel H y c r w p)
    let U := T.indicator (fun p => (Real.toNNReal (J p) : ℝ) * upperKernel H y c r w p)
    (∫ o : Observation, H (retained y c r w a b (visitPair o.1) o.2)
        ∂observationLaw μ id) =
      (∫ t in Ioc a b, ∫ v in Ioo (0 : ℝ) 1, L (t, v)) +
      (∫ t in Ioc a b, ∫ v in Ioo (0 : ℝ) 1, U (v, t)) := by
  dsimp only
  rw [integral_retained_kernels μ hJ hμ hK hr hc hw h0 h1 hb hH hz hB]
  let T := orderedTriangle 0 1
  let I := Ioo (0 : ℝ) 1
  let k (p : ℝ × ℝ) := (Real.toNNReal (J p) : ℝ)
  let L := T.indicator (fun p => k p * lowerKernel H y c r w p)
  let U := T.indicator (fun p => k p * upperKernel H y c r w p)
  let A := {p : ℝ × ℝ | p.1 ∈ Ioc a b}
  let D := {p : ℝ × ℝ | p.2 ∈ Ioc a b}
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hA : MeasurableSet A := measurable_fst measurableSet_Ioc
  have hD : MeasurableSet D := measurable_snd measurableSet_Ioc
  have hAL (p : ℝ × ℝ) : A.indicator L p = if p.1 ∈ Ioc a b then L p else 0 :=
    indicator_apply ..
  have hDU (p : ℝ × ℝ) : D.indicator U p = if p.2 ∈ Ioc a b then U p else 0 :=
    indicator_apply ..
  have hk : Measurable k := hJ.real_toNNReal.coe_nnreal_real
  have hL : Measurable L := (hk.mul (measurable_fst.mul measurable_const |>.add
    (((measurable_snd.sub measurable_fst).mul
      (hH.comp (measurable_const.div (measurable_const.sub measurable_snd)))).ite
      (measurableSet_le measurable_const measurable_snd) measurable_const))).indicator hT
  have hU : Measurable U := (hk.mul ((measurable_const.sub measurable_snd).mul measurable_const |>.add
    (((measurable_snd.sub measurable_fst).mul
      (hH.comp (measurable_const.div (measurable_const.sub measurable_fst)))).ite
      (measurableSet_le measurable_fst measurable_const) measurable_const))).indicator hT
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK (1/4, 3/4) (by
    norm_num [orderedTriangle, mem_Ioo]))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by rw [abs_zero]; positivity))
  have hm (v : ℝ) (hv : c ≤ |v - y|) : |H (r / (w - v))| ≤ B :=
    hB _ (LEANG4.scaled_score_le hr hc hv hw)
  have hprod {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : |x| ≤ B) :
      |q * x| ≤ B := by
    rw [abs_mul, abs_of_nonneg hq0]
    exact (mul_le_mul hq1 hx (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hkl (p : ℝ × ℝ) : |L p| ≤ K * (2 * B) := by
    by_cases hp : p ∈ T
    · have hl := hp.1
      have hu := hp.2.1
      have hlu := hp.2.2
      have hj : k p ≤ K := by
        change max (J p) 0 ≤ K
        exact max_le ((le_abs_self _).trans (hK p hp)) hK0
      have htail : |p.1 * H (r / w)| ≤ B :=
        hprod hl.1.le hl.2.le (by simpa using hm 0 (le_abs.mpr (Or.inr (by linarith))))
      have hmid : |(if y + c ≤ p.2 then (p.2 - p.1) * H (r / (w - p.2)) else 0)| ≤ B := by
        split
        · rename_i hv
          exact hprod (by linarith) (by linarith [hl.1, hu.2])
            (hm _ (le_abs.mpr (Or.inl (by linarith))))
        · simpa using hB0
      dsimp only [L]
      rw [indicator_of_mem hp, abs_mul, abs_of_nonneg (show 0 ≤ k p from NNReal.coe_nonneg _)]
      exact mul_le_mul hj ((abs_add_le _ _).trans (by linarith [htail, hmid]))
        (abs_nonneg _) hK0
    · dsimp only [L]
      rw [indicator_of_not_mem hp, abs_zero]
      positivity
  have hku (p : ℝ × ℝ) : |U p| ≤ K * (2 * B) := by
    by_cases hp : p ∈ T
    · have hl := hp.1
      have hu := hp.2.1
      have hlu := hp.2.2
      have hj : k p ≤ K := by
        change max (J p) 0 ≤ K
        exact max_le ((le_abs_self _).trans (hK p hp)) hK0
      have htail : |(1 - p.2) * H (r / (w - 1))| ≤ B :=
        hprod (by linarith [hu.2]) (by linarith [hu.1]) (hm 1 (le_abs.mpr (Or.inl h1)))
      have hmid : |(if p.1 ≤ y - c then (p.2 - p.1) * H (r / (w - p.1)) else 0)| ≤ B := by
        split
        · rename_i hv
          exact hprod (by linarith) (by linarith [hl.1, hu.2])
            (hm _ (le_abs.mpr (Or.inr (by linarith))))
        · simpa using hB0
      dsimp only [U]
      rw [indicator_of_mem hp, abs_mul, abs_of_nonneg (show 0 ≤ k p from NNReal.coe_nonneg _)]
      exact mul_le_mul hj ((abs_add_le _ _).trans (by linarith [htail, hmid]))
        (abs_nonneg _) hK0
    · dsimp only [U]
      rw [indicator_of_not_mem hp, abs_zero]
      positivity
  let ν : Measure ℝ := volume.restrict I
  haveI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hiL : Integrable (A.indicator L) (ν.prod ν) := by
    refine ⟨(hL.indicator hA).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (C := K * (2 * B)) (Filter.Eventually.of_forall fun p => ?_)⟩
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ A
    · simpa [indicator_of_mem hp] using hkl p
    · rw [indicator_of_not_mem hp, abs_zero]
      positivity
  have hiU : Integrable (D.indicator U) (ν.prod ν) := by
    refine ⟨(hU.indicator hD).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (C := K * (2 * B)) (Filter.Eventually.of_forall fun p => ?_)⟩
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ D
    · simpa [indicator_of_mem hp] using hku p
    · rw [indicator_of_not_mem hp, abs_zero]
      positivity
  have hrestrict : (ν.prod ν).restrict T = (volume : Measure (ℝ × ℝ)).restrict T := by
    change (((volume : Measure ℝ).restrict I).prod ((volume : Measure ℝ).restrict I)).restrict T = _
    rw [Measure.prod_restrict, Measure.restrict_restrict hT,
      inter_eq_left.mpr (show T ⊆ I ×ˢ I from fun _ hp => ⟨hp.1, hp.2.1⟩)]
    rfl
  calc
    _ = ∫ p, A.indicator L p + D.indicator U p ∂ν.prod ν := by
      rw [← hrestrict, ← integral_indicator hT]
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ T
      · rw [indicator_of_mem hp]
        by_cases ha : p.1 ∈ Ioc a b <;> by_cases hd : p.2 ∈ Ioc a b <;>
          simp only [hAL, hDU, L, U, indicator_of_mem hp, ha, hd, if_true, if_false,
            mul_add, mul_zero, k]
      · simp only [hAL, hDU, L, U, indicator_of_not_mem hp, ite_self, add_zero]
    _ = (∫ p, A.indicator L p ∂ν.prod ν) + (∫ p, D.indicator U p ∂ν.prod ν) :=
      integral_add hiL hiU
    _ = (∫ t in Ioc a b, ∫ v, L (t, v) ∂ν ∂ν) +
        (∫ t in Ioc a b, ∫ v, U (v, t) ∂ν ∂ν) := by
      rw [integral_prod _ hiL, integral_prod_symm _ hiU, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      congr 1 <;> apply integral_congr_ae <;> filter_upwards with t <;>
        by_cases ht : t ∈ Ioc a b <;>
          simp only [hAL, hDU, indicator_apply, ht, if_true, if_false, integral_zero]
    _ = _ := by
      rw [show ν.restrict (Ioc a b) = volume.restrict (Ioc a b ∩ I) from
        Measure.restrict_restrict measurableSet_Ioc]
      rw [inter_eq_left.mpr hinside]

/-- The absolute first moment is linear in the cell length and in the
score scaling. In a rescaled cell the length contributes a second
factor of `r`, as required for the centering correction. -/
theorem integral_retained_abs_le (μ : Measure (Schedule 1)) [IsFiniteMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K)
    {y c r w a b : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y)
    (ha : y - c / 2 ≤ a) (hb : b ≤ y + c / 2) (hab : a ≤ b) :
    (∫ o : Observation, |retained y c r w a b (visitPair o.1) o.2|
        ∂observationLaw μ id) ≤ 12 * K * r * (b - a) := by
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK (1/4, 3/4) (by
    norm_num [orderedTriangle, mem_Ioo]))
  have hlocal (t : ℝ) (ht : t ∈ Ioc a b) : |t - y| ≤ c / 2 := by
    apply abs_le.mpr
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hin : Ioc a b ⊆ Ioo (0 : ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [integral_retained_fubini μ hJ hμ hK hr hc hw h0 h1 (by linarith) hin
    continuous_abs.measurable abs_zero (B := 2 * r / c)
    (fun x hx => by simpa only [abs_abs] using hx)]
  let T := orderedTriangle 0 1
  let L := T.indicator (fun p => (Real.toNNReal (J p) : ℝ) * lowerKernel abs y c r w p)
  let U := T.indicator (fun p => (Real.toNNReal (J p) : ℝ) * upperKernel abs y c r w p)
  have hj (p : ℝ × ℝ) (hp : p ∈ T) : |(Real.toNNReal (J p) : ℝ)| ≤ K := by
    rw [abs_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal']
    exact max_le ((le_abs_self _).trans (hK p hp)) hK₀
  have hk (t : ℝ) (ht : t ∈ Ioc a b) (v : ℝ) :
      |L (t, v)| ≤ K * (6 * r) ∧ |U (v, t)| ≤ K * (6 * r) := by
    constructor
    · by_cases hp : (t, v) ∈ T
      · dsimp only [L]
        rw [indicator_of_mem hp, abs_mul]
        exact mul_le_mul (hj _ hp) ((absolute_kernels_le hp hr hc hw h0 h1).1 (hlocal t ht))
          (abs_nonneg _) hK₀
      · dsimp only [L]
        rw [indicator_of_not_mem hp, abs_zero]
        positivity
    · by_cases hp : (v, t) ∈ T
      · dsimp only [U]
        rw [indicator_of_mem hp, abs_mul]
        exact mul_le_mul (hj _ hp) ((absolute_kernels_le hp hr hc hw h0 h1).2 (hlocal t ht))
          (abs_nonneg _) hK₀
      · dsimp only [U]
        rw [indicator_of_not_mem hp, abs_zero]
        positivity
  have hlength (s : Set ℝ) (hs : volume s < ∞) {C : ℝ} (f : ℝ → ℝ)
      (hf : ∀ z ∈ s, |f z| ≤ C) : |∫ z in s, f z| ≤ C * volume.real s := by
    simpa only [Real.norm_eq_abs] using
      norm_setIntegral_le_of_norm_le_const (f := f) (C := C) hs
        (fun z hz => by simpa only [Real.norm_eq_abs] using hf z hz)
  have hone (f : ℝ → ℝ) (hf : ∀ v ∈ Ioo (0 : ℝ) 1, |f v| ≤ K * (6 * r)) :
      |∫ v in Ioo (0 : ℝ) 1, f v| ≤ K * (6 * r) := by
    simpa [measureReal_def, Real.volume_Ioo] using
      hlength _ measure_Ioo_lt_top f hf
  have houter (f : ℝ → ℝ) (hf : ∀ t ∈ Ioc a b, |f t| ≤ K * (6 * r)) :
      |∫ t in Ioc a b, f t| ≤ K * (6 * r) * (b - a) := by
    simpa [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal, sub_nonneg.mpr hab] using
      hlength _ measure_Ioc_lt_top f hf
  have hl := houter (fun t => ∫ v in Ioo (0 : ℝ) 1, L (t, v))
    (fun t ht => hone _ fun v _ => (hk t ht v).1)
  have hu := houter (fun t => ∫ v in Ioo (0 : ℝ) 1, U (v, t))
    (fun t ht => hone _ fun v _ => (hk t ht v).2)
  change (∫ t in Ioc a b, ∫ v in Ioo (0 : ℝ) 1, L (t, v)) +
    (∫ t in Ioc a b, ∫ v in Ioo (0 : ℝ) 1, U (v, t)) ≤ _
  exact (add_le_add ((le_abs_self _).trans hl) ((le_abs_self _).trans hu)).trans_eq (by ring)

/-- Each projection of the fixed-sample experiment has the same single
observation law. -/
theorem sampleLaw_map_eval (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin n) :
    (sampleLaw μ id n).map (fun sample => sample i) = observationLaw μ id := by
  letI := observationLaw_probability μ validCDF_id
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS]
  change Measure.pi (fun _ : Fin n => observationLaw μ id) (Function.eval i ⁻¹' S) =
    observationLaw μ id S
  rw [← Set.univ_pi_update_univ, Measure.pi_pi,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    rw [Function.update_of_ne hj, measure_univ]

/-- Independent observation coordinates in the row, useful before composing
with the retained cell increment vector. -/
theorem sampleLaw_independent (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin n) (sample : Sample n) => sample i)
      (sampleLaw μ id n) := by
  haveI := sampleLaw_probability μ validCDF_id n
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun i =>
    (measurable_pi_apply i).aemeasurable]
  simp only [sampleLaw_map_eval μ]
  change (sampleLaw μ id n).map id = sampleLaw μ id n
  exact Measure.map_id

/-- Exact mean of the left-anchored oracle in the fixed-sample experiment. -/
theorem integral_oracle (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    {y c r w R s : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hw : |w - y| ≤ c / 2)
    (h0 : c ≤ y) (h1 : c ≤ 1 - y) :
    (∫ sample, oracle y c r w R sample s ∂sampleLaw μ id n) =
      n * ∫ o : Observation, retained y c r w (y - r * R) (y + r * s) (visitPair o.1) o.2
        ∂observationLaw μ id := by
  letI := sampleLaw_probability μ validCDF_id n
  let g (o : Observation) := retained y c r w (y - r * R) (y + r * s) (visitPair o.1) o.2
  have hg : Measurable g := (measurable_retained ..).comp
    ((visitPair_embedding.measurable.comp measurable_fst).prodMk measurable_snd)
  have hi (i : Fin n) : Integrable (fun sample : Sample n => g (sample i)) (sampleLaw μ id n) :=
    ⟨(hg.comp (measurable_pi_apply i)).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (C := 2 * r / c) (Filter.Eventually.of_forall fun sample => by
        simpa only [Real.norm_eq_abs] using
          retained_bound (a := y - r * R) (b := y + r * s) hr hc hw h0 h1
            (visitPair (sample i).1) (sample i).2)⟩
  change (∫ sample : Sample n, ∑ i, g (sample i) ∂sampleLaw μ id n) = _
  rw [integral_finset_sum _ fun i _ => hi i]
  have h (i : Fin n) : (∫ sample : Sample n, g (sample i) ∂sampleLaw μ id n) =
      ∫ o, g o ∂observationLaw μ id := by
    rw [← sampleLaw_map_eval μ i]
    exact (integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable).symm
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, g]

/-- One-observation fourth moment is controlled by the second moment at
the deterministic cutoff, before any empirical-process estimate. -/
theorem observation_fourth_le (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {y c r w a b : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hw : |w - y| ≤ c / 2)
    (h0 : c ≤ y) (h1 : c ≤ 1 - y) :
    let Y (o : Observation) := retained y c r w a b (visitPair o.1) o.2
    (∫ o, Y o ^ 4 ∂observationLaw μ id) ≤
      (2 * r / c) ^ 2 * (∫ o, Y o ^ 2 ∂observationLaw μ id) := by
  dsimp only
  let Y (o : Observation) := retained y c r w a b (visitPair o.1) o.2
  have hY : Measurable Y := (measurable_retained ..).comp
    ((visitPair_embedding.measurable.comp measurable_fst).prodMk measurable_snd)
  have hcut (o : Observation) : |Y o| ≤ 2 * r / c :=
    retained_bound hr hc hw h0 h1 _ _
  letI := observationLaw_probability μ validCDF_id
  have hi (k : ℕ) : Integrable (fun o => Y o ^ k) (observationLaw μ id) := by
    refine ⟨(hY.pow_const k).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (C := (2 * r / c) ^ k) (Filter.Eventually.of_forall fun o => ?_)⟩
    show ‖Y o ^ k‖ ≤ (2 * r / c) ^ k
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcut o) k
  rw [← integral_const_mul]
  exact integral_mono (hi 4) ((hi 2).const_mul _) fun o =>
    LEANG4.fourth_le_cutoff_sq_mul_second (hcut o)

#print axioms measurable_retained
#print axioms retained_bound
#print axioms measurable_oracle
#print axioms oracle_left_anchor
#print axioms oracle_bddBelow
#print axioms retained_single_mark
#print axioms retained_disjoint_mul
#print axioms oracle_increment
#print axioms retained_mean_secants
#print axioms integral_observation
#print axioms integral_retained_quantile
#print axioms true_level_kernels
#print axioms true_level_density_bias
#print axioms absolute_kernels_le
#print axioms retained_kernel_sum
#print axioms integral_retained_kernels
#print axioms integral_retained_fubini
#print axioms integral_retained_abs_le
#print axioms sampleLaw_map_eval
#print axioms sampleLaw_independent
#print axioms integral_oracle
#print axioms observation_fourth_le

end GW.LEANH2
