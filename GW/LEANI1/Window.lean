import GW.LEANINT3.Main
import GW.LEANFCLT3.Oscillation

/-! Sample-law and limit-law interfaces for the retained fixed-window score. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANI1

open LEANINT2 LEANINT3 LEANG1 LEANG5 LEANH2 LEANH3

noncomputable section

def scale (n : ℕ) : ℝ := (((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ))⁻¹

def cutoff (α : ℝ) (n : ℕ) : ℝ := scale n * Real.log n ^ α

def cell (y α z s t : ℝ) (n : ℕ) (o : Observation) : ℝ :=
  retained y (cutoff α n) (scale n) (LEANINT.testLevel y z n)
    (y + scale n * s) (y + scale n * t) (visitPair o.1) o.2

theorem measurable_cell (y α z s t : ℝ) (n : ℕ) :
    Measurable (cell y α z s t n) :=
  (measurable_retained ..).comp
    ((visitPair_embedding.measurable.comp measurable_fst).prodMk measurable_snd)

theorem measurable_retainedOracle (y α z : ℝ) (R n : ℕ) (s : ℝ) :
    Measurable (fun ω => retainedOracle y α z R n ω s) :=
  (measurable_oracle ..).comp (measurable_prefix n)

theorem bounded_retainedOracle (y α z : ℝ) (R n : ℕ) (ω : Outcomes) :
    BddBelow (retainedOracle y α z R n ω '' Icc (-(R : ℝ)) R) := by
  let w := LEANINT.testLevel y z n
  let r := scale n
  let c := cutoff α n
  let lower (o : Observation) : ℝ :=
    -( |r / w| + |r / (w - (visitPair o.1).2)| +
      |r / (w - (visitPair o.1).1)| + |r / (w - 1)|)
  refine ⟨∑ i : Fin n, lower (samplePrefix n ω i), ?_⟩
  rintro _ ⟨s, _, rfl⟩
  apply Finset.sum_le_sum
  intro i _
  change lower _ ≤ retained y c r w (y - r * R) (y + r * s)
    (visitPair (samplePrefix n ω i).1) (samplePrefix n ω i).2
  unfold retained
  unfold lower
  split_ifs <;> linarith [neg_abs_le (r / w),
    neg_abs_le (r / (w - (visitPair (samplePrefix n ω i).1).2)),
    neg_abs_le (r / (w - (visitPair (samplePrefix n ω i).1).1)),
    neg_abs_le (r / (w - 1)),
    abs_nonneg (r / w),
    abs_nonneg (r / (w - (visitPair (samplePrefix n ω i).1).2)),
    abs_nonneg (r / (w - (visitPair (samplePrefix n ω i).1).1)),
    abs_nonneg (r / (w - 1))]

theorem eventually_cutoff_geometry {y α z R : ℝ} (hy : 0 < y) (hy' : y < 1)
    (hα : 0 < α) :
    ∀ᶠ n in atTop, 0 < cutoff α n ∧ cutoff α n ≤ y ∧ cutoff α n ≤ 1 - y ∧
      |LEANINT.testLevel y z n - y| ≤ cutoff α n / 2 ∧
      scale n * |R| < cutoff α n / 2 := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hn
  have hp := (tendsto_rpow_atTop hα).comp hlog
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (hn.atTop_mul_atTop₀ hlog)
  have hcut : Tendsto (cutoff α) atTop (𝓝 0) := by
    have hlimit := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hn
    have hratio := (isLittleO_log_rpow_rpow_atTop (α - 1 / 3)
      (by norm_num : (0 : ℝ) < 1 / 6)).tendsto_div_nhds_zero
    have hh := (hratio.comp hn).mul hlimit
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards [hn.eventually_gt_atTop 1] with n hn'
    have hnp : 0 < (n : ℝ) := zero_lt_one.trans hn'
    have hl := Real.log_pos hn'
    simp only [Function.comp_apply, cutoff, scale]
    conv_lhs =>
      rw [div_eq_mul_inv, ← Real.rpow_neg hnp.le, mul_assoc, ← Real.rpow_add hnp,
        show (-(1 / 6) + -(1 / 6) : ℝ) = -(1 / 3) by ring,
        Real.rpow_neg hnp.le, Real.rpow_sub hl, div_eq_mul_inv]
    rw [Real.mul_rpow hnp.le hl.le, mul_inv]
    ring
  filter_upwards [hn.eventually_gt_atTop 1, hp.eventually_gt_atTop (2 * (|z| + |R|)),
    hcut.eventually_le_const hy, hcut.eventually_le_const (sub_pos.mpr hy')] with n hn' hp' hcy hc1
  have hr : 0 < scale n := inv_pos.mpr (Real.rpow_pos_of_pos
    (mul_pos (zero_lt_one.trans hn') (Real.log_pos hn')) _)
  have hp'' : 2 * (|z| + |R|) < Real.log n ^ α := hp'
  refine ⟨mul_pos hr (Real.rpow_pos_of_pos (Real.log_pos hn') _), hcy, hc1, ?_, ?_⟩
  · change |y + scale n * z - y| ≤ scale n * Real.log n ^ α / 2
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
    nlinarith [mul_pos hr (sub_pos.mpr hp''), mul_nonneg hr.le (abs_nonneg R)]
  · change scale n * |R| < scale n * Real.log n ^ α / 2
    nlinarith [mul_pos hr (sub_pos.mpr hp''), mul_nonneg hr.le (abs_nonneg z)]

/-- The discarded-partner drift term has the actual sample normalization. -/
theorem cutoff_bias_scale_vanish {α : ℝ} (hα : α < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * scale n ^ 2 * cutoff α n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hα' : 0 < 1 - α := sub_pos.mpr hα
  have h := (tendsto_rpow_neg_atTop hα').comp (Real.tendsto_log_atTop.comp hn)
  apply h.congr'
  filter_upwards [hn.eventually_gt_atTop 1] with n hn'
  have hl := Real.log_pos hn'
  have hnorm : (n : ℝ) * scale n ^ 3 * Real.log n = 1 :=
    LEANG4.cube_root_normalization (zero_lt_one.trans hn') hl
  have hfactor : (n : ℝ) * scale n ^ 3 = 1 / Real.log n :=
    (eq_div_iff hl.ne').mpr hnorm
  change Real.log n ^ (-(1 - α)) = (n : ℝ) * scale n ^ 2 * cutoff α n
  rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hl, Real.rpow_one, cutoff,
    show (n : ℝ) * scale n ^ 2 * (scale n * Real.log n ^ α) =
      ((n : ℝ) * scale n ^ 3) * Real.log n ^ α by ring, hfactor]
  ring

/-- The normalized cutoff logarithm on the natural-number sample sequence. -/
theorem tendsto_log_inv_cutoff (α : ℝ) :
    Tendsto (fun n : ℕ => Real.log (cutoff α n)⁻¹ / Real.log n) atTop (𝓝 (1 / 3)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (LEANG4.normalized_cutoff_log α).comp (Real.tendsto_log_atTop.comp hn)
  apply h.congr'
  filter_upwards [hn.eventually_gt_atTop 1] with n hn'
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn'
  have hl := Real.log_pos hn'
  have hc : cutoff α n = Real.exp (-Real.log n / 3) * Real.log n ^ (α - 1 / 3) := by
    unfold cutoff scale
    rw [Real.mul_rpow hn₀.le hl.le, mul_inv, Real.rpow_sub hl, div_eq_mul_inv,
      Real.rpow_def_of_pos hn₀, ← Real.exp_neg]
    ring_nf
  simp only [Function.comp_apply, hc]

theorem row_coordinate_law (d : Observation) (μ : Measure (LEANMIX.Schedule 1))
    [IsProbabilityMeasure μ] (n : ℕ) (i : Fin n) :
    (rowProbability d μ inferInstance n : Measure Outcomes).map
      (fun ω => samplePrefix n ω i) = observationLaw μ id := by
  rw [show (fun ω => samplePrefix n ω i) = (fun s : Sample n => s i) ∘ samplePrefix n from rfl,
    ← Measure.map_map (measurable_pi_apply i) (measurable_prefix n), rowProbability_prefix]
  exact sampleLaw_map_eval μ i

theorem row_coordinates_independent (d : Observation) (μ : Measure (LEANMIX.Schedule 1))
    [IsProbabilityMeasure μ] (n : ℕ) :
    iIndepFun (fun (i : Fin n) ω => samplePrefix n ω i)
      (rowProbability d μ inferInstance n : Measure Outcomes) := by
  have hm (i : Fin n) : Measurable (fun ω => samplePrefix n ω i) :=
    (measurable_pi_apply i).comp (measurable_prefix n)
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable]
  simp only [row_coordinate_law]
  rw [rowProbability_prefix]
  rfl

theorem cell_integral (d : Observation) (μ : Measure (LEANMIX.Schedule 1))
    [IsProbabilityMeasure μ] (n : ℕ) (i : Fin n)
    (g : Observation → ℝ) (hg : Measurable g) :
    (∫ ω, g (samplePrefix n ω i) ∂(rowProbability d μ inferInstance n : Measure Outcomes)) =
      ∫ o, g o ∂observationLaw μ id := by
  have hm : Measurable (fun ω => samplePrefix n ω i) :=
    (measurable_pi_apply i).comp (measurable_prefix n)
  rw [← row_coordinate_law d μ n i, integral_map hm.aemeasurable hg.aestronglyMeasurable]

theorem cell_mean_bound (μ : Measure (LEANMIX.Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K)
    {y α z R : ℝ} (hy : 0 < y) (hy' : y < 1) (hα : 0 < α) :
    ∀ᶠ n in atTop, ∀ s t : ℝ, -R ≤ s → s ≤ t → t ≤ R →
      |∫ o, cell y α z s t n o ∂observationLaw μ id| ≤
        12 * K * scale n ^ 2 * (t - s) := by
  filter_upwards [eventually_cutoff_geometry (z := z) (R := R) hy hy' hα] with n hn
  obtain ⟨hc, hcy, hc1, hw, hR⟩ := hn
  intro s t hs hst ht
  have hr : 0 ≤ scale n := inv_nonneg.mpr (Real.rpow_nonneg (mul_nonneg (by positivity)
    (Real.log_natCast_nonneg n)) _)
  have hleft : y - cutoff α n / 2 ≤ y + scale n * s := by
    linarith [mul_le_mul_of_nonneg_left (neg_le_neg (le_abs_self R)) hr,
      mul_le_mul_of_nonneg_left hs hr]
  have hright : y + scale n * t ≤ y + cutoff α n / 2 := by
    linarith [mul_le_mul_of_nonneg_left (ht.trans (le_abs_self R)) hr]
  have hst' : y + scale n * s ≤ y + scale n * t :=
    add_le_add_left (mul_le_mul_of_nonneg_left hst hr) _
  have h := integral_retained_abs_le μ hJ hμ hK hr hc hw hcy hc1 hleft hright hst'
  calc
    |∫ o, cell y α z s t n o ∂observationLaw μ id| ≤
        ∫ o, |cell y α z s t n o| ∂observationLaw μ id := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := observationLaw μ id) (cell y α z s t n)
    _ ≤ 12 * K * scale n ^ 2 * (t - s) := h.trans_eq (by ring)

abbrev BrownianPair := DyadicNoise × DyadicNoise

def brownianProbability : ProbabilityMeasure BrownianPair :=
  ⟨dyadicNoiseMeasure.prod dyadicNoiseMeasure, inferInstance⟩

def brownianCell (σ s t : ℝ) (ω : BrownianPair) : ℝ :=
  σ * (LEANBM.twoSided continuousDyadic t ω - LEANBM.twoSided continuousDyadic s ω)

theorem brownianCell_kernel {d : ℕ} {s t : Fin d → ℝ}
    (hst : ∀ i, s i ≤ t i) (horder : ∀ i j, i < j → t i ≤ s j) (σ : ℝ) :
    LEANGAUSS.HasGaussianKernel (brownianProbability : Measure BrownianPair)
      (fun i => brownianCell σ (s i) (t i))
      (fun i j => if i = j then σ ^ 2 * (t i - s i) else 0) := by
  have hW := LEANGAUSS.twoSided_gaussian_kernel_of_increments
    measurable_continuousDyadic continuousDyadic_finiteIndependentIncrements
    (fun _ _ => continuousDyadic_increment_law)
  have h := hW.increment t s σ
  have heq (i j : Fin d) :
      (if i = j then σ ^ 2 * (t i - s i) else 0) =
        σ ^ 2 * (LEANGAUSS.brownianCov (t i) (t j) -
          LEANGAUSS.brownianCov (t i) (s j) - LEANGAUSS.brownianCov (s i) (t j) +
          LEANGAUSS.brownianCov (s i) (s j)) := by
    unfold LEANGAUSS.brownianCov
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      rw [sub_self, sub_self, abs_zero,
        abs_of_nonneg (sub_nonneg.mpr (hst i)), abs_of_nonpos (sub_nonpos.mpr (hst i))]
      ring
    · rw [if_neg hij]
      rcases lt_or_gt_of_ne hij with hl | hl
      · have ho := horder i j hl
        rw [abs_of_nonpos (sub_nonpos.mpr (ho.trans (hst j))),
          abs_of_nonpos (sub_nonpos.mpr ho),
          abs_of_nonpos (sub_nonpos.mpr ((hst i).trans (ho.trans (hst j)))),
          abs_of_nonpos (sub_nonpos.mpr ((hst i).trans ho))]
        ring
      · have ho := horder j i hl
        rw [abs_of_nonneg (sub_nonneg.mpr ((hst j).trans (ho.trans (hst i)))),
          abs_of_nonneg (sub_nonneg.mpr (ho.trans (hst i))),
          abs_of_nonneg (sub_nonneg.mpr ho),
          abs_of_nonneg (sub_nonneg.mpr ((hst j).trans ho))]
        ring
  simpa only [← heq] using h

private theorem map_eq_of_ae_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : ProbabilityMeasure Ω) {f g : Ω → E}
    (hf : AEMeasurable f (P : Measure Ω)) (hg : AEMeasurable g (P : Measure Ω))
    (h : f =ᵐ[(P : Measure Ω)] g) : P.map hf = P.map hg :=
  Subtype.ext (Measure.map_congr h)

private theorem map_map_eq {Ω E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : ProbabilityMeasure Ω) {f : Ω → E} {g : E → F}
    (hf : Measurable f) (hg : Measurable g) :
    (P.map hf.aemeasurable).map hg.aemeasurable =
      P.map (hg.comp hf).aemeasurable :=
  Subtype.ext (Measure.map_map hg hf)

/-- Joint convergence of retained-score increments on a fixed ordered mesh.
The only asymptotic inputs are the single-observation signed mean and
uncentered second moment. The target is the constructed Brownian window. -/
theorem tendsto_retained_increments (d : Observation) (μ : Measure (LEANMIX.Schedule 1))
    [IsProbabilityMeasure μ] {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K)
    {y α z σ : ℝ} (hy : 0 < y) (hy' : y < 1) (hα : 0 < α)
    {R m : ℕ} {s t : Fin m → ℝ}
    (hs : ∀ j, -(R : ℝ) ≤ s j) (ht : ∀ j, t j ≤ R)
    (hst : ∀ j, s j ≤ t j) (horder : ∀ i j, i < j → t i ≤ s j)
    (hmean : ∀ j, Tendsto (fun n : ℕ => (n : ℝ) *
        ∫ o, cell y α z (s j) (t j) n o ∂observationLaw μ id)
        atTop (𝓝 (σ ^ 2 / 2 * ((t j - z) ^ 2 - (s j - z) ^ 2))))
    (hsecond : ∀ j, Tendsto (fun n : ℕ => (n : ℝ) *
        ∫ o, cell y α z (s j) (t j) n o ^ 2 ∂observationLaw μ id)
        atTop (𝓝 (σ ^ 2 * (t j - s j)))) :
    Tendsto (fun n => (rowProbability d μ inferInstance n).map
      (measurable_pi_lambda _ (fun j => (measurable_retainedOracle y α z R n (t j)).sub
        (measurable_retainedOracle y α z R n (s j)))).aemeasurable) atTop
      (𝓝 (brownianProbability.map (measurable_pi_lambda _ (fun j =>
        (LEANG5.oracleScore_measurable measurable_continuousDyadic σ z (t j)).sub
        (LEANG5.oracleScore_measurable measurable_continuousDyadic σ z (s j)))).aemeasurable)) := by
  classical
  let P := rowProbability d μ inferInstance
  let Q := brownianProbability
  let g n j := cell y α z (s j) (t j) n
  let Good (n : ℕ) : Prop := 1 < (n : ℝ) ∧
    (0 < cutoff α n ∧ cutoff α n ≤ y ∧ cutoff α n ≤ 1 - y ∧
      |LEANINT.testLevel y z n - y| ≤ cutoff α n / 2 ∧
      scale n * |(R : ℝ)| < cutoff α n / 2) ∧
    ∀ a b : ℝ, -(R : ℝ) ≤ a → a ≤ b → b ≤ R →
      |∫ o, cell y α z a b n o ∂observationLaw μ id| ≤ 12 * K * scale n ^ 2 * (b - a)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hgood : ∀ᶠ n in atTop, Good n :=
    (hn.eventually_gt_atTop 1).and
      ((eventually_cutoff_geometry hy hy' hα).and (cell_mean_bound μ hJ hμ hK hy hy' hα))
  let M n (i : Fin n) (ω : Outcomes) (j : Fin m) :=
    if Good n then g n j (samplePrefix n ω i) else 0
  let C n (o : Observation) (j : Fin m) := if Good n then g n j o else 0
  have hC n : Measurable (C n) := by
    apply measurable_pi_lambda
    intro j
    by_cases h : Good n
    · simpa only [C, if_pos h] using measurable_cell y α z (s j) (t j) n
    · simp only [C, if_neg h, measurable_const]
  have hm n (i : Fin n) : Measurable (M n i) :=
    (hC n).comp ((measurable_pi_apply i).comp (measurable_prefix n))
  have hind n : iIndepFun (M n) (P n : Measure Outcomes) :=
    (row_coordinates_independent d μ n).comp (fun _ => C n) (fun _ => hC n)
  let ζ n := if Good n then 2 * scale n / cutoff α n else 0
  let b n := 12 * |K| * (2 * R) * scale n ^ 2
  have hr n : 0 ≤ scale n := inv_nonneg.mpr (Real.rpow_nonneg
    (mul_nonneg (by positivity) (Real.log_natCast_nonneg n)) _)
  have hζ n : 0 ≤ ζ n := by
    by_cases h : Good n
    · simpa only [ζ, if_pos h] using
        div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hr n)) h.2.1.1.le
    · simp [ζ, h]
  have hζlim : Tendsto ζ atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hα).comp (Real.tendsto_log_atTop.comp hn)).const_mul 2
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hgood] with n hn'
    have hl := Real.log_pos hn'.1
    have hr' : scale n ≠ 0 := (inv_pos.mpr (Real.rpow_pos_of_pos
      (mul_pos (zero_lt_one.trans hn'.1) hl) (1 / 3 : ℝ))).ne'
    change 2 * Real.log n ^ (-α) = (if Good n then 2 * scale n / cutoff α n else 0)
    rw [if_pos hn', cutoff, Real.rpow_neg hl.le]
    field_simp [hr', (Real.rpow_pos_of_pos hl α).ne']
    ring
  have hleft n (h : Good n) : y - cutoff α n ≤ y - scale n * R := by
    linarith [h.2.1.2.2.2.2, mul_le_mul_of_nonneg_left (le_abs_self (R : ℝ)) (hr n), h.2.1.1]
  have hright n (h : Good n) j : y + scale n * t j < y + cutoff α n := by
    linarith [h.2.1.2.2.2.2,
      mul_le_mul_of_nonneg_left ((ht j).trans (le_abs_self (R : ℝ))) (hr n), h.2.1.1]
  have hM n i j : ∀ᵐ ω ∂(P n : Measure Outcomes), |M n i ω j| ≤ ζ n := by
    apply ae_of_all
    intro ω
    by_cases h : Good n
    · simpa only [M, ζ, if_pos h, g, cell] using
        retained_bound (a := y + scale n * s j) (b := y + scale n * t j)
          (hr n) h.2.1.1 h.2.1.2.2.2.1 h.2.1.2.1 h.2.1.2.2.1
          (visitPair (samplePrefix n ω i).1) (samplePrefix n ω i).2
    · simp [M, ζ, h]
  have hex n i j l (hjl : j ≠ l) :
      ∀ᵐ ω ∂(P n : Measure Outcomes), M n i ω j * M n i ω l = 0 := by
    apply ae_of_all
    intro ω
    by_cases h : Good n
    · have ha a : y - cutoff α n ≤ y + scale n * s a :=
        (hleft n h).trans (by linarith [mul_le_mul_of_nonneg_left (hs a) (hr n)])
      have hc a : y + scale n * s a ≤ y + scale n * t a :=
        add_le_add_left (mul_le_mul_of_nonneg_left (hst a) (hr n)) _
      have hz a e (hae : a < e) :
          g n a (samplePrefix n ω i) * g n e (samplePrefix n ω i) = 0 :=
        retained_disjoint_mul (ha a)
          (add_le_add_left (mul_le_mul_of_nonneg_left (horder a e hae) (hr n)) _)
          (hc a) (hc e) (hright n h e) _ _
      rcases lt_or_gt_of_ne hjl with hlt | hlt
      · simpa only [M, if_pos h] using hz j l hlt
      · simpa only [M, if_pos h, mul_comm] using hz l j hlt
    · simp [M, h]
  have hbn n : 0 ≤ b n := by dsimp [b]; positivity
  have hbSize : Tendsto (fun n : ℕ => (n : ℝ) * b n ^ 2) atTop (𝓝 0) := by
    have h := LEANG4.centering_scale_vanish.const_mul ((12 * |K| * (2 * (R : ℝ))) ^ 2)
    rw [mul_zero] at h
    apply h.congr
    intro n
    change (12 * |K| * (2 * (R : ℝ))) ^ 2 * ((n : ℝ) * scale n ^ 4) = _
    dsimp [b]
    ring
  have hi n (i : Fin n) j (h : Good n) :
      (∫ ω, M n i ω j ∂(P n : Measure Outcomes)) = ∫ o, g n j o ∂observationLaw μ id := by
    simpa only [M, if_pos h] using cell_integral d μ n i (g n j) (measurable_cell ..)
  have hfirst n i j : |∫ ω, M n i ω j ∂(P n : Measure Outcomes)| ≤ b n := by
    by_cases h : Good n
    · rw [hi n i j h]
      have hwidth : t j - s j ≤ 2 * (R : ℝ) := by linarith [ht j, hs j]
      calc
        _ ≤ 12 * K * scale n ^ 2 * (t j - s j) := h.2.2 _ _ (hs j) (hst j) (ht j)
        _ ≤ (12 * |K| * scale n ^ 2) * (2 * R) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self K) (by norm_num))
              (sq_nonneg _)) hwidth (sub_nonneg.mpr (hst j)) (by positivity)
        _ = b n := by dsimp [b]; ring
    · simpa only [M, if_neg h, integral_zero, abs_zero] using hbn n
  let v (j : Fin m) := Real.toNNReal (σ ^ 2 * (t j - s j))
  have hv j : (v j : ℝ) = σ ^ 2 * (t j - s j) :=
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr (hst j)))
  have hvar j : Tendsto (fun n => ∑ i, ∫ ω, M n i ω j ^ 2 ∂(P n : Measure Outcomes))
      atTop (𝓝 (v j : ℝ)) := by
    rw [hv]
    apply (hsecond j).congr'
    filter_upwards [hgood] with n h
    have hh (i : Fin n) :
        (∫ ω, M n i ω j ^ 2 ∂(P n : Measure Outcomes)) =
          ∫ o, g n j o ^ 2 ∂observationLaw μ id := by
      have hg : Measurable (g n j) := measurable_cell y α z (s j) (t j) n
      have hsq : Measurable (fun o => g n j o ^ 2) := by
        simpa only [pow_two] using hg.mul hg
      simpa only [M, if_pos h] using cell_integral d μ n i _ hsq
    simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hB := brownianCell_kernel hst horder σ
  have hgau (a : Fin m → ℝ) :
      charFun ((Q : Measure BrownianPair).map
        (fun ω => ∑ j, a j * brownianCell σ (s j) (t j) ω)) 1 =
        Complex.exp (-(↑(∑ j, a j ^ 2 * (v j : ℝ)) : ℂ) / 2) := by
    have hchar := hB.2 (Fin m) id a
    simp only [id_eq] at hchar
    change charFun ((brownianProbability : Measure BrownianPair).map
      (fun ω => ∑ j, a j * brownianCell σ (s j) (t j) ω)) 1 = _
    rw [hchar]
    have hsums : (∑ i, ∑ j, a i * a j * (if i = j then σ ^ 2 * (t i - s i) else 0)) =
        ∑ j, a j ^ 2 * (v j : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [hv, pow_two]
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    rw [hsums]
  let drift (n : ℕ) j := (n : ℝ) * ∫ o, g n j o ∂observationLaw μ id
  let D j := σ ^ 2 / 2 * ((t j - z) ^ 2 - (s j - z) ^ 2)
  obtain ⟨hmn, hm₀, hlim⟩ := LEANFCLT3.tendsto_finite_trace_of_exclusive_marks
    P Q M hm hind hζ hζlim hM hex hbn hbSize hfirst v hvar hB.1 hgau
    (WithLp.equiv 2 _) (PiLp.continuous_equiv 2 _) (drift := drift) (limitDrift := D) hmean
  have htarget (ω : BrownianPair) :
      (fun j => brownianCell σ (s j) (t j) ω) + D =
        fun j => LEANG5.oracleScore (B := continuousDyadic) σ z ω (t j) -
          LEANG5.oracleScore (B := continuousDyadic) σ z ω (s j) := by
    funext j
    change _ + D j = _
    unfold brownianCell LEANG5.oracleScore D
    ring
  have hsample n (h : Good n) (ω : Outcomes) :
      (fun j => ∑ i, (M n i ω j - ∫ x, M n i x j ∂(P n : Measure Outcomes))) + drift n =
        fun j => retainedOracle y α z R n ω (t j) - retainedOracle y α z R n ω (s j) := by
    funext j
    change (∑ i, (M n i ω j - ∫ x, M n i x j ∂(P n : Measure Outcomes))) + drift n j = _
    rw [Finset.sum_sub_distrib]
    simp_rw [fun i => hi n i j h]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, drift,
      sub_add_cancel, M, if_pos h]
    exact (oracle_increment (samplePrefix n ω) (hr n) (hleft n h) (hs j) (hst j)
      (hright n h j)).symm
  have hlimTarget : Q.map hm₀.aemeasurable = brownianProbability.map
      (measurable_pi_lambda _ (fun j =>
        (LEANG5.oracleScore_measurable measurable_continuousDyadic σ z (t j)).sub
        (LEANG5.oracleScore_measurable measurable_continuousDyadic σ z (s j)))).aemeasurable := by
    apply map_eq_of_ae_eq
    exact ae_of_all _ fun ω => by simpa only [Equiv.apply_symm_apply] using htarget ω
  rw [hlimTarget] at hlim
  apply hlim.congr'
  filter_upwards [hgood] with n h
  apply map_eq_of_ae_eq
  exact ae_of_all _ (hsample n h)

private theorem prefixReadout_differences {I : Type} {m : ℕ}
    (cut : I → Fin (m + 1)) (w : Fin (m + 1) → ℝ) (i : I) :
    LEANFCLT3.prefixReadout cut (fun j : Fin m => w j.succ - w j.castSucc) i =
      w (cut i) - w 0 := by
  let u (k : ℕ) := if hk : k < m + 1 then w ⟨k, hk⟩ else 0
  have hsum (k : ℕ) : ∑ j ∈ Finset.range k, (u (j + 1) - u j) = u k - u 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  let f (j : ℕ) := if j < (cut i : ℕ) then u (j + 1) - u j else 0
  have hcut : (cut i : ℕ) ≤ m := Nat.le_of_lt_succ (cut i).isLt
  calc
    _ = ∑ j : Fin m, f j := by
      unfold LEANFCLT3.prefixReadout
      apply Finset.sum_congr rfl
      intro j _
      have h₁ : (j : ℕ) + 1 < m + 1 := j.succ.isLt
      have h₂ : (j : ℕ) < m + 1 := j.castSucc.isLt
      simp only [f, u, dif_pos h₁, dif_pos h₂]
      rfl
    _ = ∑ j ∈ Finset.range (cut i : ℕ), f j := by
      rw [Fin.sum_univ_eq_sum_range]
      exact (Finset.sum_subset (Finset.range_mono hcut)
        (fun j _ hj => if_neg (fun h => hj (Finset.mem_range.mpr h)))).symm
    _ = w (cut i) - w 0 := by
      calc
        _ = ∑ j ∈ Finset.range (cut i : ℕ), (u (j + 1) - u j) :=
          Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj))
        _ = _ := by rw [hsum]; simp [u, (cut i).isLt]

/-- Unordered, repeated, and boundary trace queries use the same limit.
The grid is the ordered set of requested times together with the anchor. -/
theorem tendsto_retained_traces (d : Observation) (μ : Measure (LEANMIX.Schedule 1))
    [IsProbabilityMeasure μ] {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K)
    {y α z σ : ℝ} (hy : 0 < y) (hy' : y < 1) (hα : 0 < α)
    (R : ℕ)
    (hmean : ∀ s t : ℝ, -(R : ℝ) ≤ s → s ≤ t → t ≤ R →
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, cell y α z s t n o ∂observationLaw μ id)
        atTop (𝓝 (σ ^ 2 / 2 * ((t - z) ^ 2 - (s - z) ^ 2))))
    (hsecond : ∀ s t : ℝ, -(R : ℝ) ≤ s → s ≤ t → t ≤ R →
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, cell y α z s t n o ^ 2 ∂observationLaw μ id)
        atTop (𝓝 (σ ^ 2 * (t - s))))
    {I : Type} [Fintype I] (q : I → LEANG4.Window (R : ℝ)) :
    Tendsto (fun n => (rowProbability d μ inferInstance n).map
      (measurable_pi_lambda _ (fun i =>
        measurable_retainedOracle y α z R n (q i))).aemeasurable) atTop
      (𝓝 (brownianProbability.map (measurable_pi_lambda _ (fun i =>
        (LEANG5.oracleScore_measurable measurable_continuousDyadic σ z (q i)).sub
        (LEANG5.oracleScore_measurable measurable_continuousDyadic σ z (-(R : ℝ))))).aemeasurable)) := by
  classical
  let G := insert (-(R : ℝ)) (Finset.univ.image fun i => (q i : ℝ))
  have hG₀ : -(R : ℝ) ∈ G := Finset.mem_insert_self ..
  have hG i : (q i : ℝ) ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hwin : ∀ x ∈ G, x ∈ Icc (-(R : ℝ)) (R : ℝ) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) R]⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (q i).property
  let m := G.card - 1
  have hcard : G.card = m + 1 := by
    have := Finset.card_pos.mpr ⟨_, hG₀⟩
    dsimp [m]
    omega
  let E := G.orderIsoOfFin hcard
  let u (j : Fin (m + 1)) : ℝ := E j
  have hu j : u j ∈ Icc (-(R : ℝ)) (R : ℝ) := hwin _ (E j).property
  have hum : Monotone u := fun _ _ hj => E.monotone hj
  have hzero : u 0 = -(R : ℝ) := by
    apply le_antisymm _ (hu 0).1
    calc
      u 0 ≤ u (E.symm ⟨-(R : ℝ), hG₀⟩) := hum (Fin.zero_le _)
      _ = _ := congrArg Subtype.val (E.apply_symm_apply _)
  let cut (i : I) := E.symm ⟨q i, hG i⟩
  have hcut i : u (cut i) = q i := congrArg Subtype.val (E.apply_symm_apply _)
  let s (j : Fin m) := u j.castSucc
  let t (j : Fin m) := u j.succ
  have hst (j : Fin m) : s j ≤ t j := hum (by
    change (j : ℕ) ≤ (j : ℕ) + 1
    omega)
  have horder (i j : Fin m) (h : i < j) : t i ≤ s j := hum (by
    change (i : ℕ) + 1 ≤ (j : ℕ)
    exact h)
  have hlim := tendsto_retained_increments d μ hJ hμ hK hy hy' hα
    (fun j => (hu j.castSucc).1) (fun j => (hu j.succ).2) hst horder
    (fun j => hmean _ _ (hu j.castSucc).1 (hst j) (hu j.succ).2)
    (fun j => hsecond _ _ (hu j.castSucc).1 (hst j) (hu j.succ).2)
  let read := LEANFCLT3.prefixReadout cut
  have hread : Continuous read := LEANFCLT3.continuous_prefixReadout cut
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hread
  have heq (F : ℝ → ℝ) :
      read (fun j => F (t j) - F (s j)) = fun i => F (q i) - F (-(R : ℝ)) := by
    funext i
    simpa only [read, t, s, Function.comp_apply, hcut, hzero] using
      prefixReadout_differences cut (F ∘ u) i
  have hanchor n (ω : Outcomes) : retainedOracle y α z R n ω (-(R : ℝ)) = 0 :=
    oracle_left_anchor ..
  convert hmap using 1
  · funext n
    rw [map_map_eq _ (measurable_pi_lambda _ (fun j =>
      (measurable_retainedOracle y α z R n (t j)).sub (measurable_retainedOracle y α z R n (s j))))
      hread.measurable]
    apply map_eq_of_ae_eq
    exact ae_of_all _ fun ω => by
      simpa only [Function.comp_apply, hanchor, sub_zero] using
        (heq (retainedOracle y α z R n ω)).symm
  · congr 1
    rw [map_map_eq _ (measurable_pi_lambda _ (fun j =>
      (LEANG5.oracleScore_measurable measurable_continuousDyadic σ z (t j)).sub
      (LEANG5.oracleScore_measurable measurable_continuousDyadic σ z (s j)))) hread.measurable]
    apply map_eq_of_ae_eq
    exact ae_of_all _ fun ω =>
      (heq (LEANG5.oracleScore (B := continuousDyadic) σ z ω)).symm

local instance (R : ℕ) : MeasurableSpace C(LEANG4.Window (R : ℝ), ℝ) := borel _
local instance (R : ℕ) : BorelSpace C(LEANG4.Window (R : ℝ), ℝ) := ⟨rfl⟩

/-- The anchored Brownian score is a measurable random continuous function.
Countably many evaluations determine it by continuity. -/
theorem measurable_brownian_window (R : ℕ) (σ z : ℝ) :
    ∃ X : BrownianPair → C(LEANG4.Window (R : ℝ), ℝ), Measurable X ∧
      ∀ ω t, X ω t = LEANG5.oracleScore (B := continuousDyadic) σ z ω t -
        LEANG5.oracleScore (B := continuousDyadic) σ z ω (-(R : ℝ)) := by
  classical
  let W := LEANG4.Window (R : ℝ)
  let F (ω : BrownianPair) := LEANG5.oracleScore (B := continuousDyadic) σ z ω
  have hF (ω : BrownianPair) : Continuous (F ω) := by
    unfold F LEANG5.oracleScore
    have hW := LEANBM.continuous_twoSided
      (continuous_continuousDyadic ω.1) (continuous_continuousDyadic ω.2)
    fun_prop
  let X (ω : BrownianPair) : C(W, ℝ) :=
    ⟨fun t => F ω t - F ω (-(R : ℝ)),
      ((hF ω).comp continuous_subtype_val).sub continuous_const⟩
  refine ⟨X, ?_, fun _ _ => rfl⟩
  obtain ⟨A, hA, hd⟩ := TopologicalSpace.exists_countable_dense W
  letI : Countable A := hA.to_subtype
  let eval (f : C(W, ℝ)) (a : A) := f a.val
  have heval : Continuous eval := continuous_pi fun a => LEANFCLT3.continuous_windowEval a.val
  have hinj : Function.Injective eval := by
    intro f g h
    apply ContinuousMap.ext
    intro t
    have hc : IsClosed {x : W | f x = g x} := isClosed_eq f.continuous g.continuous
    have hsub : A ⊆ {x : W | f x = g x} := fun a ha => congrFun h ⟨a, ha⟩
    exact closure_minimal hsub hc (hd t)
  apply (heval.measurableEmbedding hinj).measurable_comp_iff.mp
  apply measurable_pi_lambda
  intro a
  exact (LEANG5.oracleScore_measurable measurable_continuousDyadic σ z a.val).sub
    (LEANG5.oracleScore_measurable measurable_continuousDyadic σ z (-(R : ℝ)))

/-- The exact integration endpoint from two single-observation moment
limits and the mesh estimate for the retained scores. -/
theorem windowLimit_of_cell_moments_and_mesh
    (d : Observation) (μ : Measure (LEANMIX.Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K)
    {y α z σ : ℝ} (hy : 0 < y) (hy' : y < 1) (hα : 0 < α)
    (R : ℕ)
    (hmean : ∀ s t : ℝ, -(R : ℝ) ≤ s → s ≤ t → t ≤ R →
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, cell y α z s t n o ∂observationLaw μ id)
        atTop (𝓝 (σ ^ 2 / 2 * ((t - z) ^ 2 - (s - z) ^ 2))))
    (hsecond : ∀ s t : ℝ, -(R : ℝ) ≤ s → s ≤ t → t ≤ R →
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, cell y α z s t n o ^ 2 ∂observationLaw μ id)
        atTop (𝓝 (σ ^ 2 * (t - s))))
    (hmesh : ∀ a > 0, ∃ C ≥ (0 : ℝ), ∀ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ n in atTop,
      (rowProbability d μ inferInstance n : Measure Outcomes)
        (LEANFCLT3.oscFailure
          (fun ω (s : LEANG4.Window (R : ℝ)) => retainedOracle y α z R n ω s) r a) ≤
        ENNReal.ofReal (C * (r + (Real.log n ^ (-α)) ^ 2))) :
    WindowLimit (rowProbability d μ inferInstance) brownianProbability R
      (LEANG5.oracleScore (B := continuousDyadic) σ z) (retainedOracle y α z R) := by
  refine ⟨measurable_retainedOracle y α z R, bounded_retainedOracle y α z R, ?_, ?_⟩
  · obtain ⟨X, hX, hmatch⟩ := measurable_brownian_window R σ z
    refine ⟨X, hX, ae_of_all _ hmatch, ?_⟩
    intro I _ q
    have ht := tendsto_retained_traces d μ hJ hμ hK hy hy' hα R hmean hsecond q
    convert ht using 1
    congr 1
    apply map_eq_of_ae_eq
    exact ae_of_all _ fun ω => funext fun i => hmatch ω (q i)
  · exact LEANFCLT3.osc_control_of_vanishing_mesh_bound _
      (fun n ω (s : LEANG4.Window (R : ℝ)) => retainedOracle y α z R n ω s)
      ((tendsto_rpow_neg_atTop hα).comp (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))) hmesh

#print axioms cutoff_bias_scale_vanish
#print axioms tendsto_log_inv_cutoff
#print axioms windowLimit_of_cell_moments_and_mesh
#print axioms measurable_brownian_window
#print axioms tendsto_retained_traces
#print axioms tendsto_retained_increments
#print axioms measurable_cell
#print axioms row_coordinate_law
#print axioms row_coordinates_independent
#print axioms cell_integral
#print axioms cell_mean_bound
#print axioms brownianCell_kernel

#print axioms measurable_retainedOracle
#print axioms bounded_retainedOracle
#print axioms eventually_cutoff_geometry

end

end GW.LEANI1
