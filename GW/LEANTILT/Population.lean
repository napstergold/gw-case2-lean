import GW.LEANANN.Annular
import GW.LEANP11.Bracketing

open Set MeasureTheory Filter
open scoped Interval Topology

namespace GW.LEANTILT

/-- The two orientations of the quantile-scale error in the population tilt. -/
def foldedError (F : ℝ → ℝ) (y d : ℝ) : ℝ :=
  (F (y + d) - (y + d)) + (F (y - d) - (y - d))

def foldedRow (J : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (y d : ℝ) : ℝ :=
  J y (y + d) * (F (y + d) - (y + d)) +
    J y (y - d) * (F (y - d) - (y - d))

/-- Sharp signed population moment at the retained radius. -/
noncomputable def radialTilt (q : ℝ → ℝ) (D s : ℝ) : ℝ :=
  ∫ d in s..D, q d / d

/-- Normalized annular score average with the positive half of the bump. -/
noncomputable def annularAverage (φ e : ℝ → ℝ) (D u : ℝ) : ℝ :=
  (∫ d in (0 : ℝ)..D, e d * φ (d / u)) / u

/-- Fold the two sharp population integrals by a translation and a reflection. -/
theorem radialTilt_eq_exterior (J : ℝ → ℝ → ℝ) (F : ℝ → ℝ) {y s D : ℝ}
    (hs : 0 < s) (hsD : s ≤ D)
    (hplus : IntervalIntegrable
      (fun d => J y (y + d) * (F (y + d) - (y + d)) / d) volume s D)
    (hminus : IntervalIntegrable
      (fun d => J y (y - d) * (F (y - d) - (y - d)) / d) volume s D) :
    radialTilt (foldedRow J F y) D s =
      (∫ v in y + s..y + D, J y v * (F v - v) / |v - y|) +
        ∫ v in y - D..y - s, J y v * (F v - v) / |v - y| := by
  unfold radialTilt foldedRow
  simp only [add_div]
  rw [intervalIntegral.integral_add hplus hminus]
  let g := fun v => J y v * (F v - v) / |v - y|
  rw [← intervalIntegral.integral_comp_add_left g y,
    ← intervalIntegral.integral_comp_sub_left g y]
  congr 1
  · apply intervalIntegral.integral_congr
    intro d hd
    rw [uIcc_of_le hsD] at hd
    dsimp [g]
    rw [show y + d - y = d by ring, abs_of_pos (hs.trans_le hd.1)]
  · apply intervalIntegral.integral_congr
    intro d hd
    rw [uIcc_of_le hsD] at hd
    dsimp [g]
    rw [show y - d - y = -d by ring, abs_neg, abs_of_pos (hs.trans_le hd.1)]

private theorem integrableOn_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (hμ : μ s < ⊤)
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x ∈ s, |f x| ≤ M) :
    IntegrableOn f s μ := by
  apply ((integrableOn_const (C := M)).2 (Or.inr hμ)).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := μ) hs] with x hx
  simpa only [Real.norm_eq_abs] using hM x hx

private theorem intervalIntegrable_quotient {q : ℝ → ℝ} {s S D M : ℝ}
    (hq : Measurable q) (hM : ∀ d ∈ Icc (0 : ℝ) D, |q d| ≤ M)
    (hs : 0 < s) (hsS : s ≤ S) (hSD : S ≤ D) :
    IntervalIntegrable (fun d => q d / d) volume s S := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hsS]
  apply integrableOn_bounded measurableSet_Icc measure_Icc_lt_top (hq.div measurable_id)
  intro d hd
  change |q d / d| ≤ M / s
  rw [abs_div, abs_of_pos (hs.trans_le hd.1)]
  exact (div_le_div_of_nonneg_right (hM d ⟨hs.le.trans hd.1, hd.2.trans hSD⟩)
    (hs.trans_le hd.1).le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hM s ⟨hs.le, hsS.trans hSD⟩))
      hs hd.1)

/-- The row differs from the frozen diagonal times the folded error by
one power of the radius. Both orientations contribute with the same sign. -/
theorem foldedRow_replacement {J : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {y d K Δ : ℝ}
    (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hed₁ : |F (y + d) - (y + d)| ≤ Δ) (hed₂ : |F (y - d) - (y - d)| ≤ Δ)
    (hJ₁ : |J y (y + d) - J y y| ≤ K * d)
    (hJ₂ : |J y (y - d) - J y y| ≤ K * d) :
    |foldedRow J F y d - J y y * foldedError F y d| ≤ 2 * K * Δ * d := by
  unfold foldedRow foldedError
  rw [show J y (y + d) * (F (y + d) - (y + d)) +
      J y (y - d) * (F (y - d) - (y - d)) -
      J y y * (F (y + d) - (y + d) + (F (y - d) - (y - d))) =
      (J y (y + d) - J y y) * (F (y + d) - (y + d)) +
        (J y (y - d) - J y y) * (F (y - d) - (y - d)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have hi₁ := mul_le_mul hJ₁ hed₁ (abs_nonneg _) (mul_nonneg hK hd)
  have hi₂ := mul_le_mul hJ₂ hed₂ (abs_nonneg _) (mul_nonneg hK hd)
  linarith only [hi₁, hi₂, show K * d * Δ + K * d * Δ = 2 * K * Δ * d by ring]

private theorem bump_bounded {φ : ℝ → ℝ} (hφ : LEANANN.RadialBump φ) :
    ∃ B ≥ 0, ∀ x, |φ x| ≤ B := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hφ.continuous.continuousOn
  refine ⟨φ x, hφ.nonneg x, fun z => ?_⟩
  rw [abs_of_nonneg (hφ.nonneg z)]
  by_cases hz : z ∈ Icc (1 : ℝ) 2
  · exact hmax hz
  · rw [hφ.zero_off_band z (by
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      exact hz.imp le_of_lt le_of_lt)]
    exact hφ.nonneg x

/-- The folded annular average equals the manuscript's centered-space
integral with the even extension of the positive-half bump. -/
theorem annularAverage_eq_window {F φ : ℝ → ℝ} {y D u M : ℝ}
    (hφ : LEANANN.RadialBump φ) (hF : Measurable F) (hD : 0 ≤ D)
    (hM : ∀ v, |v - y| ≤ D → |F v - v| ≤ M) :
    annularAverage φ (foldedError F y) D u =
      (∫ v in y - D..y + D, (F v - v) * φ (|v - y| / u)) / u := by
  let g := fun v => (F v - v) * φ (|v - y| / u)
  let plus := fun d => (F (y + d) - (y + d)) * φ (d / u)
  let minus := fun d => (F (y - d) - (y - d)) * φ (d / u)
  have hgplus : (∫ d in (0 : ℝ)..D, plus d) = ∫ v in y..y + D, g v := by
    refine Eq.trans (b := ∫ d in (0 : ℝ)..D, g (y + d))
      (intervalIntegral.integral_congr ?_) ?_
    swap
    · simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a := 0) (b := D) g y
    intro d hd
    rw [uIcc_of_le hD] at hd
    simp only [g, plus, show y + d - y = d by ring, abs_of_nonneg hd.1]
  have hgminus : (∫ d in (0 : ℝ)..D, minus d) = ∫ v in y - D..y, g v := by
    refine Eq.trans (b := ∫ d in (0 : ℝ)..D, g (y - d))
      (intervalIntegral.integral_congr ?_) ?_
    swap
    · simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left (a := 0) (b := D) g y
    intro d hd
    rw [uIcc_of_le hD] at hd
    simp only [g, minus, show y - d - y = -d by ring, abs_neg, abs_of_nonneg hd.1]
  obtain ⟨C, hC, hφC⟩ := bump_bounded hφ
  have hg : IntervalIntegrable g volume (y - D) (y + D) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : y - D ≤ y + D)]
    apply integrableOn_bounded measurableSet_Icc measure_Icc_lt_top
      ((hF.sub measurable_id).mul (hφ.continuous.measurable.comp
        ((measurable_id.sub_const y).abs.div_const u)))
    intro v hv
    change |(F v - v) * φ (|v - y| / u)| ≤ M * C
    rw [abs_mul]
    exact mul_le_mul (hM v (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩))
      (hφC _) (abs_nonneg _) ((abs_nonneg _).trans (hM y (by simpa using hD)))
  have hgp := hg.mono_set (show uIcc y (y + D) ⊆ uIcc (y - D) (y + D) by
    rw [uIcc_of_le (by linarith : y ≤ y + D), uIcc_of_le (by linarith : y - D ≤ y + D)]
    exact Icc_subset_Icc_left (by linarith))
  have hgm := hg.mono_set (show uIcc (y - D) y ⊆ uIcc (y - D) (y + D) by
    rw [uIcc_of_le (by linarith : y - D ≤ y), uIcc_of_le (by linarith : y - D ≤ y + D)]
    exact Icc_subset_Icc_right (by linarith))
  have hiPlus : IntervalIntegrable plus volume 0 D := by
    have hi := hgp.comp_add_left y
    simp only [add_sub_cancel_left, sub_self] at hi
    apply hi.congr
    rw [uIoc_of_le hD]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with d hd
    simp only [g, plus, Function.comp_apply, show y + d - y = d by ring, abs_of_pos hd.1]
  have hiMinus : IntervalIntegrable minus volume 0 D := by
    have hi := hgm.symm.comp_sub_left y
    simp only [sub_sub_cancel, sub_self] at hi
    apply hi.congr
    rw [uIoc_of_le hD]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with d hd
    simp only [g, minus, Function.comp_apply, show y - d - y = -d by ring, abs_neg, abs_of_pos hd.1]
  unfold annularAverage foldedError
  simp only [add_mul]
  rw [intervalIntegral.integral_add hiPlus hiMinus, hgplus, hgminus, add_comm,
    intervalIntegral.integral_add_adjacent_intervals hgm hgp]

private theorem continuousOn_annularAverage {φ e : ℝ → ℝ} {D M : ℝ} (hD : 0 ≤ D)
    (hφ : LEANANN.RadialBump φ) (he : Measurable e)
    (hM : ∀ d ∈ Icc (0 : ℝ) D, |e d| ≤ M) :
    ContinuousOn (annularAverage φ e D) (Ioi 0) := by
  obtain ⟨B, hB, hφB⟩ := bump_bounded hφ
  apply ContinuousOn.div _ continuousOn_id (fun _ hx => (mem_Ioi.mp hx).ne')
  intro u hu
  apply intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ => M * B)
  · exact Eventually.of_forall fun v =>
      (he.mul (hφ.continuous.measurable.comp (measurable_id.div_const v))).aestronglyMeasurable
  · exact Eventually.of_forall fun v => ae_of_all _ fun d hd => by
      rw [uIoc_of_le hD] at hd
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM d (Ioc_subset_Icc_self hd)) (hφB _) (abs_nonneg _)
        ((abs_nonneg _).trans (hM d (Ioc_subset_Icc_self hd)))
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun d _ =>
      (continuousWithinAt_const.mul (hφ.continuous.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.div continuousWithinAt_id (mem_Ioi.mp hu).ne')))

private theorem average_swap {φ e : ℝ → ℝ} {s S D M : ℝ}
    (hs : 0 < s) (hsS : s ≤ S) (hD : 0 ≤ D)
    (hφ : LEANANN.RadialBump φ) (he : Measurable e)
    (hM : ∀ d ∈ Icc (0 : ℝ) D, |e d| ≤ M) :
    (∫ u in s..S, annularAverage φ e D u / u) =
      (∫ d in (0 : ℝ)..D, e d * (∫ u in s..S, φ (d / u) / u ^ 2)) ∧
    IntegrableOn (fun d => e d * (∫ u in s..S, φ (d / u) / u ^ 2)) (Icc 0 D) := by
  obtain ⟨B, hB, hφB⟩ := bump_bounded hφ
  have hM₀ := (abs_nonneg _).trans (hM 0 ⟨le_rfl, hD⟩)
  let G := fun u d : ℝ => e d * (φ (d / u) / u ^ 2)
  have hG : IntegrableOn (Function.uncurry G) (Icc s S ×ˢ Icc 0 D)
      (volume.prod volume) := by
    apply integrableOn_bounded (measurableSet_Icc.prod measurableSet_Icc)
      (by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top)
    · exact (he.comp measurable_snd).mul
        ((hφ.continuous.measurable.comp (measurable_snd.div measurable_fst)).div
          (measurable_fst.pow_const _))
    · intro z hz
      have hsz : 0 < z.1 := hs.trans_le hz.1.1
      change |e z.2 * (φ (z.2 / z.1) / z.1 ^ 2)| ≤ M * (B / s ^ 2)
      rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hsz)]
      apply mul_le_mul (hM _ hz.2) _ (by positivity) hM₀
      exact (div_le_div_of_nonneg_right (hφB _) (by positivity)).trans
        (div_le_div_of_nonneg_left hB (by positivity)
          (pow_le_pow_left₀ hs.le hz.1.1 2))
  have hG' : Integrable (Function.uncurry G)
      ((volume.restrict (Icc s S)).prod (volume.restrict (Icc 0 D))) := by
    simpa only [IntegrableOn, ← Measure.prod_restrict] using hG
  have hinner (u : ℝ) :
      annularAverage φ e D u / u = ∫ d in (0 : ℝ)..D, G u d := by
    dsimp only [annularAverage, G]
    rw [div_div, ← intervalIntegral.integral_div]
    simp only [mul_div_assoc, pow_two]
  constructor
  · simp_rw [hinner]
    simp only [intervalIntegral.integral_of_le hsS, intervalIntegral.integral_of_le hD,
      ← integral_Icc_eq_integral_Ioc]
    rw [integral_integral_swap hG']
    simp only [Function.uncurry, G, integral_const_mul]
  · have hi := hG'.integral_prod_right
    simpa only [Function.uncurry, G, IntegrableOn, integral_const_mul, intervalIntegral.integral_of_le hsS,
      ← integral_Icc_eq_integral_Ioc] using hi

/-- Transport the actual sharp moment between radii. The only uses of the local
error bound are at the two cutoff bands and in the diagonal row replacement. -/
theorem sharp_radial_transport {φ e q : ℝ → ℝ} {s S D M N Δ K J₀ : ℝ}
    (hs : 0 < s) (hsS : s ≤ S) (hSD : 2 * S ≤ D)
    (hφ : LEANANN.RadialBump φ) (he : Measurable e) (hq : Measurable q)
    (hM : ∀ d ∈ Icc (0 : ℝ) D, |e d| ≤ M)
    (hN : ∀ d ∈ Icc (0 : ℝ) D, |q d| ≤ N)
    (hΔ : 0 ≤ Δ) (hK : 0 ≤ K)
    (heloc : ∀ d ∈ Icc s (2 * S), |e d| ≤ Δ)
    (hrow : ∀ d ∈ Icc s S, |q d - J₀ * e d| ≤ K * Δ * d) :
    |radialTilt q D s - radialTilt q D S -
      2 * J₀ * (∫ u in s..S, annularAverage φ e D u / u)| ≤
      K * Δ * (S - s) + |J₀| * (2 * Δ * Real.log 2) := by
  have hSpos := hs.trans_le hsS
  have hSD' : S ≤ D := by linarith
  have hD : 0 ≤ D := hs.le.trans (hsS.trans hSD')
  obtain ⟨hswap, hi⟩ := average_swap hs hsS hD hφ he hM
  have hqi := intervalIntegrable_quotient hq hN hs hsS hSD'
  have hei := intervalIntegrable_quotient he hM hs hsS hSD'
  have hsplit : radialTilt q D s - radialTilt q D S = ∫ d in s..S, q d / d := by
    unfold radialTilt
    rw [← intervalIntegral.integral_add_adjacent_intervals hqi
      (intervalIntegrable_quotient hq hN hSpos hSD' le_rfl), add_sub_cancel_right]
  have hrowint :
      |(∫ d in s..S, q d / d) - J₀ * (∫ d in s..S, e d / d)| ≤ K * Δ * (S - s) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hqi (hei.const_mul _)]
    have hbound : ∀ᵐ d ∂volume.restrict (uIoc s S),
        ‖q d / d - J₀ * (e d / d)‖ ≤ K * Δ := by
      rw [uIoc_of_le hsS]
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with d hd
      have hd₀ := hs.trans hd.1
      rw [← mul_div_assoc, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hd₀]
      exact (div_le_iff₀ hd₀).2 (hrow d (Ioc_subset_Icc_self hd))
    simpa only [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, mul_comm (S - s),
      abs_of_nonneg (mul_nonneg (mul_nonneg hK hΔ) (sub_nonneg.mpr hsS))]
      using intervalIntegral.norm_integral_le_of_norm_le hbound
        (intervalIntegrable_const (c := K * Δ))
  let w : ℝ → ℝ := fun d => ∫ u in s..S, φ (d / u) / u ^ 2
  let hard : ℝ → ℝ := (Icc s S).indicator (fun d => e d / d)
  have hsubset : Icc s S ⊆ Icc 0 D := fun _ hd => ⟨hs.le.trans hd.1, hd.2.trans hSD'⟩
  have hrestrict : (volume.restrict (Icc (0 : ℝ) D)).restrict (Icc s S) =
      volume.restrict (Icc s S) := by
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsubset]
  have hhard : IntegrableOn hard (Icc 0 D) := by
    change Integrable hard (volume.restrict (Icc 0 D))
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    change Integrable _ ((volume.restrict (Icc 0 D)).restrict (Icc s S))
    rw [hrestrict]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hsS).1 hei
  have hdiff :
      (∫ d in s..S, e d / d) - 2 * (∫ u in s..S, annularAverage φ e D u / u) =
      -(∫ d, e d * (2 * w d - (Icc s S).indicator (fun d => 1 / d) d)) := by
    have hpoint : (fun d => e d * (2 * w d - (Icc s S).indicator (fun t => 1 / t) d)) =
        fun d => 2 * (e d * w d) - hard d := by
      funext d
      by_cases hd : d ∈ Icc s S <;> simp [hard, hd] <;> ring
    have hsupport (d : ℝ) (hd : d ∉ Icc (0 : ℝ) D) :
        2 * (e d * w d) - hard d = 0 := by
      have hw : 2 * w d = 0 := LEANANN.radial_weight_zero hφ hs hsS (by
        rw [mem_Icc, not_and_or, not_le, not_le] at hd
        exact hd.imp (fun h => h.le.trans hs.le) (fun h => hSD.trans h.le))
      have hw₀ : w d = 0 := by linarith
      simp [hw₀, hard, show d ∉ Icc s S from fun h => hd (hsubset h)]
    have hzero : (Icc (0 : ℝ) D).indicator (fun d => 2 * (e d * w d) - hard d) =
        fun d => 2 * (e d * w d) - hard d := by
      funext d
      by_cases hd : d ∈ Icc (0 : ℝ) D
      · exact indicator_of_mem hd _
      · rw [indicator_of_not_mem hd _, hsupport d hd]
    have hint :
        (∫ d, 2 * (e d * w d) - hard d) =
          ∫ d in Icc (0 : ℝ) D, 2 * (e d * w d) - hard d := by
      rw [← integral_indicator measurableSet_Icc, hzero]
    have hhard_eq : (∫ d in Icc (0 : ℝ) D, hard d) = ∫ d in s..S, e d / d := by
      unfold hard
      rw [integral_indicator measurableSet_Icc, hrestrict, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hsS]
    have hw_eq : (∫ d in Icc (0 : ℝ) D, e d * w d) =
        ∫ u in s..S, annularAverage φ e D u / u := by
      rw [hswap, intervalIntegral.integral_of_le hD, ← integral_Icc_eq_integral_Ioc]
    rw [hpoint, hint, integral_sub (hi.const_mul (2 : ℝ)) hhard, integral_const_mul,
      hhard_eq, hw_eq, neg_sub]
  have hcut := LEANANN.integrated_radial_cutoff_error hφ hs hsS hΔ heloc
  rw [hsplit]
  have heq : (∫ d in s..S, q d / d) -
      2 * J₀ * (∫ u in s..S, annularAverage φ e D u / u) =
      ((∫ d in s..S, q d / d) - J₀ * (∫ d in s..S, e d / d)) +
      J₀ * ((∫ d in s..S, e d / d) - 2 * (∫ u in s..S, annularAverage φ e D u / u)) := by
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  apply add_le_add hrowint
  rw [abs_mul, hdiff, abs_neg]
  exact mul_le_mul_of_nonneg_left hcut (abs_nonneg _)

private theorem continuousOn_clampedTilt {q : ℝ → ℝ} {T D N : ℝ}
    (hT : 0 < T) (htD : T ≤ D) (hq : Measurable q)
    (hN : ∀ d ∈ Icc (0 : ℝ) D, |q d| ≤ N) :
    ContinuousOn (fun u => radialTilt q D (max T (min u D))) (Ioi 0) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le htD).mp
    (intervalIntegrable_quotient hq hN hT htD le_rfl)
  have hc : ContinuousOn (radialTilt q D) (Icc T D) := by
    unfold radialTilt
    rw [← uIcc_of_le htD] at hi ⊢
    exact intervalIntegral.continuousOn_primitive_interval_left hi
  have hclamp : Continuous (fun u : ℝ => max T (min u D)) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact hc.comp hclamp.continuousOn fun _ _ =>
    ⟨le_max_left _ _, max_le htD (min_le_right _ _)⟩

private theorem sharp_tilt_at_log_radius {φ e q : ℝ → ℝ}
    {a t D M N U K J₀ B : ℝ}
    (ha : 0 < a) (hat : a ≤ t)
    (hSD : 2 * Real.exp (-a) ≤ D)
    (hφ : LEANANN.RadialBump φ) (he : Measurable e) (hq : Measurable q)
    (hM : ∀ d ∈ Icc (0 : ℝ) D, |e d| ≤ M)
    (hN : ∀ d ∈ Icc (0 : ℝ) D, |q d| ≤ N)
    (hU : 0 ≤ U) (hK : 0 ≤ K)
    (heloc : ∀ d ∈ Icc (Real.exp (-t)) (2 * Real.exp (-a)), |e d| ≤ U)
    (hrow : ∀ d ∈ Icc (Real.exp (-t)) (Real.exp (-a)),
      |q d - J₀ * e d| ≤ K * U * d)
    (hanchor : |radialTilt q D (Real.exp (-a))| ≤ B)
    (hscore : ∀ u ∈ Icc (Real.exp (-t)) (Real.exp (-a)),
      |2 * J₀ * Real.log (1 / u) * annularAverage φ e D u - radialTilt q D u| ≤ B) :
    |radialTilt q D (Real.exp (-t))| ≤
      (B + (K * U * Real.exp (-a) + |J₀| * (2 * U * Real.log 2))) * (2 * t / a - 1) := by
  let S := Real.exp (-a)
  let T := Real.exp (-t)
  let R := K * U * S + |J₀| * (2 * U * Real.log 2)
  let A := fun u => radialTilt q D (max T (min u D))
  have hS : 0 < S := Real.exp_pos _
  have hT : 0 < T := Real.exp_pos _
  have htS : T ≤ S := Real.exp_le_exp.mpr (neg_le_neg hat)
  have hSD' : S ≤ D := (show S ≤ 2 * S by linarith only [hS]).trans hSD
  have hR : 0 ≤ R := add_nonneg (mul_nonneg (mul_nonneg hK hU) hS.le)
    (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hU)
      (Real.log_nonneg (by norm_num))))
  have hA : ContinuousOn A (Ioi 0) := continuousOn_clampedTilt hT (htS.trans hSD') hq hN
  have hE := continuousOn_annularAverage (hS.le.trans hSD') hφ he hM
  have hAeq (u : ℝ) (hu : u ∈ Icc T D) : A u = radialTilt q D u := by
    change radialTilt q D (max T (min u D)) = radialTilt q D u
    rw [min_eq_left hu.2, max_eq_right hu.1]
  have hAS := hAeq S ⟨htS, hSD'⟩
  have hAT := hAeq T ⟨le_rfl, htS.trans hSD'⟩
  have hAnchorA : |A S| ≤ B + R - R := by rw [hAS, add_sub_cancel_right]; exact hanchor
  have hScoreA (u : ℝ) (hu : u ∈ Icc T S) :
      |2 * J₀ * Real.log (1 / u) * annularAverage φ e D u - A u| ≤ B := by
    rw [hAeq u ⟨hu.1, hu.2.trans hSD'⟩]
    exact hscore u hu
  have hTransportA (u : ℝ) (hu : u ∈ Icc T S) :
      |A u - A S - 2 * J₀ * (∫ v in u..S, annularAverage φ e D v / v)| ≤ R := by
    rw [hAeq u ⟨hu.1, hu.2.trans hSD'⟩, hAS]
    have h := sharp_radial_transport (J₀ := J₀) (Δ := U)
      (hT.trans_le hu.1) hu.2 hSD hφ he hq hM hN hU hK
      (fun d hd => heloc d ⟨hu.1.trans hd.1, hd.2⟩)
      (fun d hd => hrow d ⟨hu.1.trans hd.1, hd.2⟩)
    exact h.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_self S (hT.trans_le hu.1).le) (mul_nonneg hK hU)) _)
  have h := LEANANN.annular_propagation_in_radius (J := J₀) (C := B + R)
    ha hat hA hE hAnchorA (le_add_of_nonneg_right hR) hScoreA hTransportA t ⟨hat, le_rfl⟩
  change |A T| ≤ _ at h
  rw [hAT] at h
  exact h

/-- Equation (11) for the sharp signed population moment. The anchor
and the annular score relation (10) are the two load-bearing inputs. -/
theorem signed_population_tilt {φ e q : ℝ → ℝ}
    {θ L b D M N Δ U K J₀ Kq B : ℝ}
    (hθ : 0 < θ) (hL : 1 ≤ L) (hΔ : 0 < Δ) (hK : 0 ≤ K) (hKq : 0 ≤ Kq)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hb : Δ / L ≤ b) (hbt : b ≤ Δ * L ^ 6)
    (htS : Δ * L ^ 6 ≤ Real.exp (-(θ * L)))
    (hSD : 2 * Real.exp (-(θ * L)) ≤ D)
    (hclock : -Real.log (Δ * L ^ 6) ≤ L)
    (hφ : LEANANN.RadialBump φ) (he : Measurable e) (hq : Measurable q)
    (hM : ∀ d ∈ Icc (0 : ℝ) D, |e d| ≤ M)
    (hN : ∀ d ∈ Icc (0 : ℝ) D, |q d| ≤ N)
    (heloc : ∀ d ∈ Icc (Δ * L ^ 6) (2 * Real.exp (-(θ * L))), |e d| ≤ U)
    (hrow : ∀ d ∈ Icc (Δ * L ^ 6) (Real.exp (-(θ * L))),
      |q d - J₀ * e d| ≤ K * U * d)
    (hshort : ∀ d ∈ Icc b (Δ * L ^ 6), |q d| ≤ Kq * Δ)
    (hanchor : |radialTilt q D (Real.exp (-(θ * L)))| ≤ B)
    (hscore : ∀ u ∈ Icc (Δ * L ^ 6) (Real.exp (-(θ * L))),
      |2 * J₀ * Real.log (1 / u) * annularAverage φ e D u - radialTilt q D u| ≤ B) :
    |radialTilt q D b| ≤ 2 * (B + K * U * Real.exp (-(θ * L)) +
      |J₀| * (2 * U * Real.log 2)) / θ + 7 * (Kq * Δ) * Real.log L := by
  let a := θ * L
  let S := Real.exp (-a)
  let T := Δ * L ^ 6
  let t := -Real.log T
  let R := K * U * S + |J₀| * (2 * U * Real.log 2)
  have hLpos := zero_lt_one.trans_le hL
  have ha : 0 < a := mul_pos hθ hLpos
  have hS : 0 < S := Real.exp_pos _
  have hT : 0 < T := mul_pos hΔ (pow_pos hLpos _)
  have hbpos : 0 < b := (div_pos hΔ hLpos).trans_le hb
  have hD : S ≤ D := (show S ≤ 2 * S by linarith only [hS]).trans hSD
  have htexp : Real.exp (-t) = T := by simp [t, Real.exp_log hT]
  have hat : a ≤ t := by
    have h : Real.exp (-t) ≤ Real.exp (-a) := by rwa [htexp]
    exact neg_le_neg_iff.mp (Real.exp_le_exp.mp h)
  have hR : 0 ≤ R := add_nonneg (mul_nonneg (mul_nonneg hK hU) hS.le)
    (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hU)
      (Real.log_nonneg (by norm_num))))
  have hprop := sharp_tilt_at_log_radius ha hat hSD hφ he hq hM hN hU hK
    (fun d hd => heloc d ⟨by simpa only [htexp] using hd.1, hd.2⟩)
    (fun d hd => hrow d ⟨by simpa only [htexp] using hd.1, hd.2⟩) hanchor
    (fun u hu => hscore u ⟨by simpa only [htexp] using hu.1, hu.2⟩)
  rw [htexp] at hprop
  have hterminal : |radialTilt q D T| ≤ 2 * (B + R) / θ :=
    hprop.trans (LEANANN.uniform_clock_bound (add_nonneg hB hR) hθ hLpos hclock)
  have hsplit : radialTilt q D b =
      (∫ d in b..T, q d / d) + radialTilt q D T := by
    unfold radialTilt
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_quotient hq hN hbpos hbt (htS.trans hD))
      (intervalIntegrable_quotient hq hN hT (htS.trans hD) le_rfl)).symm
  rw [hsplit]
  have hshort' := LEANANN.retained_radius_extension hΔ hL hb hbt
    (mul_nonneg hKq hΔ.le) hshort
  calc
    _ ≤ |∫ d in b..T, q d / d| + |radialTilt q D T| := abs_add_le _ _
    _ ≤ 7 * (Kq * Δ) * Real.log L + 2 * (B + R) / θ := add_le_add hshort' hterminal
    _ = _ := by rw [add_comm]; dsimp only [R, S, a]; rw [add_assoc]

/-- Specialization of (11) to the signed case-2 population row. Measurable
fits may have jumps. The local ball is used on both sides of the center. -/
theorem fitted_population_tilt {F φ : ℝ → ℝ} {J : ℝ → ℝ → ℝ}
    {y θ L b D Δ M K Kq B : ℝ}
    (hF : Measurable F) (hJ : Measurable (J y))
    (hθ : 0 < θ) (hL : 1 ≤ L) (hΔ : 0 < Δ) (hK : 0 ≤ K) (hKq : 0 ≤ Kq)
    (hB : 0 ≤ B) (hb : Δ / L ≤ b) (hbt : b ≤ Δ * L ^ 6)
    (htS : Δ * L ^ 6 ≤ Real.exp (-(θ * L)))
    (hSD : 2 * Real.exp (-(θ * L)) ≤ D)
    (hclock : -Real.log (Δ * L ^ 6) ≤ L)
    (hφ : LEANANN.RadialBump φ)
    (hM : ∀ v, |v - y| ≤ D → |F v - v| ≤ M)
    (hJbound : ∀ v, |v - y| ≤ D → |J y v| ≤ Kq)
    (hlocal : ∀ v, |v - y| ≤ 2 * Real.exp (-(θ * L)) → |F v - v| ≤ Δ)
    (hrow : ∀ v, |v - y| ≤ D → |J y v - J y y| ≤ K * |v - y|)
    (hanchor : |radialTilt (foldedRow J F y) D (Real.exp (-(θ * L)))| ≤ B)
    (hscore : ∀ u ∈ Icc (Δ * L ^ 6) (Real.exp (-(θ * L))),
      |2 * J y y * Real.log (1 / u) * annularAverage φ (foldedError F y) D u -
        radialTilt (foldedRow J F y) D u| ≤ B) :
    |radialTilt (foldedRow J F y) D b| ≤
      2 * (B + K * (2 * Δ) * Real.exp (-(θ * L)) +
        |J y y| * (2 * (2 * Δ) * Real.log 2)) / θ + 7 * ((2 * Kq) * Δ) * Real.log L := by
  have hm₁ : Measurable (fun d => y + d) := measurable_const.add measurable_id
  have hm₂ : Measurable (fun d => y - d) := measurable_const.sub measurable_id
  have he₁ := (hF.comp hm₁).sub hm₁
  have he₂ := (hF.comp hm₂).sub hm₂
  have he : Measurable (foldedError F y) := he₁.add he₂
  have hq : Measurable (foldedRow J F y) :=
    ((hJ.comp hm₁).mul he₁).add ((hJ.comp hm₂).mul he₂)
  have hdist₁ (d : ℝ) (hd : 0 ≤ d) : |(y + d) - y| = d := by
    rw [show (y + d) - y = d by ring, abs_of_nonneg hd]
  have hdist₂ (d : ℝ) (hd : 0 ≤ d) : |(y - d) - y| = d := by
    rw [show (y - d) - y = -d by ring, abs_neg, abs_of_nonneg hd]
  have hD : 0 ≤ D := (by positivity : 0 ≤ 2 * Real.exp (-(θ * L))).trans hSD
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM y (by simpa using hD))
  have hsum {d m : ℝ} (h₁ : |F (y + d) - (y + d)| ≤ m)
      (h₂ : |F (y - d) - (y - d)| ≤ m) : |foldedError F y d| ≤ 2 * m :=
    (abs_add_le _ _).trans (by linarith)
  have hsumJ {d m : ℝ} (hd : d ∈ Icc (0 : ℝ) D) (hm : 0 ≤ m)
      (h₁ : |F (y + d) - (y + d)| ≤ m)
      (h₂ : |F (y - d) - (y - d)| ≤ m) : |foldedRow J F y d| ≤ 2 * Kq * m := by
    unfold foldedRow
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have h₁' := mul_le_mul (hJbound _ ((hdist₁ d hd.1).trans_le hd.2)) h₁ (abs_nonneg _) hKq
    have h₂' := mul_le_mul (hJbound _ ((hdist₂ d hd.1).trans_le hd.2)) h₂ (abs_nonneg _) hKq
    linarith only [h₁', h₂', show Kq * m + Kq * m = 2 * Kq * m by ring]
  have ht₀ : 0 ≤ Δ * L ^ 6 := mul_nonneg hΔ.le (pow_nonneg (zero_le_one.trans hL) _)
  have hS₀ := Real.exp_pos (-(θ * L))
  have hS2 : Real.exp (-(θ * L)) ≤ 2 * Real.exp (-(θ * L)) := by linarith
  apply signed_population_tilt hθ hL hΔ hK (show 0 ≤ 2 * Kq by positivity)
    hB (show 0 ≤ 2 * Δ by positivity) hb hbt htS hSD hclock hφ he hq
    (M := 2 * M) (N := 2 * Kq * M) _ _ _ _ _ hanchor hscore
  · intro d hd
    exact hsum (hM _ ((hdist₁ d hd.1).trans_le hd.2))
      (hM _ ((hdist₂ d hd.1).trans_le hd.2))
  · intro d hd
    exact hsumJ hd hM₀ (hM _ ((hdist₁ d hd.1).trans_le hd.2))
      (hM _ ((hdist₂ d hd.1).trans_le hd.2))
  · intro d hd
    exact hsum (hlocal _ ((hdist₁ d (ht₀.trans hd.1)).trans_le hd.2))
      (hlocal _ ((hdist₂ d (ht₀.trans hd.1)).trans_le hd.2))
  · intro d hd
    have h₁ := hdist₁ d (ht₀.trans hd.1)
    have h₂ := hdist₂ d (ht₀.trans hd.1)
    have hJ₁ := hrow _ (h₁.trans_le (hd.2.trans (hS2.trans hSD)))
    have hJ₂ := hrow _ (h₂.trans_le (hd.2.trans (hS2.trans hSD)))
    rw [h₁] at hJ₁
    rw [h₂] at hJ₂
    have h := foldedRow_replacement hK (ht₀.trans hd.1)
      (hlocal _ (h₁.trans_le (hd.2.trans hS2)))
      (hlocal _ (h₂.trans_le (hd.2.trans hS2))) hJ₁ hJ₂
    convert h using 1
    ring
  · intro d hd
    have hd₀ : 0 ≤ d := (div_nonneg hΔ.le (zero_le_one.trans hL)).trans (hb.trans hd.1)
    have hd₂ := hd.2.trans (htS.trans hS2)
    exact hsumJ ⟨hd₀, hd₂.trans hSD⟩ hΔ.le
      (hlocal _ ((hdist₁ d hd₀).trans_le hd₂)) (hlocal _ ((hdist₂ d hd₀).trans_le hd₂))

/-- Apply (16) to the actual signed moment using the fitted-population
bound. The constant is uniform in the fit, the window and the sample size. -/
theorem normalized_fitted_population_tilt {F : ℝ → ℝ} {J : ℝ → ℝ → ℝ}
    {y θ L r b D Δ loss K Kq B C₀ BLoc B₁ : ℝ}
    (hθ : 0 < θ) (hL : 1 ≤ L) (hr : 0 < r) (hΔ : 0 < Δ) (hloss : 0 ≤ loss)
    (hK : 0 ≤ K) (hKq : 0 ≤ Kq) (hC₀ : 0 ≤ C₀)
    (hJ : |J y y| ≤ Kq) (hB : B ≤ C₀ * (Δ + loss))
    (hlocalBall : Δ ≤ BLoc * r * L ^ (1/3 : ℝ))
    (hglobalBall : loss ≤ B₁ * r * L ^ (1/2 : ℝ))
    (hraw : |radialTilt (foldedRow J F y) D b| ≤
      2 * (B + K * (2 * Δ) * Real.exp (-(θ * L)) +
        |J y y| * (2 * (2 * Δ) * Real.log 2)) / θ + 7 * ((2 * Kq) * Δ) * Real.log L) :
    |radialTilt (foldedRow J F y) D b / (r * L)| ≤
      (2 * (C₀ + 2 * K + 4 * Kq * Real.log 2) / θ + 14 * Kq) *
        (B₁ * L ^ (-1/2 : ℝ) + BLoc * L ^ (-2/3 : ℝ) * (1 + Real.log L)) := by
  let C := 2 * (C₀ + 2 * K + 4 * Kq * Real.log 2) / θ
  have hlog := Real.log_nonneg hL
  have hlog₂ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hS : Real.exp (-(θ * L)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le (zero_le_one.trans hL)))
  have hrepl : K * (2 * Δ) * Real.exp (-(θ * L)) ≤ (2 * K) * (Δ + loss) := by
    calc
      _ ≤ K * (2 * Δ) * 1 := mul_le_mul_of_nonneg_left hS (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg hK hloss]
  have hcut : |J y y| * (2 * (2 * Δ) * Real.log 2) ≤
      (4 * Kq * Real.log 2) * (Δ + loss) := by
    calc
      _ ≤ Kq * (2 * (2 * Δ) * Real.log 2) := mul_le_mul_of_nonneg_right hJ (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hKq hlog₂) hloss]
  have hmain :
      2 * (B + K * (2 * Δ) * Real.exp (-(θ * L)) + |J y y| * (2 * (2 * Δ) * Real.log 2)) /
        θ ≤ C * (Δ + loss) := by
    have hsum := add_le_add (add_le_add hB hrepl) hcut
    calc
      _ ≤ 2 * (C₀ * (Δ + loss) + 2 * K * (Δ + loss) +
          4 * Kq * Real.log 2 * (Δ + loss)) / θ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) hθ.le
      _ = _ := by unfold C; ring
  apply GW.LEANP11.tilt_bound hL hr (show 0 ≤ C + 14 * Kq by positivity)
    hlocalBall hglobalBall
  apply hraw.trans
  nlinarith only [hmain, mul_nonneg hKq (add_nonneg hΔ.le hloss),
    mul_nonneg (mul_nonneg hC hΔ.le) hlog]

/-- Transfer a transported weak score to the sharp anchor. For the compact
model, `μ` is Lebesgue measure restricted to the unit interval and `m` is
the row mass. The weighted residual inequality also imposes zero residual
on zero rows. The caller supplies the error from the cutoff transitions. -/
theorem anchor_of_weighted_weak_score {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {e m g Aφ : α → ℝ} {anchor ε loss weak cutoff : ℝ}
    (hε : 0 ≤ ε)
    (hW : MemLp (fun v => e v * Real.sqrt (m v)) 2 μ)
    (hloss : Real.sqrt (∫ v, (e v * Real.sqrt (m v)) ^ 2 ∂μ) ≤ loss)
    (hR : ∀ᵐ v ∂μ, |g v - Aφ v| ≤ ε * Real.sqrt (m v))
    (hg : Integrable (fun v => e v * g v) μ)
    (hAφ : Integrable (fun v => e v * Aφ v) μ)
    (hweak : |∫ v, e v * Aφ v ∂μ| ≤ weak)
    (hcut : |anchor - ∫ v, e v * g v ∂μ| ≤ cutoff) :
    |anchor| ≤ cutoff + ε * loss + weak := by
  let W := fun v => e v * Real.sqrt (m v)
  have hP : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hW' : MemLp W (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hW
  have hOne : MemLp (fun _ : α => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := memLp_const 1
  have hL1 : (∫ v, |W v| ∂μ) ≤ loss := by
    have hCS := integral_mul_norm_le_Lp_mul_Lq hP hW' hOne
    have hRewrite : (fun v => ‖W v‖ ^ (2 : ℝ)) = fun v => W v ^ 2 := by
      funext v
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [hRewrite] at hCS
    have h : (∫ v, |W v| ∂μ) ≤ Real.sqrt (∫ v, W v ^ 2 ∂μ) := by
      simpa only [norm_one, mul_one, Real.one_rpow, integral_const,
        measureReal_univ_eq_one, one_smul, ← Real.sqrt_eq_rpow, Real.sqrt_one, Real.norm_eq_abs] using hCS
    exact h.trans hloss
  have hIntW : Integrable (fun v => |W v|) μ :=
    (hW.integrable (by norm_num)).abs
  have hIntDiff : Integrable (fun v => e v * (g v - Aφ v)) μ := by
    simpa only [mul_sub] using hg.sub hAφ
  have herr : |∫ v, e v * (g v - Aφ v) ∂μ| ≤ ε * loss := by
    have hbound (v : α) (hv : |g v - Aφ v| ≤ ε * Real.sqrt (m v)) :
        |e v * (g v - Aφ v)| ≤ ε * |W v| := by
      have hw : |W v| = |e v| * Real.sqrt (m v) := by
        simp only [W, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [abs_mul, hw]
      calc
        _ ≤ |e v| * (ε * Real.sqrt (m v)) :=
          mul_le_mul_of_nonneg_left hv (abs_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ ∫ v, |e v * (g v - Aφ v)| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := μ) (fun v => e v * (g v - Aφ v))
      _ ≤ ∫ v, ε * |W v| ∂μ :=
        integral_mono_ae hIntDiff.abs (hIntW.const_mul ε)
          (hR.mono fun v hv => hbound v hv)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hL1 hε
  have hsum : (∫ v, e v * g v ∂μ) =
      (∫ v, e v * (g v - Aφ v) ∂μ) + ∫ v, e v * Aφ v ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub hg hAφ, sub_add_cancel]
  have hanchor : anchor = (anchor - ∫ v, e v * g v ∂μ) +
      ((∫ v, e v * (g v - Aφ v) ∂μ) + ∫ v, e v * Aφ v ∂μ) := by
    rw [← hsum, sub_add_cancel]
  calc
    |anchor| ≤ |anchor - ∫ v, e v * g v ∂μ| +
        |(∫ v, e v * (g v - Aφ v) ∂μ) + ∫ v, e v * Aφ v ∂μ| := by
      nth_rw 1 [hanchor]
      exact abs_add_le _ _
    _ ≤ _ := by
      have hpair := (abs_add_le _ _).trans (add_le_add herr hweak)
      linarith

#print axioms radialTilt_eq_exterior
#print axioms foldedRow_replacement
#print axioms annularAverage_eq_window
#print axioms sharp_radial_transport
#print axioms signed_population_tilt
#print axioms fitted_population_tilt
#print axioms normalized_fitted_population_tilt
#print axioms anchor_of_weighted_weak_score

end GW.LEANTILT
