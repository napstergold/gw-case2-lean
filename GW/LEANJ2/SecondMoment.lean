import GW.LEANI1.Window
import GW.LEANH1.Geometry
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Logarithmic information estimates for the two retained partner sides. -/

open Filter MeasureTheory Set
open scoped Topology

namespace GW.LEANJ2

open LEANI1

noncomputable section

private theorem scale_pos {n : ℕ} (hn : 1 < (n : ℝ)) : 0 < scale n :=
  inv_pos.mpr (Real.rpow_pos_of_pos
    (mul_pos (zero_lt_one.trans hn) (Real.log_pos hn)) _)

private theorem eventually_cutoff_small (α : ℝ) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ n in atTop, cutoff α n < B := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hn
  have hq := (tendsto_log_inv_cutoff α).eventually (Ioi_mem_nhds (by norm_num : (1 / 6 : ℝ) < 1 / 3))
  filter_upwards [hn.eventually_gt_atTop 1, hq, hL.eventually_gt_atTop
    (6 * |Real.log B| + 1)] with n hn' hq' hL'
  have hl := Real.log_pos hn'
  have hc : 0 < cutoff α n := mul_pos (scale_pos hn') (Real.rpow_pos_of_pos hl _)
  by_contra! h
  have hm := Real.strictMonoOn_log.monotoneOn hB hc h
  have hq'' : (1 / 6 : ℝ) < Real.log (cutoff α n)⁻¹ / Real.log n := hq'
  rw [Real.log_inv] at hq''
  have hg := (lt_div_iff₀ hl).mp hq''
  change 6 * |Real.log B| + 1 < Real.log n at hL'
  linarith [neg_abs_le (Real.log B)]

/-- A bounded term and an arbitrarily small reciprocal term disappear
after averaging at the sample logarithmic scale. -/
theorem tendsto_retained_side_uniform {α B J : ℝ} (hB : 0 < B)
    {S : ℕ → Set ℝ} {info : ℕ → ℝ → ℝ → ℝ}
    (hinfo : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n in atTop,
      0 < cutoff α n ∧ cutoff α n ≤ B ∧
      ∀ x ∈ S n, IntervalIntegrable (info n x) volume (cutoff α n) B ∧
      ∀ d ∈ Icc (cutoff α n) B, |info n x d - J * d⁻¹| ≤ C + ε * d⁻¹) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ x ∈ S n,
      |(∫ d in cutoff α n..B, info n x d) / Real.log n - J / 3| < δ := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hn
  have hconst (x : ℝ) : Tendsto (fun n : ℕ => x / Real.log n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hL.inv_tendsto_atTop.const_mul x
  have hmass : Tendsto (fun n : ℕ => Real.log (B / cutoff α n) / Real.log n)
      atTop (𝓝 (1 / 3)) := by
    have hh := (hconst (Real.log B)).add (tendsto_log_inv_cutoff α)
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [hn.eventually_gt_atTop 1] with n hn'
    have hc : 0 < cutoff α n := mul_pos (scale_pos hn') (Real.rpow_pos_of_pos (Real.log_pos hn') α)
    rw [div_eq_mul_inv B, Real.log_mul hB.ne' (inv_ne_zero hc.ne'), add_div]
  have href : Tendsto (fun n : ℕ => J * (Real.log (B / cutoff α n) / Real.log n))
      atTop (𝓝 (J / 3)) := by
    simpa only [div_eq_mul_inv, one_mul] using hmass.const_mul J
  rw [Metric.tendsto_atTop] at href
  intro δ hδ
  obtain ⟨C, hC⟩ := hinfo (δ / 4) (by positivity)
  have htail := (hconst (|C| * B)).eventually_lt_const (show 0 < δ / 4 by positivity)
  have hmass' := hmass.eventually_lt_const (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨N, hN⟩ := href (δ / 2) (by positivity)
  filter_upwards [hC, htail, hmass', hn.eventually_gt_atTop 1,
    eventually_ge_atTop N] with n hc ht hm hn' hnN
  have hl := Real.log_pos hn'
  intro x hx
  have hcx := hc.2.2 x hx
  have he := LEANG4.log_information_error hc.1 hc.2.1 hcx.1 hcx.2
  have hCB : C * (B - cutoff α n) ≤ |C| * B :=
    mul_le_mul (le_abs_self _) (by linarith [hc.1]) (sub_nonneg.mpr hc.2.1) (abs_nonneg _)
  have hd : |(∫ d in cutoff α n..B, info n x d) / Real.log n -
      J * (Real.log (B / cutoff α n) / Real.log n)| < δ / 2 := by
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hl]
    calc
      _ ≤ (|C| * B + (δ / 4) * Real.log (B / cutoff α n)) / Real.log n :=
        div_le_div_of_nonneg_right (he.trans (add_le_add_right hCB _)) hl.le
      _ < δ / 2 := by
        rw [add_div, mul_div_assoc (δ / 4)]
        change |C| * B / Real.log n < δ / 4 at ht
        change Real.log (B / cutoff α n) / Real.log n < 1 at hm
        linarith [mul_lt_mul_of_pos_left hm (show 0 < δ / 4 by positivity)]
  have hh := hN n hnN
  rw [Real.dist_eq] at hh
  calc
    _ ≤ |(∫ d in cutoff α n..B, info n x d) / Real.log n -
        J * (Real.log (B / cutoff α n) / Real.log n)| +
      |J * (Real.log (B / cutoff α n) / Real.log n) - J / 3| := by
        simpa only [sub_add_sub_cancel] using abs_add_le
          ((∫ d in cutoff α n..B, info n x d) / Real.log n -
            J * (Real.log (B / cutoff α n) / Real.log n))
          (J * (Real.log (B / cutoff α n) / Real.log n) - J / 3)
    _ < δ := by linarith

#print axioms tendsto_retained_side_uniform

/-- Uniform information limit on either side of the retained gap.
The density is continuous at the diagonal in distance coordinates.
The sign parameter selects the left or right side. -/
theorem retained_partner_information {α B y z M K e : ℝ}
    (hα : 0 < α) (hB : 0 < B) (hM : 0 ≤ M) (hz : |z| ≤ M)
    (he : |e| = 1) {D : ℝ × ℝ → ℝ}
    (hDm : Measurable D) (hDc : ContinuousAt D (y, 0))
    (hD : ∀ᶠ n in atTop, ∀ x, |x - y| ≤ M * scale n →
      ∀ d ∈ Icc (cutoff α n) B, |D (x, d)| ≤ K) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ x, |x - y| ≤ M * scale n →
      |(∫ d in cutoff α n..B,
          D (x, d) * (d + e * (x - y)) / (d + e * (scale n * z)) ^ 2) /
        Real.log n - D (y, 0) / 3| < δ := by
  apply tendsto_retained_side_uniform (S := fun n => {x | |x - y| ≤ M * scale n}) hB
  intro ε hε
  obtain ⟨u, hu, hnear⟩ := Metric.continuousAt_iff.mp hDc (ε / 2) (by positivity)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_atTop hα).comp (Real.tendsto_log_atTop.comp hn)
  have hsmall := eventually_cutoff_small α (B := min B u) (lt_min hB hu)
  let C := (|K| + |D (y, 0)|) / (u / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, ?_⟩
  filter_upwards [hn.eventually_gt_atTop 1, hsmall, hD, hp.eventually_gt_atTop
    (max (2 * M) (28 * |K| * M / ε))] with n hn' hc' hDn hp'
  let r := scale n
  let c := cutoff α n
  let h := M * r
  let P := Real.log n ^ α
  have hr : 0 < r := scale_pos hn'
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos hn') _
  have hce : c = r * P := rfl
  have hc : 0 < c := hce ▸ mul_pos hr hP
  have hcB : c ≤ B := (lt_min_iff.mp hc').1.le
  have hcu : c < u := (lt_min_iff.mp hc').2
  have h2 : 2 * h ≤ c := by
    rw [hce]
    calc
      _ = (2 * M) * r := by dsimp [h]; ring
      _ ≤ P * r := mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (show max (2 * M) (28 * |K| * M / ε) < P from hp').le) hr.le
      _ = _ := mul_comm ..
  have hgeom : 14 * |K| * (h / c) ≤ ε / 2 := by
    have hrel : 28 * |K| * M ≤ ε * P := by
      have := (le_max_right (2 * M) (28 * |K| * M / ε)).trans
        (show max (2 * M) (28 * |K| * M / ε) < P from hp').le
      linarith [(div_le_iff₀ hε).mp this]
    have hratio : h / c = M / P := by dsimp [h]; rw [hce, mul_comm r P, mul_div_mul_right _ _ hr.ne']
    rw [hratio, ← mul_div_assoc, div_le_iff₀ hP]
    linarith
  refine ⟨hc, hcB, ?_⟩
  intro x hx
  change |x - y| ≤ h at hx
  have hxe : |e * (x - y)| ≤ h := by rwa [abs_mul, he, one_mul]
  have hze : |e * (r * z)| ≤ h := by
    rw [abs_mul, he, one_mul, abs_mul, abs_of_pos hr, mul_comm r]
    exact mul_le_mul_of_nonneg_right hz hr.le
  have herr (d : ℝ) (hd : d ∈ Icc c B) :
      |D (x, d) * (d + e * (x - y)) / (d + e * (r * z)) ^ 2 - D (y, 0) * d⁻¹| ≤
        C + ε * d⁻¹ := by
    have hd0 := hc.trans_le hd.1
    have hdh : h ≤ d := by linarith [hd.1]
    have hkernel := LEANG4.inverse_gap_kernel_error hd0 (h2.trans hd.1)
      (a := d + e * (x - y)) (x := d + e * (r * z))
      (by simpa only [add_sub_cancel_left] using hxe)
      (by simpa only [add_sub_cancel_left] using hze)
    have hfreeze : |D (x, d) - D (y, 0)| * d⁻¹ ≤ C + ε / 2 * d⁻¹ := by
      by_cases hdu : d < u / 2
      · have hdxy : dist (x, d) (y, 0) < u := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hd0]
          exact max_lt (by linarith) (by linarith)
        have hh := hnear hdxy
        rw [Real.dist_eq] at hh
        exact (mul_le_mul_of_nonneg_right hh.le (inv_nonneg.mpr hd0.le)).trans
          (le_add_of_nonneg_left hC)
      · have hh : |D (x, d) - D (y, 0)| ≤ |K| + |D (y, 0)| :=
          (abs_sub _ _).trans (add_le_add_right ((hDn x hx d hd).trans (le_abs_self _)) _)
        calc
          _ ≤ (|K| + |D (y, 0)|) * (u / 2)⁻¹ :=
            mul_le_mul hh (inv_anti₀ (half_pos hu) (le_of_not_gt hdu))
              (inv_nonneg.mpr hd0.le) (by positivity)
          _ = C := by simp only [C, div_eq_mul_inv]
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
    rw [show D (x, d) * (d + e * (x - y)) / (d + e * (r * z)) ^ 2 - D (y, 0) * d⁻¹ =
        D (x, d) * ((d + e * (x - y)) / (d + e * (r * z)) ^ 2 - d⁻¹) +
          (D (x, d) - D (y, 0)) * d⁻¹ by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hd0.le)]
    have hfirst : |D (x, d)| * |(d + e * (x - y)) / (d + e * (r * z)) ^ 2 - d⁻¹| ≤
        ε / 2 * d⁻¹ := calc
      _ ≤ |K| * (14 * h / d ^ 2) :=
        mul_le_mul ((hDn x hx d hd).trans (le_abs_self _)) hkernel (abs_nonneg _) (abs_nonneg _)
      _ = (14 * |K| * (h / d)) * d⁻¹ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hd0.le)
        exact (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (mul_nonneg hM hr.le) hc hd.1)
          (by positivity)).trans hgeom
    linarith
  refine ⟨?_, herr⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcB]
  haveI : IsFiniteMeasure (volume.restrict (Ioc c B)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hm : Measurable (fun d : ℝ =>
      D (x, d) * (d + e * (x - y)) / (d + e * (r * z)) ^ 2) :=
    ((hDm.comp (measurable_const.prodMk measurable_id)).mul
      (measurable_id.add measurable_const)).div ((measurable_id.add measurable_const).pow_const _)
  refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_of_bounded
    (C := C + (ε + |D (y, 0)|) * c⁻¹) ?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := c) (b := B))] with d hd
  rw [Real.norm_eq_abs]
  have hd0 := hc.trans hd.1
  have hf := herr d ⟨hd.1.le, hd.2⟩
  calc
    _ ≤ |D (x, d) * (d + e * (x - y)) / (d + e * (r * z)) ^ 2 - D (y, 0) * d⁻¹| +
        |D (y, 0) * d⁻¹| := by
        let f := D (x, d) * (d + e * (x - y)) / (d + e * (r * z)) ^ 2
        have hh := abs_add_le (f - D (y, 0) * d⁻¹) (D (y, 0) * d⁻¹)
        rw [show f - D (y, 0) * d⁻¹ + D (y, 0) * d⁻¹ = f by ring] at hh
        exact hh
    _ ≤ C + (ε + |D (y, 0)|) * c⁻¹ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hd0)]
      have hi := inv_anti₀ hc hd.1.le
      have hb := mul_le_mul_of_nonneg_left hi (show 0 ≤ ε + |D (y, 0)| by positivity)
      linarith

#print axioms retained_partner_information

/-- Integrate a uniform information limit over the actual quantile-scale
cell and apply the exact sample normalization. -/
theorem tendsto_integrated_cell {y s t J : ℝ} (hst : s ≤ t)
    {moment : ℕ → ℝ} {info : ℕ → ℝ → ℝ}
    (hm : ∀ n, Measurable (info n))
    (heq : ∀ᶠ n in atTop, moment n = scale n ^ 2 *
      ∫ x in Ioc (y + scale n * s) (y + scale n * t), info n x)
    (hlocal : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ioc (y + scale n * s) (y + scale n * t),
      |info n x / Real.log n - J| < ε) :
    Tendsto (fun n : ℕ => (n : ℝ) * moment n) atTop (𝓝 (J * (t - s))) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η := ε / (1 + (t - s))
  have hst0 := sub_nonneg.mpr hst
  have hη : 0 < η := by dsimp [η]; positivity
  apply eventually_atTop.1
  filter_upwards [hn.eventually_gt_atTop 1, heq, hlocal η hη] with n hn' heq' hloc
  let r := scale n
  let L := Real.log n
  let a := y + r * s
  let b := y + r * t
  let W := Ioc a b
  let g := fun x => info n x / L
  have hr : 0 < r := scale_pos hn'
  have hL : 0 < L := Real.log_pos hn'
  have hl : b - a = r * (t - s) := by dsimp [a, b]; ring
  have hab : a ≤ b := sub_nonneg.mp (hl ▸ mul_nonneg hr.le hst0)
  haveI : IsFiniteMeasure (volume.restrict W) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hloc' : ∀ x ∈ W, |g x - J| ≤ η := fun x hx => (hloc x hx).le
  have hg : Integrable g (volume.restrict W) := by
    refine ⟨((hm n).div_const _).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (C := η + |J|) ?_⟩
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with x hx
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |g x - J| + |J| := by
        simpa only [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] using
          abs_add_le (g x - J) J
      _ ≤ _ := add_le_add_right (hloc' x hx) _
  have hvol : volume.real W = r * (t - s) := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hl]
  have hbound : |(∫ x in W, g x) - (r * (t - s)) * J| ≤ η * (r * (t - s)) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x => g x - J)
      measure_Ioc_lt_top (fun x hx => by rw [Real.norm_eq_abs]; exact hloc' x hx)
    rw [Real.norm_eq_abs, integral_sub hg (integrable_const J), setIntegral_const,
      smul_eq_mul, hvol] at h
    exact h
  have hnorm : (n : ℝ) * r ^ 3 * L = 1 :=
    LEANG4.cube_root_normalization (zero_lt_one.trans hn') hL
  have hinv : (n : ℝ) * r ^ 2 * L = r⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hr.ne').mpr
    convert hnorm using 1
    ring
  have heq'' : moment n = r ^ 2 * (∫ x in W, info n x) := heq'
  rw [Real.dist_eq, heq'']
  have hscale : (∫ x in W, info n x) = (∫ x in W, g x) * L := by
    rw [show (∫ x in W, g x) = (∫ x in W, info n x) / L from integral_div L _]
    exact (div_mul_cancel₀ _ hL.ne').symm
  rw [hscale, show (n : ℝ) * (r ^ 2 * ((∫ x in W, g x) * L)) =
      ((n : ℝ) * r ^ 2 * L) * (∫ x in W, g x) by ring, hinv]
  have hscaled := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hr.le)
  rw [← abs_of_pos (inv_pos.mpr hr), ← abs_mul] at hscaled
  rw [abs_of_pos (inv_pos.mpr hr)] at hscaled
  have hcancel : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  rw [mul_sub, show r⁻¹ * (r * (t - s) * J) = J * (t - s) by
    linear_combination ((t - s) * J) * hcancel,
    show r⁻¹ * (η * (r * (t - s))) = η * (t - s) by
      linear_combination (η * (t - s)) * hcancel] at hscaled
  refine hscaled.trans_lt ?_
  have h1 : 0 < 1 + (t - s) := by positivity
  dsimp [η]
  rw [div_mul_eq_mul_div, div_lt_iff₀ h1]
  nlinarith

#print axioms tendsto_integrated_cell

open LEANG1 LEANH2 LEANMIX

private def k₀ (J : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (Real.toNNReal (J p) : ℝ)

private theorem abs_k₀_le {J : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {K : ℝ} (h : |J p| ≤ K) :
    |k₀ J p| ≤ K := by
  unfold k₀
  rw [abs_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal']
  exact max_le ((le_abs_self _).trans h) ((abs_nonneg _).trans h)

private def rightRow (J : ℝ × ℝ → ℝ) (y c w x : ℝ) : ℝ :=
  ∫ v in Ioo (0 : ℝ) 1, (orderedTriangle 0 1).indicator
    (fun p => k₀ J p * lowerKernel (· ^ 2) y c 1 w p) (x, v)

private def leftRow (J : ℝ × ℝ → ℝ) (y c w x : ℝ) : ℝ :=
  ∫ v in Ioo (0 : ℝ) 1, (orderedTriangle 0 1).indicator
    (fun p => k₀ J p * upperKernel (· ^ 2) y c 1 w p) (v, x)

private theorem measurable_triangle : MeasurableSet (orderedTriangle 0 1) :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))

private theorem measurable_rightRow {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (y c w : ℝ) :
    Measurable (rightRow J y c w) := by
  have hk : Measurable (k₀ J) := hJ.real_toNNReal.coe_nnreal_real
  have hL : Measurable ((orderedTriangle 0 1).indicator
      (fun p => k₀ J p * lowerKernel (· ^ 2) y c 1 w p)) :=
    (hk.mul ((measurable_fst.mul measurable_const).add
      (((measurable_snd.sub measurable_fst).mul
        ((measurable_const.div (measurable_const.sub measurable_snd)).pow_const _)).ite
        (measurableSet_le measurable_const measurable_snd) measurable_const))).indicator
      measurable_triangle
  exact (hL.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo 0 1))).measurable

private theorem measurable_leftRow {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (y c w : ℝ) :
    Measurable (leftRow J y c w) := by
  have hk : Measurable (k₀ J) := hJ.real_toNNReal.coe_nnreal_real
  have hU : Measurable ((orderedTriangle 0 1).indicator
      (fun p => k₀ J p * upperKernel (· ^ 2) y c 1 w p)) :=
    (hk.mul (((measurable_const.sub measurable_snd).mul measurable_const).add
      (((measurable_snd.sub measurable_fst).mul
        ((measurable_const.div (measurable_const.sub measurable_fst)).pow_const _)).ite
        (measurableSet_le measurable_fst measurable_const) measurable_const))).indicator
      measurable_triangle
  exact ((hU.comp measurable_swap).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo 0 1))).measurable

/-- Pull the scale squared outside the exact observation-law Fubini identity. -/
theorem retained_second_moment_rows (μ : Measure (Schedule 1)) [IsFiniteMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K)
    {y c r w a b : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (hw : |w - y| ≤ c / 2) (h0 : c ≤ y) (h1 : c ≤ 1 - y)
    (ha : y - c / 2 ≤ a) (hb : b ≤ y + c / 2) :
    (∫ o : Observation, (retained y c r w a b (visitPair o.1) o.2) ^ 2
      ∂observationLaw μ id) =
      r ^ 2 * ∫ x in Ioc a b, rightRow J y c w x + leftRow J y c w x := by
  have hin : Ioc a b ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbound (x : ℝ) (hx : |x| ≤ 2 * r / c) : |x ^ 2| ≤ (2 * r / c) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hF := integral_retained_fubini μ hJ hμ hK hr hc hw h0 h1 (by linarith) hin
    (H := fun x : ℝ => x ^ 2) (measurable_id.pow_const 2) (by norm_num) hbound
  rw [hF]
  have hL (p : ℝ × ℝ) :
      (orderedTriangle 0 1).indicator (fun p => k₀ J p * lowerKernel (· ^ 2) y c r w p) p =
        r ^ 2 * (orderedTriangle 0 1).indicator
          (fun p => k₀ J p * lowerKernel (· ^ 2) y c 1 w p) p := by
    unfold lowerKernel
    by_cases hp : p ∈ orderedTriangle 0 1
    · simp only [indicator_of_mem hp]
      split_ifs <;> ring
    · simp [indicator_of_not_mem hp]
  have hU (p : ℝ × ℝ) :
      (orderedTriangle 0 1).indicator (fun p => k₀ J p * upperKernel (· ^ 2) y c r w p) p =
        r ^ 2 * (orderedTriangle 0 1).indicator
          (fun p => k₀ J p * upperKernel (· ^ 2) y c 1 w p) p := by
    unfold upperKernel
    by_cases hp : p ∈ orderedTriangle 0 1
    · simp only [indicator_of_mem hp]
      split_ifs <;> ring
    · simp [indicator_of_not_mem hp]
  change ((∫ x in Ioc a b, ∫ v in Ioo (0 : ℝ) 1,
    (orderedTriangle 0 1).indicator (fun p => k₀ J p * lowerKernel (· ^ 2) y c r w p) (x, v)) +
    (∫ x in Ioc a b, ∫ v in Ioo (0 : ℝ) 1,
    (orderedTriangle 0 1).indicator (fun p => k₀ J p * upperKernel (· ^ 2) y c r w p) (v, x))) = _
  simp_rw [hL, hU, integral_const_mul]
  rw [← mul_add]
  congr 1
  -- Uniform bounds on the two rows follow from the retained-score bound.
  have hKb : 0 ≤ K := (abs_nonneg _).trans (hK (1/4, 3/4) (by
    norm_num [orderedTriangle, mem_Ioo]))
  have hpow (v : ℝ) (hv : c ≤ |v - y|) : (1 / (w - v)) ^ 2 ≤ (2 / c) ^ 2 := by
    have hh := LEANG4.scaled_score_le (r := 1) (by norm_num) hc hv hw
    rw [mul_one] at hh
    rw [← sq_abs (1 / (w - v))]
    exact pow_le_pow_left₀ (abs_nonneg _) hh _
  let B := K * (2 * (2 / c) ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmul {m v : ℝ} (hm : m ∈ Icc 0 1) (hv : c ≤ |v - y|) :
      |m * (1 / (w - v)) ^ 2| ≤ (2 / c) ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg hm.1 (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_right hm.2 (sq_nonneg _)).trans
      (by simpa only [one_mul] using hpow v hv)
  have htail0 : c ≤ |0 - y| := by rwa [zero_sub, abs_neg, abs_of_nonneg (hc.le.trans h0)]
  have htail1 : c ≤ |1 - y| := by rwa [abs_of_nonneg (hc.le.trans h1)]
  have hrows (x v : ℝ) :
      |(orderedTriangle 0 1).indicator
        (fun p => k₀ J p * lowerKernel (· ^ 2) y c 1 w p) (x, v)| ≤ B ∧
      |(orderedTriangle 0 1).indicator
        (fun p => k₀ J p * upperKernel (· ^ 2) y c 1 w p) (v, x)| ≤ B := by
    constructor
    · by_cases hp : (x, v) ∈ orderedTriangle 0 1
      · rw [indicator_of_mem hp, abs_mul]
        apply mul_le_mul (abs_k₀_le (hK _ hp)) _ (abs_nonneg _) hKb
        have hm : |x * (1 / w) ^ 2| ≤ (2 / c) ^ 2 := by
          simpa only [sub_zero] using hmul (m := x) (v := 0) ⟨hp.1.1.le, hp.1.2.le⟩ htail0
        have hgap : v - x ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr hp.2.2.le, by linarith [hp.1.1, hp.2.1.2]⟩
        unfold lowerKernel
        split_ifs with hv
        · exact (abs_add_le ..).trans (by
            have hh := hmul hgap (show c ≤ |v - y| by linarith [le_abs_self (v - y)])
            dsimp [B]; linarith)
        · rw [add_zero]; dsimp [B]; linarith [sq_nonneg (2 / c)]
      · simp [indicator_of_not_mem hp, hB]
    · by_cases hp : (v, x) ∈ orderedTriangle 0 1
      · rw [indicator_of_mem hp, abs_mul]
        apply mul_le_mul (abs_k₀_le (hK _ hp)) _ (abs_nonneg _) hKb
        have hm := hmul (m := 1 - x) (v := 1)
          ⟨by linarith [hp.2.1.2], by linarith [hp.2.1.1]⟩ htail1
        have hgap : x - v ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr hp.2.2.le, by linarith [hp.1.1, hp.2.1.2]⟩
        unfold upperKernel
        split_ifs with hv
        · exact (abs_add_le ..).trans (by
            have hh := hmul hgap (show c ≤ |v - y| by linarith [neg_abs_le (v - y)])
            dsimp [B]; linarith)
        · rw [add_zero]; dsimp [B]; linarith [sq_nonneg (2 / c)]
      · simp [indicator_of_not_mem hp, hB]
  have hrow (f : ℝ → ℝ) (hf : ∀ v ∈ Ioo (0 : ℝ) 1, |f v| ≤ B) :
      |∫ v in Ioo (0 : ℝ) 1, f v| ≤ B := by
    convert norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f)
      (s := Ioo (0 : ℝ) 1) measure_Ioo_lt_top
      (fun v hv => by simpa only [Real.norm_eq_abs] using hf v hv) using 1
    rw [measureReal_def, Real.volume_Ioo]
    norm_num
  haveI : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hmi (f : ℝ → ℝ) (hf : Measurable f) (hfB : ∀ x, |f x| ≤ B) :
      Integrable f (volume.restrict (Ioc a b)) :=
    ⟨hf.aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := B)
      (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hfB x))⟩
  exact (integral_add
    (hmi _ (measurable_rightRow hJ ..) (fun x => hrow _ fun v _ => (hrows x v).1))
    (hmi _ (measurable_leftRow hJ ..) (fun x => hrow _ fun v _ => (hrows x v).2))).symm

#print axioms retained_second_moment_rows

private theorem split_row {A S : Set ℝ} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hAi : A ⊆ Ioo (0 : ℝ) 1) (hSi : S ⊆ Ioo (0 : ℝ) 1)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C E : ℝ} (hfB : ∀ v ∈ A, |f v| ≤ C) (hgB : ∀ v ∈ S, |g v| ≤ E) :
    (∫ v in Ioo (0 : ℝ) 1, A.indicator f v + S.indicator g v) =
      (∫ v in A, f v) + (∫ v in S, g v) := by
  let I := Ioo (0 : ℝ) 1
  haveI : IsFiniteMeasure (volume.restrict I) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hi {D : Set ℝ} (hD : MeasurableSet D) {q : ℝ → ℝ} (hq : Measurable q)
      {B : ℝ} (hB : ∀ v ∈ D, |q v| ≤ B) :
      Integrable (D.indicator q) (volume.restrict I) := by
    refine ⟨(hq.indicator hD).aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := |B|)
      (ae_of_all _ (fun v => ?_))⟩
    rw [Real.norm_eq_abs]
    by_cases hv : v ∈ D
    · rw [indicator_of_mem hv]
      exact (hB v hv).trans (le_abs_self _)
    · simp [indicator_of_not_mem hv]
  rw [integral_add (hi hA hf hfB) (hi hS hg hgB), setIntegral_indicator hA,
    setIntegral_indicator hS, inter_eq_right.mpr hAi, inter_eq_right.mpr hSi]

private theorem row_middle_bound {J : ℝ × ℝ → ℝ}
    {K y c w x v : ℝ} (hK : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K)
    (hc : 0 < c) (hw : |w - y| ≤ c / 2) (hv : c ≤ |v - y|) :
    ((x, v) ∈ orderedTriangle 0 1 →
      |k₀ J (x, v) * (v - x) / (w - v) ^ 2| ≤ K * (2 / c) ^ 2) ∧
    ((v, x) ∈ orderedTriangle 0 1 →
      |k₀ J (v, x) * (x - v) / (w - v) ^ 2| ≤ K * (2 / c) ^ 2) := by
  have hh := LEANG4.scaled_score_le (r := 1) (by norm_num) hc hv hw
  rw [mul_one] at hh
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hmain {p : ℝ × ℝ} (hp : p ∈ orderedTriangle 0 1) :
      |k₀ J p * (p.2 - p.1) / (w - v) ^ 2| ≤ K * (2 / c) ^ 2 := by
    rw [show k₀ J p * (p.2 - p.1) / (w - v) ^ 2 =
      k₀ J p * ((p.2 - p.1) * (1 / (w - v)) ^ 2) by
        rw [div_pow, one_pow]; ring, abs_mul,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2.2.le),
      abs_of_nonneg (sq_nonneg (1 / (w - v))), ← sq_abs (1 / (w - v))]
    exact mul_le_mul (abs_k₀_le (hK _ hp))
      ((mul_le_mul_of_nonneg_right (show p.2 - p.1 ≤ 1 by linarith [hp.1.1, hp.2.1.2])
        (sq_nonneg _)).trans (by simpa only [one_mul] using hsq))
      (mul_nonneg (sub_nonneg.mpr hp.2.2.le) (sq_nonneg _))
      ((abs_nonneg _).trans (hK _ hp))
  exact ⟨hmain, hmain⟩

private theorem rightRow_eq {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {K y c w x : ℝ} (hK : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K)
    (hc : 0 < c) (hw : |w - y| ≤ c / 2)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxc : x < y + c) (hc1 : c ≤ 1 - y) :
    rightRow J y c w x =
      (∫ v in Ioo x 1, k₀ J (x, v) * x / w ^ 2) +
      (∫ d in c..(1 - y), k₀ J (x, y + d) * (d + (-1) * (x - y)) /
        (d + (-1) * (w - y)) ^ 2) := by
  let A := Ioo x 1
  let S := Ico (y + c) 1
  let f := fun v => k₀ J (x, v) * x / w ^ 2
  let g := fun v => k₀ J (x, v) * (v - x) / (w - v) ^ 2
  have hk : Measurable (fun v : ℝ => k₀ J (x, v)) :=
    hJ.real_toNNReal.coe_nnreal_real.comp (measurable_const.prodMk measurable_id)
  have hAi : A ⊆ Ioo 0 1 := fun _ hv => ⟨hx.1.trans hv.1, hv.2⟩
  have hSi : S ⊆ Ioo 0 1 := fun _ hv => ⟨hx.1.trans (hxc.trans_le hv.1), hv.2⟩
  have hsplit := split_row measurableSet_Ioo measurableSet_Ico hAi hSi
    ((hk.mul measurable_const).div_const (w ^ 2) : Measurable f)
    ((hk.mul (measurable_id.sub measurable_const)).div
      ((measurable_const.sub measurable_id).pow_const 2) : Measurable g)
    (C := K * |x / w ^ 2|) (E := K * (2 / c) ^ 2)
    (fun v hv => by
      rw [mul_div_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_k₀_le (hK _ ⟨hx, hAi hv, hv.1⟩)) (abs_nonneg _))
    (fun v hv => (row_middle_bound hK hc hw
      (show c ≤ |v - y| by linarith [hv.1, le_abs_self (v - y)])).1
        ⟨hx, hSi hv, hxc.trans_le hv.1⟩)
  calc
    _ = (∫ v in Ioo (0 : ℝ) 1, A.indicator f v + S.indicator g v) := by
      unfold rightRow
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v hv
      dsimp only
      by_cases hA : v ∈ A
      · have hp : (x, v) ∈ orderedTriangle 0 1 := ⟨hx, hv, hA.1⟩
        rw [indicator_of_mem hp, indicator_of_mem hA, lowerKernel]
        by_cases hS : v ∈ S
        · rw [indicator_of_mem hS, if_pos hS.1]
          dsimp [f, g]
          simp only [div_pow, one_pow]
          ring
        · have hh : ¬y + c ≤ v := fun h => hS ⟨h, hv.2⟩
          rw [indicator_of_not_mem hS, if_neg hh]
          dsimp [f]
          simp only [div_pow, one_pow]
          ring
      · have hp : (x, v) ∉ orderedTriangle 0 1 := fun h => hA ⟨h.2.2, hv.2⟩
        have hS : v ∉ S := fun h => hA ⟨hxc.trans_le h.1, h.2⟩
        simp [indicator_of_not_mem hp, indicator_of_not_mem hA, indicator_of_not_mem hS]
    _ = (∫ v in A, f v) + (∫ v in S, g v) := hsplit
    _ = _ := by
      congr 1
      rw [show (∫ v in S, g v) = ∫ v in (y + c)..1, g v by
        rw [intervalIntegral.integral_of_le (by linarith : y + c ≤ 1),
          integral_Ioc_eq_integral_Ioo, show S = Ico (y + c) 1 from rfl,
          integral_Ico_eq_integral_Ioo]]
      have hh := intervalIntegral.integral_comp_add_left (a := c) (b := 1 - y) g y
      have hh' : (∫ d in c..(1 - y), g (y + d)) = ∫ v in (y + c)..1, g v := by
        simpa only [show y + (1 - y) = 1 by ring] using hh
      rw [← hh']
      apply intervalIntegral.integral_congr
      intro d _
      dsimp [g]
      have hnum : y + d - x = d + (-1) * (x - y) := by ring
      have hden : (w - (y + d)) ^ 2 = (d + (-1) * (w - y)) ^ 2 := by ring
      rw [hnum, hden]

private theorem leftRow_eq {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {K y c w x : ℝ} (hK : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K)
    (hc : 0 < c) (hw : |w - y| ≤ c / 2)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxc : y - c < x) (hc0 : c ≤ y) :
    leftRow J y c w x =
      (∫ v in Ioo 0 x, k₀ J (v, x) * (1 - x) / (w - 1) ^ 2) +
      (∫ d in c..y, k₀ J (y - d, x) * (d + 1 * (x - y)) /
        (d + 1 * (w - y)) ^ 2) := by
  let A := Ioo 0 x
  let S := Ioc 0 (y - c)
  let f := fun v => k₀ J (v, x) * (1 - x) / (w - 1) ^ 2
  let g := fun v => k₀ J (v, x) * (x - v) / (w - v) ^ 2
  have hk : Measurable (fun v : ℝ => k₀ J (v, x)) :=
    hJ.real_toNNReal.coe_nnreal_real.comp (measurable_id.prodMk measurable_const)
  have hAi : A ⊆ Ioo 0 1 := fun _ hv => ⟨hv.1, hv.2.trans hx.2⟩
  have hSi : S ⊆ Ioo 0 1 := fun _ hv => ⟨hv.1, (hv.2.trans_lt hxc).trans hx.2⟩
  have hsplit := split_row measurableSet_Ioo measurableSet_Ioc hAi hSi
    ((hk.mul measurable_const).div_const ((w - 1) ^ 2) : Measurable f)
    ((hk.mul (measurable_const.sub measurable_id)).div
      ((measurable_const.sub measurable_id).pow_const 2) : Measurable g)
    (C := K * |(1 - x) / (w - 1) ^ 2|) (E := K * (2 / c) ^ 2)
    (fun v hv => by
      rw [mul_div_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_k₀_le (hK _ ⟨hAi hv, hx, hv.2⟩)) (abs_nonneg _))
    (fun v hv => (row_middle_bound hK hc hw
      (show c ≤ |v - y| by linarith [hv.2, neg_abs_le (v - y)])).2
        ⟨hSi hv, hx, hv.2.trans_lt hxc⟩)
  calc
    _ = (∫ v in Ioo (0 : ℝ) 1, A.indicator f v + S.indicator g v) := by
      unfold leftRow
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v hv
      dsimp only
      by_cases hA : v ∈ A
      · have hp : (v, x) ∈ orderedTriangle 0 1 := ⟨hv, hx, hA.2⟩
        rw [indicator_of_mem hp, indicator_of_mem hA, upperKernel]
        by_cases hS : v ∈ S
        · rw [indicator_of_mem hS, if_pos hS.2]
          dsimp [f, g]
          simp only [div_pow, one_pow]
          ring
        · have hh : ¬v ≤ y - c := fun h => hS ⟨hv.1, h⟩
          rw [indicator_of_not_mem hS, if_neg hh]
          dsimp [f]
          simp only [div_pow, one_pow]
          ring
      · have hp : (v, x) ∉ orderedTriangle 0 1 := fun h => hA ⟨hv.1, h.2.2⟩
        have hS : v ∉ S := fun h => hA ⟨h.1, h.2.trans_lt hxc⟩
        simp [indicator_of_not_mem hp, indicator_of_not_mem hA, indicator_of_not_mem hS]
    _ = (∫ v in A, f v) + (∫ v in S, g v) := hsplit
    _ = _ := by
      congr 1
      rw [show (∫ v in S, g v) = ∫ v in (0 : ℝ)..(y - c), g v by
        rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hc0)]]
      have hh := intervalIntegral.integral_comp_sub_left (a := c) (b := y) g y
      rw [sub_self] at hh
      rw [← hh]
      apply intervalIntegral.integral_congr
      intro d _
      dsimp [g]
      have hnum : x - (y - d) = d + 1 * (x - y) := by ring
      have hden : (w - (y - d)) ^ 2 = (d + 1 * (w - y)) ^ 2 := by ring
      rw [hnum, hden]

private theorem bounded_tail {A : Set ℝ} (hA : A ⊆ Ioo (0 : ℝ) 1)
    {f : ℝ → ℝ} {K m w b : ℝ} (hK : 0 ≤ K)
    (hf : ∀ v ∈ A, |f v| ≤ K) (hm : m ∈ Icc 0 1)
    (hb : 0 < b) (hw : b ≤ |w|) :
    |∫ v in A, f v * m / w ^ 2| ≤ K / b ^ 2 := by
  have hvol : (volume : Measure ℝ) (Ioo 0 1) = 1 := by rw [Real.volume_Ioo]; norm_num
  have hmass := (measure_mono hA).trans_eq hvol
  have hsq : b ^ 2 ≤ w ^ 2 := by
    rw [← sq_abs w]
    exact pow_le_pow_left₀ hb.le hw _
  have hw0 := (sq_pos_of_pos hb).trans_le hsq
  have hpt (v : ℝ) (hv : v ∈ A) : ‖f v * m / w ^ 2‖ ≤ K / b ^ 2 := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hm.1,
      abs_of_nonneg (sq_nonneg w)]
    exact (div_le_div_of_nonneg_right
      ((mul_le_mul (hf v hv) hm.2 hm.1 hK).trans_eq (mul_one K)) hw0.le).trans
        (div_le_div_of_nonneg_left hK (sq_pos_of_pos hb) hsq)
  have hh := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (hmass.trans_lt ENNReal.one_lt_top) hpt
  rw [Real.norm_eq_abs, measureReal_def] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left
    (by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) hmass)
    (by positivity)).trans_eq (mul_one _))

/-- The exact uncentered retained-mark moment on the quantile experiment.
The two partner sides each contribute one third of the diagonal density. -/
theorem tendsto_cell_second_moment (μ : Measure (Schedule 1)) [IsFiniteMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : ∀ p : ℝ × ℝ, |J p| ≤ K)
    {y α z s t : ℝ} (hy : 0 < y) (hy' : y < 1) (hα : 0 < α)
    (hJc : ContinuousAt J (y, y)) (hJy : 0 ≤ J (y, y)) (hst : s ≤ t) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      ∫ o, cell y α z s t n o ^ 2 ∂observationLaw μ id)
      atTop (𝓝 ((2 * J (y, y) / 3) * (t - s))) := by
  let w (n : ℕ) := LEANINT.testLevel y z n
  let M := |s| + |t| + |z|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hzM : |z| ≤ M := by dsimp [M]; linarith [abs_nonneg s, abs_nonneg t]
  have hsM : -M ≤ s := by dsimp [M]; linarith [neg_abs_le s, abs_nonneg t, abs_nonneg z]
  have htM : t ≤ M := by dsimp [M]; linarith [le_abs_self t, abs_nonneg s, abs_nonneg z]
  let I (n : ℕ) := Ioc (y + scale n * s) (y + scale n * t)
  have hspan {n : ℕ} (hr : 0 ≤ scale n) {x : ℝ} (hx : x ∈ I n) :
      |x - y| ≤ M * scale n := by
    have hl := mul_le_mul_of_nonneg_left hsM hr
    have hh := mul_le_mul_of_nonneg_left htM hr
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hgeom := eventually_cutoff_geometry (z := z) (R := M) hy hy' hα
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hbounds : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) ∧ 0 < cutoff α n ∧
      cutoff α n ≤ y ∧ cutoff α n ≤ 1 - y ∧ |w n - y| ≤ cutoff α n / 2 ∧
      M * scale n < cutoff α n / 2 := by
    filter_upwards [hn.eventually_gt_atTop 1, hgeom] with n hn' h
    exact ⟨hn', h.1, h.2.1, h.2.2.1, h.2.2.2.1, by
      simpa only [mul_comm M, abs_of_nonneg hM] using h.2.2.2.2⟩
  apply tendsto_integrated_cell (info := fun n x =>
    rightRow J y (cutoff α n) (w n) x + leftRow J y (cutoff α n) (w n) x) hst
  · intro n
    exact (measurable_rightRow hJ ..).add (measurable_leftRow hJ ..)
  · filter_upwards [hbounds] with n ⟨hn', hc, hc0, hc1, hw, hsmall⟩
    have hr := (scale_pos hn').le
    have ha := mul_le_mul_of_nonneg_left hsM hr
    have hb := mul_le_mul_of_nonneg_left htM hr
    rw [mul_neg, mul_comm (scale n) M] at ha
    rw [mul_comm (scale n) M] at hb
    have hlow := (neg_le_neg hsmall.le).trans ha
    have hhigh := hb.trans hsmall.le
    exact retained_second_moment_rows μ hJ hμ (fun p _ => hK p) hr hc hw hc0 hc1
      (by simpa only [sub_eq_add_neg] using add_le_add_left hlow y)
      (add_le_add_left hhigh y)
  let DL : ℝ × ℝ → ℝ := fun p => k₀ J (y - p.2, p.1)
  let DR : ℝ × ℝ → ℝ := fun p => k₀ J (p.1, y + p.2)
  have hk : Measurable (k₀ J) := hJ.real_toNNReal.coe_nnreal_real
  have hkc : ContinuousAt (k₀ J) (y, y) :=
    continuous_subtype_val.continuousAt.comp
      (continuous_real_toNNReal.continuousAt.comp hJc)
  have hDL : ContinuousAt DL (y, 0) := by
    have h : Continuous (fun p : ℝ × ℝ => (y - p.2, p.1)) :=
      ((continuous_const.sub continuous_snd).prodMk
      (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)))
    exact (show ContinuousAt DL (y, 0) by
      apply ContinuousAt.comp (f := fun p : ℝ × ℝ => (y - p.2, p.1)) (g := k₀ J) _ h.continuousAt
      simpa only [sub_zero] using hkc)
  have hDR : ContinuousAt DR (y, 0) := by
    have h : Continuous (fun p : ℝ × ℝ => (p.1, y + p.2)) :=
      (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).prodMk
      (continuous_const.add continuous_snd)
    apply ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.1, y + p.2)) (g := k₀ J) _ h.continuousAt
    simpa only [add_zero] using hkc
  have hDL0 : DL (y, 0) = J (y, y) := by
    dsimp [DL, k₀]
    rw [sub_zero, max_eq_left hJy]
  have hDR0 : DR (y, 0) = J (y, y) := by
    dsimp [DR, k₀]
    rw [add_zero, max_eq_left hJy]
  have hL := retained_partner_information (D := DL) (e := 1) (K := K) hα hy hM hzM
    (by norm_num) (hk.comp ((measurable_const.sub measurable_snd).prodMk measurable_fst))
    hDL (Eventually.of_forall fun _ _ _ _ _ => abs_k₀_le (hK _))
  have hR := retained_partner_information (D := DR) (e := -1) (K := K) hα (sub_pos.mpr hy') hM hzM
    (by norm_num) (hk.comp (measurable_fst.prodMk (measurable_const.add measurable_snd)))
    hDR (Eventually.of_forall fun _ _ _ _ _ => abs_k₀_le (hK _))
  let C := K / (y / 2) ^ 2 + K / ((1 - y) / 2) ^ 2
  have hK0 := (abs_nonneg _).trans (hK (y, y))
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  filter_upwards [hbounds, hL (ε / 3) hε', hR (ε / 3) hε',
    (Real.tendsto_log_atTop.comp hn).eventually_gt_atTop (6 * C / ε)]
    with n ⟨hn', hc, hc0, hc1, hw, hsmall⟩ hl hr hlog
  intro x hx
  have hL0 := Real.log_pos hn'
  have hxc := hspan (scale_pos hn').le hx
  have hx' := abs_le.mp hxc
  have hlo := (neg_lt_neg hsmall).trans_le hx'.1
  have hhi := hx'.2.trans_lt hsmall
  have hi : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [hlo, hc0, hy],
    by linarith only [hhi, hc1, hy']⟩
  have hl' := hl x hxc
  have hr' := hr x hxc
  have hwe : w n - y = scale n * z := by
    change y + scale n * z - y = _
    ring
  rw [hDL0] at hl'
  rw [hDR0] at hr'
  rw [rightRow_eq hJ (fun p _ => hK p) hc hw hi (by linarith only [hhi, hc]) hc1,
    leftRow_eq hJ (fun p _ => hK p) hc hw hi (by linarith only [hlo, hc]) hc0]
  let TL := ∫ v in Ioo 0 x, k₀ J (v, x) * (1 - x) / (w n - 1) ^ 2
  let TR := ∫ v in Ioo x 1, k₀ J (x, v) * x / (w n) ^ 2
  let IL := ∫ d in cutoff α n..y, DL (x, d) * (d + 1 * (x - y)) /
    (d + 1 * (scale n * z)) ^ 2
  let IR := ∫ d in cutoff α n..(1 - y), DR (x, d) * (d + (-1) * (x - y)) /
    (d + (-1) * (scale n * z)) ^ 2
  have hTL : |TL| ≤ K / ((1 - y) / 2) ^ 2 :=
    bounded_tail (fun v hv => ⟨hv.1, hv.2.trans hi.2⟩) hK0
      (fun v _ => abs_k₀_le (hK (v, x))) ⟨by linarith [hi.2], by linarith [hi.1]⟩
      (half_pos (sub_pos.mpr hy')) (by linarith [(abs_le.mp hw).2, neg_abs_le (w n - 1)])
  have hTR : |TR| ≤ K / (y / 2) ^ 2 :=
    bounded_tail (fun v hv => ⟨hi.1.trans hv.1, hv.2⟩) hK0
      (fun v _ => abs_k₀_le (hK (x, v))) ⟨hi.1.le, hi.2.le⟩ (half_pos hy)
      (by linarith [(abs_le.mp hw).1, le_abs_self (w n)])
  have ht : |(TR + TL) / Real.log n| < ε / 6 := by
    rw [abs_div, abs_of_pos hL0, div_lt_iff₀ hL0]
    have hlog' : 6 * C / ε < Real.log n := hlog
    have hh : C < ε / 6 * Real.log n := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : 0 < (6 : ℝ)), mul_comm C 6]
      simpa only [mul_comm (Real.log n) ε] using (div_lt_iff₀ hε).mp hlog'
    exact ((abs_add_le ..).trans (add_le_add hTR hTL)).trans_lt hh
  rw [hwe]
  change |(TR + IR + (TL + IL)) / Real.log n - 2 * J (y, y) / 3| < ε
  rw [show (TR + IR + (TL + IL)) / Real.log n - 2 * J (y, y) / 3 =
      (TR + TL) / Real.log n + (IR / Real.log n - J (y, y) / 3) +
        (IL / Real.log n - J (y, y) / 3) by ring]
  exact ((abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)).trans_lt
    (by change |(TR + TL) / Real.log n| +
          |IR / Real.log n - J (y, y) / 3| + |IL / Real.log n - J (y, y) / 3| < ε
        change |IR / Real.log n - J (y, y) / 3| < ε / 3 at hr'
        change |IL / Real.log n - J (y, y) / 3| < ε / 3 at hl'
        linarith)

#print axioms tendsto_cell_second_moment

/-- The uncentered second-moment premise of LEANINT4, from the compact
sampling assumptions. The limit holds for every positive cutoff exponent. -/
theorem compact_design_cell_second_moment
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀, t₀)) {α : ℝ} (hα : 0 < α)
    {z s t : ℝ} (hst : s ≤ t) :
    let y := ProbabilityTheory.cdf ν t₀
    let μ := compactScheduleLaw a b k (ProbabilityTheory.cdf ν)
    Tendsto (fun n : ℕ => (n : ℝ) *
      ∫ o, cell y α z s t n o ^ 2 ∂observationLaw μ id)
      atTop (𝓝 ((2 * (k (t₀, t₀) / f t₀ ^ 2) / 3) * (t - s))) := by
  intro y μ
  have hab := ht.1.trans ht.2
  obtain ⟨hcdf, hFa, hFb, hd⟩ := compact_event_cdf hab hf
    (fun x hx => (hpos x hx).le) ν hν
  have hder (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (ProbabilityTheory.cdf ν) (f x) x ∧ 0 < f x :=
    ⟨hd x hx, hpos x (Ioo_subset_Icc_self hx)⟩
  obtain ⟨Q, hQc, hQ, hmono, hright, hleft⟩ := compact_inverse hab hcdf hFa hFb hder
  have hy : y ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨u, hu, he⟩ := hQ.surjOn ht
    simpa only [y, ← he, hright u hu] using hu
  have hderQ (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) := hder (Q u) (hQ.mapsTo hu)
  have hFm := (ProbabilityTheory.monotone_cdf ν).measurable
  letI : IsProbabilityMeasure μ := compactScheduleLaw_probability hFm hQ hmono hright
    (fun _ _ => hQc.continuousAt) hderQ
  have hraw : μ.map visitPair = originalDesign 0 1 (quantileDensity Q f k) :=
    compactScheduleLaw_pair hFm hQ hmono hright (fun _ _ => hQc.continuousAt) hderQ
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2}
  let g (p : ℝ × ℝ) := k p / (f p.1 * f p.2)
  have hg : ContinuousOn g T := hk.div
    ((hf.comp continuous_fst.continuousOn (fun _ hp => hp.1)).mul
      (hf.comp continuous_snd.continuousOn (fun _ hp => hp.2.1)))
    (fun p hp => mul_ne_zero (hpos p.1 hp.1).ne' (hpos p.2 hp.2.1).ne')
  have hT : IsCompact T := by
    have heq : T = (Icc a b ×ˢ Icc a b) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
      ext p
      simp only [T, mem_setOf_eq, mem_inter_iff, mem_prod, and_assoc]
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_fst continuous_snd)
  obtain ⟨K, hK⟩ := hT.bddAbove_image hg.abs
  let q (x : ℝ) := max a (min b (Q x))
  have hq (x : ℝ) : q x ∈ Icc a b := ⟨le_max_left .., max_le hab.le (min_le_left ..)⟩
  have hqeq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : q x = Q x := by
    dsimp [q]
    rw [min_eq_right (hQ.mapsTo hx).2.le, max_eq_right (hQ.mapsTo hx).1.le]
  have hqc : Continuous q := continuous_const.max (continuous_const.min hQc)
  let P (p : ℝ × ℝ) := (min (q p.1) (q p.2), max (q p.1) (q p.2))
  have hPc : Continuous P :=
    ((hqc.comp continuous_fst).min (hqc.comp continuous_snd)).prodMk
      ((hqc.comp continuous_fst).max (hqc.comp continuous_snd))
  have hPT : ∀ p, P p ∈ T := fun p =>
    ⟨⟨le_min (hq p.1).1 (hq p.2).1, (min_le_left ..).trans (hq p.1).2⟩,
     ⟨(hq p.1).1.trans (le_max_left ..), max_le (hq p.1).2 (hq p.2).2⟩,
     (min_le_left ..).trans (le_max_left ..)⟩
  let J := g ∘ P
  have hJ : Continuous J := continuous_iff_continuousOn_univ.mpr
    (hg.comp hPc.continuousOn (fun p _ => hPT p))
  have hmatch : μ.map visitPair = originalDesign 0 1 J := by
    rw [hraw]
    apply LEANH1.design_eq_of_eqOn_triangle
    intro p hp
    have horder := (hmono hp.1 hp.2.1 hp.2.2).le
    simp [J, P, g, quantileDensity, hqeq _ hp.1, hqeq _ hp.2.1, min_eq_left horder,
      max_eq_right horder]
  have hdiag : J (y, y) = k (t₀, t₀) / f t₀ ^ 2 := by
    have hd := diagonal_density (f := f) k (hleft t₀ ht)
    simpa only [J, Function.comp_apply, P, min_self, max_self, hqeq y hy, g,
      quantileDensity] using hd
  have hJ0 : 0 ≤ J (y, y) := by
    rw [hdiag]
    exact (div_pos hkpos (sq_pos_of_pos (hpos t₀ (Ioo_subset_Icc_self ht)))).le
  have hlim := tendsto_cell_second_moment μ hJ.measurable hmatch
    (fun p => hK (mem_image_of_mem (fun p => |g p|) (hPT p)))
    hy.1 hy.2 hα hJ.continuousAt hJ0 (z := z) hst
  rwa [hdiag] at hlim

#print axioms compact_design_cell_second_moment

end
end GW.LEANJ2
