import GW.LEANFULLB.FixedTruthEvents
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Global coarse bounds for the monotone fit in (S15.3). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open LEANJ4A (preliminaryRadius)

private theorem visit_lower_unit {μ : Design} (h : VisitsBoundedBelow (visitMeasure μ)) :
    ∃ c > (0 : ℝ), ENNReal.ofReal c • (volume : Measure ℝ).restrict (Icc 0 1) ≤ rowMeasure μ := by
  obtain ⟨m, ⟨c, hc, hm⟩, hlaw⟩ := h
  refine ⟨c, hc, ?_⟩
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 1)), rowMeasure_eq, two_smul]
  apply le_trans ?_ (Measure.le_add_right le_rfl)
  rw [hlaw, densityOn, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with x hx
  exact ENNReal.ofReal_le_ofReal (hm x (Ioo_subset_Icc_self hx))

/-- The monotone fit stays at least half as far from the identity on a
one-sided interval. Its length is half the error at the point. -/
theorem fixed_truth_point_error_cube {F : ℝ → ℝ} (hF : Monotone F)
    (hunit : ∀ t, F t ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    ENNReal.ofReal (|F t-t|^3/8) ≤ ∫⁻ x in Icc (0 : ℝ) 1, sqError F id x := by
  let e := |F t-t|
  have he : 0 ≤ e := abs_nonneg _
  have hval := hunit t
  have hpersist : ∃ a b : ℝ, b-a = e/2 ∧ Icc a b ⊆ Icc 0 1 ∧
      ∀ x ∈ Icc a b, e/2 ≤ |F x-x| := by
    by_cases hs : 0 ≤ F t-t
    · have hpos : e = F t-t := abs_of_nonneg hs
      refine ⟨t, t+e/2, by ring, fun x hx => ⟨?_, ?_⟩, fun x hx => ?_⟩
      · exact ht.1.trans hx.1
      · linarith [hx.2, ht.2, hval.2]
      · exact (show e/2 ≤ F x-x by linarith [hF hx.1, hx.2]).trans (le_abs_self _)
    · have hneg : e = -(F t-t) := abs_of_neg (lt_of_not_ge hs)
      refine ⟨t-e/2, t, by ring, fun x hx => ⟨?_, ?_⟩, fun x hx => ?_⟩
      · linarith [hx.1, ht.1, hval.1]
      · exact hx.2.trans ht.2
      · exact (show e/2 ≤ -(F x-x) by linarith [hF hx.2, hx.1]).trans (neg_le_abs _)
  obtain ⟨a, b, hlen, hsub, herror⟩ := hpersist
  let V := (volume : Measure ℝ).restrict (Icc 0 1)
  have hminor : (Icc a b).indicator (fun _ => ENNReal.ofReal ((e/2)^2)) ≤ sqError F id := by
    intro x
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx]
      apply ENNReal.ofReal_le_ofReal
      simpa only [sq_abs, sqError, id_eq] using pow_le_pow_left₀ (by positivity) (herror x hx) 2
    · rw [indicator_of_not_mem hx]
      exact zero_le _
  have h := lintegral_mono (μ := V) hminor
  rw [lintegral_indicator_const measurableSet_Icc, show V (Icc a b) =
      ENNReal.ofReal (e/2) by
        dsimp only [V]
        rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub, Real.volume_Icc, hlen],
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (show ENNReal.ofReal (e^3/8) = ENNReal.ofReal ((e/2)^2*(e/2)) by
    congr 1
    ring).trans_le h

/-- A weighted radius gives the cube-root sup bound and the first-power
integrated error bound for every monotone unit-valued fit. -/
theorem fixed_truth_coarse_of_ball {μ : Design} {F : ℝ → ℝ} (hF : Monotone F)
    (hunit : ∀ t, F t ∈ Icc (0 : ℝ) 1)
    {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R)
    (hlower : ENNReal.ofReal c • (volume : Measure ℝ).restrict (Icc 0 1) ≤ rowMeasure μ)
    (hfit : (∫⁻ x, sqError F id x ∂rowMeasure μ) ≤ ENNReal.ofReal (c*R^2)) :
    (∀ t ∈ Icc (0 : ℝ) 1, |F t-t| ≤ 2 * R ^ (2/3 : ℝ)) ∧
      (∫ x in Icc (0 : ℝ) 1, |F x-x|) ≤ R := by
  let V := (volume : Measure ℝ).restrict (Icc 0 1)
  have hle := (lintegral_mono' hlower (le_refl (sqError F id))).trans hfit
  rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul hc.le] at hle
  have henergy : (∫⁻ x, sqError F id x ∂V) ≤ ENNReal.ofReal (R^2) :=
    (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp hle
  have hCube : (2 * R ^ (2/3 : ℝ))^3 = 8*R^2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hR,
      show (2/3 : ℝ)*(3 : ℕ) = 2 by norm_num, Real.rpow_two]
    norm_num
  constructor
  · intro t ht
    have h := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg R)).mp
      ((fixed_truth_point_error_cube hF hunit ht).trans henergy)
    have h' : |F t-t|^3 ≤ (2 * R ^ (2/3 : ℝ))^3 := by rw [hCube]; linarith
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp h'
  · let e := fun x : ℝ => |F x-x|
    have hm : Measurable e := (hF.measurable.sub measurable_id).abs
    have hbound : ∀ᵐ x ∂V, e x ≤ 1 := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
        with x hx
      have hval := hunit x
      exact abs_le.mpr ⟨by linarith [hx.2, hval.1], by linarith [hx.1, hval.2]⟩
    have hLp : MemLp e (ENNReal.ofReal 2) V :=
      MemLp.of_bound hm.aestronglyMeasurable 1 (hbound.mono fun x hx =>
        (Real.norm_of_nonneg (abs_nonneg (F x-x))).trans_le hx)
    have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) V := memLp_const _
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := V)
      (show Real.HolderConjugate 2 2 from Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
      (ae_of_all _ fun x => abs_nonneg (F x-x)) (ae_of_all _ fun _ => zero_le_one) hLp hOne
    have hMass : (∫ _ : ℝ, (1 : ℝ) ∂V) = 1 := by
      simp [V, Measure.real, Real.volume_Icc]
    simp only [mul_one, Real.rpow_two, one_pow, hMass, Real.one_rpow] at hCS
    have hInt := integral_eq_lintegral_of_nonneg_ae (μ := V)
      (ae_of_all _ fun x => sq_nonneg (e x)) (hm.pow_const 2).aestronglyMeasurable
    have hSq : (∫ x, e x ^ 2 ∂V) ≤ R^2 := by
      rw [hInt, show (fun x => ENNReal.ofReal (e x ^ 2)) = sqError F id by
        funext x
        simp only [e, sq_abs, sqError, id_eq]]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henergy).trans_eq
        (ENNReal.toReal_ofReal (sq_nonneg _))
    change (∫ x, e x ∂V) ≤ R
    refine hCS.trans ?_
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hR]
    exact Real.sqrt_le_sqrt hSq

/-- The two global coarse bounds, the rectangles and the short-gap
exclusion all hold on the same event for every maximizing CDF. -/
theorem eventual_fixed_truth_coarse_and_short_gap {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y B₀ : ℝ}
    (hy : y ∈ Icc 0 1) (hzero : J (y,y) = 0) (hB₀ : 0 ≤ B₀) :
    ∀ ε > (0 : ℝ), ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (mixedSamples μ n) (ENNReal.ofReal ε)
        (fun row => LEANFULLA.RectangleCounts μ row ∧
          (∀ i : Fin n, row i ∉ fixedTruthShortCells y ((n : ℝ) ^ (-(1/5) : ℝ))
            (4*B₀*slowerRate n)) ∧
          ∀ F ∈ maximizingCDFs row,
            (∀ t ∈ Icc (0 : ℝ) 1, |F t-t| ≤
              C * (n : ℝ) ^ (-(2/9) : ℝ) * Real.log n ^ (1/9 : ℝ)) ∧
            (∫ x in Icc (0 : ℝ) 1, |F x-x|) ≤ C * cubeRate n * Real.log n ^ (1/6 : ℝ)) := by
  obtain ⟨c, hc, hdom⟩ := visit_lower_unit hvisit
  obtain ⟨K, hK, hevent⟩ := eventual_fixed_truth_short_gap_and_fitting hμ hy hzero hB₀
  intro ε hε
  obtain ⟨B, hB, hevent⟩ := hevent ε hε
  let s := Real.sqrt ((K*16).toReal/c)
  let C := max (2*(s*B) ^ (2/3 : ℝ)) (s*B)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hcoeff : c*s^2 = (K*16).toReal := by
    rw [show s^2 = (K*16).toReal/c from Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨C, (mul_nonneg hs hB.le).trans (le_max_right _ _), ?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hevent, hNat.eventually_gt_atTop 1] with n hevent hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hlog := Real.log_nonneg hn.le
  let R := s * preliminaryRadius B n
  have hRlin : R = s*B * (n : ℝ) ^ (-(1/3) : ℝ) * Real.log n ^ (1/6 : ℝ) := by
    dsimp only [R, preliminaryRadius]
    ring
  have hR : 0 ≤ R := by rw [hRlin]; positivity
  have hRpow : R ^ (2/3 : ℝ) =
      (s*B) ^ (2/3 : ℝ) * (n : ℝ) ^ (-(2/9) : ℝ) * Real.log n ^ (1/9 : ℝ) := by
    rw [hRlin, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hn₀.le, ← Real.rpow_mul hlog,
      show (-(1/3) : ℝ)*(2/3) = -(2/9) by norm_num,
      show (1/6 : ℝ)*(2/3) = 1/9 by norm_num]
  have hbudget : K * 16 * ENNReal.ofReal (preliminaryRadius B n ^ 2) =
      ENNReal.ofReal (c*R^2) := by
    rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hK.ne (by norm_num)),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← hcoeff]
    congr 1
    dsimp only [R]
    ring
  refine hevent.mono le_rfl fun _ h => ⟨h.1, h.2.1, fun F hF => ?_⟩
  have hball := (h.2.2 F hF).trans_eq hbudget
  obtain ⟨ν, _, rfl⟩ := hF.1
  have hcoarse := fixed_truth_coarse_of_ball (monotone_cdf ν)
    (fun t => ⟨cdf_nonneg ν t, cdf_le_one ν t⟩) hc hR hdom hball
  constructor
  · intro t ht
    refine (hcoarse.1 t ht).trans ?_
    rw [hRpow, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  · refine hcoarse.2.trans ?_
    rw [hRlin, cubeRate]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

#print axioms fixed_truth_point_error_cube
#print axioms fixed_truth_coarse_of_ball
#print axioms eventual_fixed_truth_coarse_and_short_gap

end GW.LEANFULLB
