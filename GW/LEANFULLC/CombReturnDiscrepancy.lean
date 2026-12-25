import GW.LEANFULLC.CombHalfLines
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! The signed score comparison uses monotone summands of the
fitted error on a peak interval. No continuity of the fit is needed. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

set_option maxHeartbeats 600000

private theorem integrable_of_bounds {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} {M : ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x)
    (hM : ∀ x, f x ≤ M) : Integrable f μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (h₀ x)] using hM x)

theorem monotone_integral_discrepancy {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {R M : ℝ} {f : ℝ → ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hcut : ∀ q : ℚ, |μ.real (Iic (q : ℝ)) - ν.real (Iic (q : ℝ))| ≤ R)
    (hf : Monotone f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ M) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 2*R*M := by
  let tail (η : Measure ℝ) (t : ℝ) := η.real {x | t < f x}
  have htail (η : Measure ℝ) [IsFiniteMeasure η] : Antitone (tail η) :=
    fun _ _ hab => measureReal_mono (fun _ hx => hab.trans_lt hx)
  have hI (η : Measure ℝ) [IsFiniteMeasure η] :
      IntegrableOn (tail η) (Ioc 0 M) := by
    refine ((integrableOn_const (C := η.real univ)).2 (Or.inr measure_Ioc_lt_top)).mono'
      (htail η).measurable.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  have hcutoff (η : Measure ℝ) [IsFiniteMeasure η] :
      (∫ x, f x ∂η) = ∫ t in Ioc 0 M, tail η t := by
    have hi : Integrable f η := integrable_of_bounds hf.measurable h₀ h₁
    rw [hi.integral_eq_integral_meas_lt (ae_of_all η h₀)]
    change (∫ t in Ioi (0 : ℝ), tail η t) = ∫ t in Ioc (0 : ℝ) M, tail η t
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
      (fun _ ht => ht.1)
    intro t ht
    have hMt : M < t := lt_of_not_ge fun htM => ht.2 ⟨ht.1, htM⟩
    have hset : {x | t < f x} = ∅ := by
      ext x
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun hx => (hMt.trans hx).not_le (h₁ x)
    simp [tail, hset]
  rw [hcutoff μ, hcutoff ν, ← integral_sub (hI μ) (hI ν)]
  have hpoint (t : ℝ) : |tail μ t - tail ν t| ≤ 2*R :=
    upper_set_discrepancy hR hcut (fun _ _ hxy hx => (show t < f _ from hx).trans_le (hf hxy))
  calc
    |∫ t in Ioc 0 M, (tail μ t - tail ν t)| ≤
        ∫ t in Ioc 0 M, |tail μ t - tail ν t| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc (0 : ℝ) M, 2*R :=
      integral_mono_ae ((hI μ).sub (hI ν)).abs
        ((integrableOn_const (C := 2*R)).2 (Or.inr measure_Ioc_lt_top)) (ae_of_all _ hpoint)
    _ = 2*R*M := by
      rw [integral_const, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
        Real.volume_real_Ioc_of_le hM, sub_zero, smul_eq_mul, mul_comm]

/-- The peak interval can contain atoms at either endpoint or at a
jump of the fit. A rational half-line discrepancy still bounds the
linear term of (S10.9). -/
theorem comb_linear_score_discrepancy {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {R l r y η : ℝ} {F : ℝ → ℝ}
    (hR : 0 ≤ R) (hlr : l ≤ r) (hgap : (235/1000 : ℝ) ≤ y-r)
    (hη : 0 ≤ η) (hwidth : r-l ≤ η)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc l r) (hν : ∀ᵐ x ∂ν, x ∈ Icc l r)
    (hF : MonotoneOn F (Icc l r)) (herr : ∀ x ∈ Icc l r, |F x-x| ≤ η)
    (hcut : ∀ q : ℚ, |μ.real (Iic (q : ℝ)) - ν.real (Iic (q : ℝ))| ≤ R) :
    |(∫ x, (F x-x)/(y-x)^2 ∂μ) - ∫ x, (F x-x)/(y-x)^2 ∂ν| ≤ 500*η*R := by
  let c (x : ℝ) := max l (min r x)
  have hc : Monotone c := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
  have hmem (x : ℝ) : c x ∈ Icc l r := ⟨le_max_left _ _, max_le hlr (min_le_left _ _)⟩
  have hfix {x : ℝ} (hx : x ∈ Icc l r) : c x = x := by
    simp only [c, min_eq_right hx.2, max_eq_right hx.1]
  let w (x : ℝ) := 1/(y-c x)^2
  have hpos (x : ℝ) : 0 < y-c x := by linarith only [hgap, (hmem x).2]
  have hw₀ (x : ℝ) : 0 ≤ w x := by dsimp [w]; positivity
  have hwmono : Monotone w := by
    intro x z hxz
    apply one_div_le_one_div_of_le (sq_pos_of_pos (hpos z))
    have hd : y-c z ≤ y-c x := sub_le_sub_left (hc hxz) _
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (add_nonneg (hpos x).le (hpos z).le)]
  have hw₁ (x : ℝ) : w x ≤ 19 := by
    have hg : (235/1000 : ℝ) ≤ y-c x := by linarith only [hgap, (hmem x).2]
    have hg' : (235/1000 : ℝ)^2 ≤ (y-c x)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hg)
        (add_nonneg (hpos x).le (by norm_num : (0:ℝ) ≤ 235/1000))]
    exact (one_div_le_one_div_of_le (by norm_num) hg').trans (by norm_num)
  let f (x : ℝ) := (F (c x)-F l)*w x
  let g (x : ℝ) := (c x-l)*w x
  have hf₀ (x : ℝ) : 0 ≤ F (c x)-F l :=
    sub_nonneg.mpr (hF ⟨le_rfl, hlr⟩ (hmem x) (hmem x).1)
  have hg₀ (x : ℝ) : 0 ≤ c x-l := sub_nonneg.mpr (hmem x).1
  have hf : Monotone f := fun a b hab => mul_le_mul
    (sub_le_sub_right (hF (hmem a) (hmem b) (hc hab)) _) (hwmono hab) (hw₀ a) (hf₀ b)
  have hg : Monotone g := fun a b hab => mul_le_mul
    (sub_le_sub_right (hc hab) _) (hwmono hab) (hw₀ a) (hg₀ b)
  have hfpos (x : ℝ) : 0 ≤ f x := mul_nonneg (hf₀ x) (hw₀ x)
  have hgpos (x : ℝ) : 0 ≤ g x := mul_nonneg (hg₀ x) (hw₀ x)
  have hFleft := herr l ⟨le_rfl, hlr⟩
  have hfbound (x : ℝ) : f x ≤ 57*η := by
    have hcx := (hmem x).2
    have h₁ := (abs_le.1 (herr (c x) (hmem x))).2
    have h₂ := (abs_le.1 hFleft).1
    calc
      f x ≤ (3*η)*19 := mul_le_mul (by linarith only [hcx, h₁, h₂, hwidth])
        (hw₁ x) (hw₀ x) (by positivity)
      _ = 57*η := by ring
  have hgbound (x : ℝ) : g x ≤ 19*η := by
    have hcx := (hmem x).2
    calc
      g x ≤ η*19 := mul_le_mul (by linarith only [hcx, hwidth]) (hw₁ x) (hw₀ x) hη
      _ = 19*η := by ring
  have hfD := monotone_integral_discrepancy hR (by positivity : 0 ≤ 57*η) hcut hf hfpos hfbound
  have hgD := monotone_integral_discrepancy hR (by positivity : 0 ≤ 19*η) hcut hg hgpos hgbound
  have hwD := monotone_integral_discrepancy hR (by norm_num : (0:ℝ) ≤ 19) hcut hwmono hw₀ hw₁
  have heq (σ : Measure ℝ) [IsFiniteMeasure σ] (hs : ∀ᵐ x ∂σ, x ∈ Icc l r) :
      (∫ x, (F x-x)/(y-x)^2 ∂σ) =
      (∫ x, f x ∂σ) - (∫ x, g x ∂σ) + (F l-l)*(∫ x, w x ∂σ) := by
    have hfi := integrable_of_bounds (μ := σ) hf.measurable hfpos hfbound
    have hgi := integrable_of_bounds (μ := σ) hg.measurable hgpos hgbound
    have hwi := integrable_of_bounds (μ := σ) hwmono.measurable hw₀ hw₁
    rw [← integral_const_mul, ← integral_sub hfi hgi]
    have hsum := integral_add (hfi.sub hgi) (hwi.const_mul (F l-l))
    refine Eq.trans ?_ hsum
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    change (F x-x)/(y-x)^2 = (f x-g x)+(F l-l)*w x
    simp only [f, g, w, hfix hx, div_eq_mul_inv, one_mul]
    ring
  rw [heq μ hμ, heq ν hν]
  let a := (∫ x, f x ∂μ) - ∫ x, f x ∂ν
  let b := (∫ x, g x ∂μ) - ∫ x, g x ∂ν
  let d := (∫ x, w x ∂μ) - ∫ x, w x ∂ν
  calc
    _ = |a-b+(F l-l)*d| := by congr 1; dsimp [a, b, d]; ring
    _ ≤ |a|+|b|+|F l-l| * |d| := by
      simpa only [abs_mul] using (abs_add_le (a-b) ((F l-l)*d)).trans
        (add_le_add_right (abs_sub a b) _)
    _ ≤ 2*R*(57*η)+2*R*(19*η)+η*(2*R*19) :=
      add_le_add (add_le_add hfD hgD) (mul_le_mul hFleft hwD (abs_nonneg _) hη)
    _ ≤ 500*η*R := by nlinarith [mul_nonneg hη hR]

#print axioms monotone_integral_discrepancy
#print axioms comb_linear_score_discrepancy

end GW.LEANFULLC
