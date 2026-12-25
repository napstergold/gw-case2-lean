import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Reflected smoothing of bounded measurable coefficients in (R6). -/

open MeasureTheory Set
open scoped Convolution ContDiff

namespace GW.LEANFULLC

private abbrev I := Icc (0 : ℝ) 1

/-- Fold at 0 and 1. Values outside [-1, 2] only serve to keep the
extension bounded on the whole line. -/
def reflectUnit (x : ℝ) : ℝ := min 1 (max 0 (min |x| (2 - x)))

theorem reflectUnit_mem (x : ℝ) : reflectUnit x ∈ I := by
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem reflectUnit_displacement {x z : ℝ} (hx : x ∈ I) (hz : |z| ≤ 1) :
    |reflectUnit (x-z) - x| ≤ |z| := by
  have h₀ := hx.1
  have h₁ := hx.2
  rcases abs_le.mp hz with ⟨hz₀, hz₁⟩
  rcases le_or_gt (x-z) 0 with h | h
  · have hb : -(x-z) ≤ 1 := by linarith
    have hc : 0 ≤ -(x-z) := by linarith
    have hd : -(x-z) ≤ 2-(x-z) := by linarith
    rw [reflectUnit, abs_of_nonpos h, min_eq_left hd, max_eq_right hc, min_eq_right hb]
    exact abs_le.mpr ⟨by linarith [le_abs_self z], by linarith [le_abs_self z]⟩
  · rw [reflectUnit, abs_of_pos h]
    rcases le_or_gt (x-z) 1 with h' | h'
    · have hle : x-z ≤ 2-(x-z) := by linarith
      rw [min_eq_left hle, max_eq_right h.le, min_eq_right h']
      rw [show x-z-x = -z by ring, abs_neg]
    · have hle : 2-(x-z) ≤ x-z := by linarith
      have hp : 0 ≤ 2-(x-z) := by linarith
      have hlt : 2-(x-z) ≤ 1 := by linarith
      rw [min_eq_right hle, max_eq_right hp, min_eq_right hlt]
      exact abs_le.mpr ⟨by linarith [neg_le_abs z], by linarith [neg_le_abs z]⟩

private noncomputable def unitBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def roughMollifier (δ x : ℝ) : ℝ :=
  unitBump.normed volume (x / δ) / δ

theorem roughMollifier_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ roughMollifier δ x :=
  div_nonneg (unitBump.nonneg_normed _) hδ.le

theorem roughMollifier_zero {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x|) :
    roughMollifier δ x = 0 := by
  have hz : x / δ ∉ Function.support (unitBump.normed volume) := by
    rw [unitBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_div,
      abs_of_pos hδ]
    exact not_lt.mpr ((le_div_iff₀ hδ).mpr (by simpa [unitBump] using hx))
  rw [roughMollifier, show unitBump.normed volume (x / δ) = 0 from not_not.mp hz, zero_div]

theorem roughMollifier_integral {δ : ℝ} (hδ : 0 < δ) :
    (∫ x, roughMollifier δ x) = 1 := by
  simp only [roughMollifier, integral_div]
  rw [Measure.integral_comp_div, unitBump.integral_normed, abs_of_pos hδ]
  simp [hδ.ne']

theorem roughMollifier_smooth {δ : ℝ} {n : ℕ∞} :
    ContDiff ℝ n (roughMollifier δ) :=
  (unitBump.contDiff_normed.comp (contDiff_id.div_const δ)).div_const δ

theorem roughMollifier_compact {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (roughMollifier δ) := by
  apply HasCompactSupport.intro (K := Icc (-δ) δ) isCompact_Icc
  intro x hx
  exact roughMollifier_zero hδ (le_of_lt (not_le.mp (fun h => hx (abs_le.mp h))))

private theorem continuous_reflectUnit : Continuous reflectUnit :=
  continuous_const.min
    (continuous_const.max (continuous_id.abs.min (continuous_const.sub continuous_id)))

/-- The reflected coefficient is convolved in the first coordinate only. -/
noncomputable def reflectedSmooth (δ : ℝ) (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, roughMollifier δ z * b (reflectUnit (x-z))

private theorem reflectedSmooth_integrable {δ : ℝ} (hδ : 0 < δ)
    {b : ℝ → ℝ} (hb : Measurable b) {B : ℝ} (hB : ∀ x ∈ I, |b x| ≤ B) (x : ℝ) :
    Integrable (fun z => roughMollifier δ z * b (reflectUnit (x-z))) := by
  have hi : Integrable (roughMollifier δ) volume :=
    (roughMollifier_smooth (δ := δ) (n := 0)).continuous.integrable_of_hasCompactSupport
      (roughMollifier_compact hδ)
  apply (hi.norm.mul_const B).mono'
    (((roughMollifier_smooth (δ := δ) (n := 0)).continuous.measurable.mul
      (hb.comp (continuous_reflectUnit.measurable.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable)
  exact ae_of_all _ fun z => by
    change ‖roughMollifier δ z * b (reflectUnit (x-z))‖ ≤ ‖roughMollifier δ z‖ * B
    rw [norm_mul, Real.norm_eq_abs (b _)]
    exact mul_le_mul_of_nonneg_left (hB _ (reflectUnit_mem _)) (norm_nonneg _)

private theorem reflected_locallyIntegrable {b : ℝ → ℝ} (hb : Measurable b)
    {B : ℝ} (hB : ∀ x ∈ I, |b x| ≤ B) :
    LocallyIntegrable (b ∘ reflectUnit) volume := by
  rw [locallyIntegrable_iff]
  intro k hk
  letI : IsFiniteMeasure (volume.restrict k) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  refine (integrable_const B).mono' (hb.comp continuous_reflectUnit.measurable).aestronglyMeasurable ?_
  exact ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hB _ (reflectUnit_mem u)

private theorem reflectedSmooth_eq_convolution (δ : ℝ) (b : ℝ → ℝ) :
    reflectedSmooth δ b =
      roughMollifier δ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (b ∘ reflectUnit) := by
  funext x
  rw [convolution_mul]
  rfl

theorem reflectedSmooth_contDiff {δ : ℝ} (hδ : 0 < δ)
    {b : ℝ → ℝ} (hb : Measurable b) {B : ℝ} (hB : ∀ x ∈ I, |b x| ≤ B)
    {n : ℕ∞} : ContDiff ℝ n (reflectedSmooth δ b) := by
  rw [reflectedSmooth_eq_convolution]
  exact (roughMollifier_compact hδ).contDiff_convolution_left _
    roughMollifier_smooth (reflected_locallyIntegrable hb hB)

theorem reflectedSmooth_measurable_partner {δ : ℝ} {b : ℝ × ℝ → ℝ}
    (hb : Measurable b) (x : ℝ) :
    Measurable (fun u => reflectedSmooth δ (fun y => b (y,u)) x) := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      roughMollifier δ p.2 * b (reflectUnit (x-p.2),p.1)) :=
    ((roughMollifier_smooth (δ := δ) (n := 0)).continuous.measurable.comp measurable_snd).mul
      (hb.comp ((continuous_reflectUnit.measurable.comp
        (measurable_const.sub measurable_snd)).prodMk measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Averaging preserves a pointwise inequality wherever the bump is supported. -/
theorem reflectedSmooth_mono {δ x : ℝ} (hδ : 0 < δ)
    {b c : ℝ → ℝ} (hb : Measurable b) (hc : Measurable c) {B C : ℝ}
    (hB : ∀ y ∈ I, |b y| ≤ B) (hC : ∀ y ∈ I, |c y| ≤ C)
    (hle : ∀ z, |z| < δ → b (reflectUnit (x-z)) ≤ c (reflectUnit (x-z))) :
    reflectedSmooth δ b x ≤ reflectedSmooth δ c x := by
  refine integral_mono (reflectedSmooth_integrable hδ hb hB x)
    (reflectedSmooth_integrable hδ hc hC x) (fun z => ?_)
  by_cases hz : |z| < δ
  · exact mul_le_mul_of_nonneg_left (hle z hz) (roughMollifier_nonneg hδ z)
  · rw [roughMollifier_zero hδ (le_of_not_gt hz), zero_mul, zero_mul]

@[simp] theorem reflectedSmooth_const {δ : ℝ} (hδ : 0 < δ) (C x : ℝ) :
    reflectedSmooth δ (fun _ => C) x = C := by
  rw [reflectedSmooth, integral_mul_const, roughMollifier_integral hδ, one_mul]

theorem reflectedSmooth_mul {δ : ℝ} (c x : ℝ) (b : ℝ → ℝ) :
    reflectedSmooth δ (fun y => c * b y) x = c * reflectedSmooth δ b x := by
  simp_rw [reflectedSmooth, mul_left_comm _ c, integral_const_mul]

/-- The averaging preserves domination by the multiplier when the forcing
is bounded and its support lies in rows where the multiplier is positive. -/
theorem reflectedSmooth_forcing_domination {δ M C c : ℝ} (hδ : 0 < δ)
    {β g : ℝ → ℝ} (hβ : Measurable β) (hg : Measurable g)
    (hM : ∀ y ∈ I, β y ∈ Icc 0 M) (hC : ∀ y ∈ I, g y ∈ Icc 0 C)
    (hC₀ : 0 ≤ C) (hc : 0 < c) (hfloor : ∀ y ∈ I, 0 < g y → c ≤ β y)
    (x : ℝ) : reflectedSmooth δ g x ∈ Icc 0 ((C/c) * reflectedSmooth δ β x) := by
  have hb (y) (hy : y ∈ I) : |β y| ≤ M := by
    rw [abs_of_nonneg (hM y hy).1]
    exact (hM y hy).2
  have hg' (y) (hy : y ∈ I) : |g y| ≤ C := by
    rw [abs_of_nonneg (hC y hy).1]
    exact (hC y hy).2
  constructor
  · simpa only [reflectedSmooth_const hδ] using
      (reflectedSmooth_mono hδ (b := fun _ => 0) (c := g) measurable_const hg
        (B := 0) (fun _ _ => abs_zero.le) hg'
        (fun z _ => (hC _ (reflectUnit_mem (x-z))).1))
  · rw [← reflectedSmooth_mul]
    refine reflectedSmooth_mono hδ hg (measurable_const.mul hβ) hg' (C := (C/c)*M)
      (fun y hy => ?_) (fun z _ => ?_)
    · rw [abs_mul, abs_of_nonneg (div_nonneg hC₀ hc.le)]
      exact mul_le_mul_of_nonneg_left (hb y hy) (div_nonneg hC₀ hc.le)
    · have hy := reflectUnit_mem (x-z)
      by_cases hpos : 0 < g (reflectUnit (x-z))
      · calc
          _ ≤ C := (hC _ hy).2
          _ = (C/c)*c := (div_mul_cancel₀ C hc.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hfloor _ hy hpos) (div_nonneg hC₀ hc.le)
      · exact (le_of_not_gt hpos).trans (mul_nonneg (div_nonneg hC₀ hc.le) (hM _ hy).1)

private theorem roughMollifier_deriv (δ x : ℝ) :
    deriv (roughMollifier δ) x = deriv (unitBump.normed volume) (x/δ) / δ^2 := by
  have hb : Differentiable ℝ (unitBump.normed volume) :=
    (unitBump.contDiff_normed (n := 1)).differentiable (by norm_num)
  have hd := (hb (x/δ)).hasDerivAt.comp x ((hasDerivAt_id x).div_const δ)
  have hd' := hd.div_const δ
  simpa only [roughMollifier, Function.comp_apply, id_eq, one_div, mul_div_assoc,
    div_eq_mul_inv, pow_two, mul_inv_rev, mul_assoc, one_mul] using hd'.deriv

/-- The derivative scale of the smooth coefficients costs only one inverse
radius. The constant is the L¹ norm of the derivative of the fixed bump. -/
theorem reflectedSmooth_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {b : ℝ → ℝ}, Measurable b →
      ∀ {B : ℝ}, (∀ y ∈ I, |b y| ≤ B) → ∀ x,
        |deriv (reflectedSmooth δ b) x| ≤ C * B / δ := by
  let C := ∫ z, |deriv (unitBump.normed volume) z|
  refine ⟨C, integral_nonneg (fun _ => abs_nonneg _), ?_⟩
  intro δ hδ b hb B hB x
  have hder : Continuous (deriv (roughMollifier δ)) :=
    (roughMollifier_smooth (δ := δ) (n := 1)).continuous_deriv le_rfl
  have hi : Integrable (deriv (roughMollifier δ)) volume :=
    hder.integrable_of_hasCompactSupport (roughMollifier_compact hδ).deriv
  have hD := (roughMollifier_compact hδ).hasDerivAt_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) roughMollifier_smooth (reflected_locallyIntegrable hb hB) x
  have heq : deriv (reflectedSmooth δ b) x =
      ∫ z, deriv (roughMollifier δ) z * b (reflectUnit (x-z)) := by
    rw [reflectedSmooth_eq_convolution, hD.deriv, convolution_mul]
    rfl
  rw [heq]
  have hbound : |∫ z, deriv (roughMollifier δ) z * b (reflectUnit (x-z))| ≤
      ∫ z, |deriv (roughMollifier δ) z| * B := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi.abs.mul_const B) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _ (reflectUnit_mem _)) (abs_nonneg _)
  refine hbound.trans_eq ?_
  simp_rw [roughMollifier_deriv, abs_div, abs_of_pos (pow_pos hδ 2)]
  rw [integral_mul_const, integral_div, Measure.integral_comp_div (fun z => |deriv (unitBump.normed volume) z|),
    abs_of_pos hδ, smul_eq_mul]
  change δ * C / δ^2 * B = _
  field_simp [hδ.ne']
  ring

/-- Taking the first-coordinate derivative leaves the partner measurable. -/
theorem reflectedSmooth_deriv_measurable_partner {δ : ℝ} (hδ : 0 < δ)
    {b : ℝ × ℝ → ℝ} (hb : Measurable b) {B : ℝ}
    (hB : ∀ y ∈ I, ∀ v, |b (y,v)| ≤ B) (x : ℝ) :
    Measurable (fun u => deriv (reflectedSmooth δ (fun y => b (y,u))) x) := by
  have heq (v : ℝ) : deriv (reflectedSmooth δ (fun y => b (y,v))) x =
      ∫ z, deriv (roughMollifier δ) z * b (reflectUnit (x-z),v) := by
    have hm : Measurable (fun y : ℝ => b (y,v)) := hb.comp (measurable_id.prodMk measurable_const)
    have hD := (roughMollifier_compact hδ).hasDerivAt_convolution_left
      (ContinuousLinearMap.mul ℝ ℝ) roughMollifier_smooth
      (reflected_locallyIntegrable hm (fun y hy => hB y hy v)) x
    rw [reflectedSmooth_eq_convolution, hD.deriv, convolution_mul]
    rfl
  simp_rw [heq]
  have hder : Continuous (deriv (roughMollifier δ)) :=
    (roughMollifier_smooth (δ := δ) (n := 1)).continuous_deriv le_rfl
  have hm : Measurable (fun p : ℝ × ℝ =>
      deriv (roughMollifier δ) p.2 * b (reflectUnit (x-p.2),p.1)) :=
    (hder.measurable.comp measurable_snd).mul
      (hb.comp ((continuous_reflectUnit.measurable.comp
        (measurable_const.sub measurable_snd)).prodMk measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

#print axioms reflectUnit_displacement
#print axioms roughMollifier_integral
#print axioms reflectedSmooth_contDiff
#print axioms reflectedSmooth_measurable_partner
#print axioms reflectedSmooth_mono
#print axioms reflectedSmooth_forcing_domination
#print axioms reflectedSmooth_deriv_bound
#print axioms reflectedSmooth_deriv_measurable_partner

end GW.LEANFULLC
