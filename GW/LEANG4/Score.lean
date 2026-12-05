import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals

open Filter Set MeasureTheory
open scoped Topology Interval

namespace GW.LEANG4

/-- The true design-weighted mass of a mark is c * |t - v|, with v = 0
or v = 1 for the tails. Its signed score at the test level w is 1 / (w - v).
When t and w lie on the same side of v, the drift is an exact difference
of reciprocals. The second moment uses the same denominator as the negative
level derivative of the mean score. -/
theorem signed_score_moments {c t w v : ℝ} (h : 0 < (t - v) * (w - v)) :
    c * |t - v| / (w - v) - c * |t - v| / (t - v) =
      (t - w) * (c / |w - v|) ∧
    c * |t - v| / (w - v) ^ 2 - c / |w - v| =
      c * (|t - v| - |w - v|) / (w - v) ^ 2 := by
  rcases (mul_pos_iff.mp h) with ⟨ht, hw⟩ | ⟨ht, hw⟩
  · simp only [abs_of_pos ht, abs_of_pos hw]
    constructor <;> (field_simp [ne_of_gt ht, ne_of_gt hw]; ring)
  · simp only [abs_of_neg ht, abs_of_neg hw]
    have hvw : v - w ≠ 0 := by linarith
    constructor <;> (field_simp [ne_of_lt ht, ne_of_lt hw, hvw,
      neg_ne_zero.mpr (ne_of_lt hw)]; ring)

/-- The reciprocal score is uniformly bounded when its partner is outside
the cutoff and the test level is within half the cutoff of the center. -/
theorem scaled_score_le {r b y w v : ℝ}
    (hr : 0 ≤ r) (hb : 0 < b) (hfar : b ≤ |v - y|) (hwin : |w - y| ≤ b / 2) :
    |r / (w - v)| ≤ 2 * r / b := by
  have htriangle : |v - y| ≤ |w - v| + |w - y| := by
    rw [abs_sub_comm w v]
    exact abs_sub_le v w y
  have hgap : b / 2 ≤ |w - v| := by linarith
  rw [abs_div, abs_of_nonneg hr]
  calc
    r / |w - v| ≤ r / (b / 2) :=
      div_le_div_of_nonneg_left hr (half_pos hb) hgap
    _ = 2 * r / b := by ring

/-- With true and test coordinates in the inner half-window, the ratio of
true gap to test gap stays bounded. This controls the absolute first-moment
density after multiplying the reciprocal score by the true mark mass. -/
theorem absolute_score_density_le {c b y t w v : ℝ}
    (hc : 0 ≤ c) (hb : 0 < b) (hfar : b ≤ |v - y|)
    (ht : |t - y| ≤ b / 2) (hw : |w - y| ≤ b / 2) :
    c * |t - v| / |w - v| ≤ 3 * c := by
  have hgap : (0 : ℝ) < |w - v| := by
    have hh := abs_sub_le v w y
    rw [abs_sub_comm v w] at hh
    linarith
  have ht' := abs_sub_le t y v
  have hv' := abs_sub_le v w y
  rw [abs_sub_comm y v] at ht'
  rw [abs_sub_comm v w] at hv'
  have hratio : |t - v| ≤ 3 * |w - v| := by linarith
  apply (div_le_iff₀ hgap).mpr
  calc
    c * |t - v| ≤ c * (3 * |w - v|) := mul_le_mul_of_nonneg_left hratio hc
    _ = 3 * c * |w - v| := by ring

/-- The same pointwise cutoff converts second moments to fourth moments. -/
theorem fourth_le_cutoff_sq_mul_second {x ζ : ℝ} (h : |x| ≤ ζ) :
    x ^ 4 ≤ ζ ^ 2 * x ^ 2 := by
  have hsq := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs] at hsq
  nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg x)]

/-- Both reciprocal-score dominance and the truncated true-level bias
vanish at the logarithmic cutoff. -/
theorem cutoff_factors_vanish {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    Tendsto (fun L : ℝ ↦ L ^ (-α)) atTop (𝓝 0) ∧
    Tendsto (fun L : ℝ ↦ L ^ (α - 1)) atTop (𝓝 0) := by
  refine ⟨tendsto_rpow_neg_atTop hα, ?_⟩
  rw [show α - 1 = -(1 - α) by ring]
  exact tendsto_rpow_neg_atTop (sub_pos.mpr hα')

/-- A uniform density approximation gives a uniform approximation for all
prefix means. Apply to the normalized information-weighted local drift
plus the residual from truncating the score at the true level. -/
theorem prefix_drift_error {a b s e σ₂ z : ℝ} {g : ℝ → ℝ}
    (has : a ≤ s) (hsb : s ≤ b)
    (h : ∀ u ∈ Icc a b, |g u - σ₂ * (u - z)| ≤ e) :
    |∫ u in a..s, (g u - σ₂ * (u - z))| ≤ e * (b - a) := by
  have he : 0 ≤ e := (abs_nonneg _).trans (h a ⟨le_rfl, has.trans hsb⟩)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u ↦ g u - σ₂ * (u - z)) (a := a) (b := s) (C := e) (fun u hu ↦ by
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le has] at hu
      exact h u ⟨hu.1.le, hu.2.trans hsb⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr has)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hsb a) he)

/-- The near-partner contribution at the true test level has only a bounded
signed design density. If the full mean cancels, dropping that contribution
leaves a bias proportional to the cutoff width. -/
theorem truncation_bias_le {retained y b C : ℝ} {dropped : ℝ → ℝ}
    (hb : 0 ≤ b) (h : ∀ v ∈ Icc (y - b) (y + b), |dropped v| ≤ C)
    (hcancel : retained + (∫ v in (y - b)..(y + b), dropped v) = 0) :
    |retained| ≤ 2 * b * C := by
  have hends : y - b ≤ y + b := by linarith
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := dropped) (a := y - b) (b := y + b) (C := C) (fun v hv ↦ by
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le hends] at hv
      exact h v ⟨hv.1.le, hv.2⟩)
  have heq : retained = -(∫ v in (y - b)..(y + b), dropped v) := by linarith
  rw [heq, abs_neg, ← Real.norm_eq_abs]
  rw [abs_of_nonneg (sub_nonneg.mpr hends)] at hh
  convert hh using 1
  ring

/-- Uniform information and true-level bias estimates propagate to every
prefix of the quadratic drift. The information input here is the normalized
secant of the mean score, so the argument uses the exact score identity. -/
theorem normalized_prefix_drift {R s σ₂ z e β : ℝ}
    {info bias : ℝ → ℝ}
    (hs : s ∈ Icc (-R) R)
    (hi : ∀ u ∈ Icc (-R) R, |info u - σ₂| ≤ e)
    (hb : ∀ u ∈ Icc (-R) R, |bias u| ≤ β) :
    |∫ u in (-R)..s, ((u - z) * info u + bias u - σ₂ * (u - z))| ≤
      ((R + |z|) * e + β) * (2 * R) := by
  have h := prefix_drift_error (g := fun u ↦ (u - z) * info u + bias u)
    (σ₂ := σ₂) (z := z) hs.1 hs.2 (e := (R + |z|) * e + β) (fun u hu ↦ by
      have hu' : |u - z| ≤ R + |z| :=
        (abs_sub u z).trans (add_le_add_right (abs_le.mpr hu) _)
      rw [show (u - z) * info u + bias u - σ₂ * (u - z) =
          (u - z) * (info u - σ₂) + bias u by ring]
      calc
        _ ≤ |(u - z) * (info u - σ₂)| + |bias u| := abs_add_le _ _
        _ ≤ (R + |z|) * e + β := by
          rw [abs_mul]
          have hnonneg := (abs_nonneg _).trans hu'
          exact add_le_add (mul_le_mul hu' (hi u hu) (abs_nonneg _) hnonneg) (hb u hu))
  convert h using 1
  ring

/-- True-level cancellation holds conditionally on each ordered visit pair.
The three mark masses in quantile coordinates are l, u - l and 1 - u.
For each visit the adjacent two cells supply opposite score signs. -/
theorem two_visit_true_level_cancellation {l u : ℝ}
    (hl : 0 < l) (hlu : l < u) (hu : u < 1) :
    l / l + (u - l) / (l - u) = 0 ∧
      (u - l) / (u - l) + (1 - u) / (u - 1) = 0 := by
  have hl' : l ≠ 0 := ne_of_gt hl
  have hgap : u - l ≠ 0 := sub_ne_zero.mpr hlu.ne'
  have hgap' : l - u ≠ 0 := sub_ne_zero.mpr hlu.ne
  have hu' : u - 1 ≠ 0 := sub_ne_zero.mpr hu.ne
  constructor <;> field_simp

/-- The oracle second-moment kernel differs from 1/d by O(h/d²).
Here d is the distance from the partner to the center, and a and x are
its distances to the true local level and to the test level. -/
theorem inverse_gap_kernel_error {a x d h : ℝ} (hd : 0 < d) (hh : 2 * h ≤ d)
    (ha : |a - d| ≤ h) (hx : |x - d| ≤ h) :
    |a / x ^ 2 - d⁻¹| ≤ 14 * h / d ^ 2 := by
  have hh₀ := (abs_nonneg _).trans ha
  have hxl : d / 2 ≤ x := by linarith [(abs_le.mp hx).1]
  have hxu : x ≤ 3 * d / 2 := by linarith [(abs_le.mp hx).2]
  have hx₀ : 0 < x := (half_pos hd).trans_le hxl
  have hn : |a * d - x ^ 2| ≤ (7 / 2) * h * d := by
    rw [show a * d - x ^ 2 = (a - d) * d + (d - x) * (d + x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hd, abs_sub_comm d x,
      abs_of_nonneg (add_nonneg hd.le hx₀.le)]
    have h₁ := mul_le_mul_of_nonneg_right ha hd.le
    have h₂ := mul_le_mul hx (show d + x ≤ 5 * d / 2 by linarith)
      (add_nonneg hd.le hx₀.le) hh₀
    nlinarith
  have hsq : d ^ 2 ≤ 4 * x ^ 2 := by nlinarith [sq_nonneg (x - d / 2)]
  rw [show a / x ^ 2 - d⁻¹ = (a * d - x ^ 2) / (x ^ 2 * d) by
    field_simp, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hx₀) hd)]
  apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hx₀) hd) (sq_pos_of_pos hd)).mpr
  have h₁ := mul_le_mul_of_nonneg_right hn (sq_nonneg d)
  have h₂ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (7 / 2) * h * d by positivity)
  nlinarith

/-- Freezing the design at the diagonal adds only a bounded error to the
reciprocal-kernel remainder. The scale h/b is uniform in the retained side. -/
theorem weighted_information_error {K J M C a x d h b : ℝ}
    (hb : 0 < b) (hbd : b ≤ d) (hh : 2 * h ≤ b)
    (ha : |a - d| ≤ h) (hx : |x - d| ≤ h)
    (hK : |K| ≤ M) (hJ : |K - J| ≤ C * d) :
    |K * a / x ^ 2 - J / d| ≤ C + (14 * M * (h / b)) * d⁻¹ := by
  have hd := hb.trans_le hbd
  have hh₀ := (abs_nonneg _).trans ha
  have hM := (abs_nonneg _).trans hK
  have hrec := inverse_gap_kernel_error hd (hh.trans hbd) ha hx
  have hdiff : |(K - J) / d| ≤ C := by
    rw [abs_div, abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr hJ
  have hscale : h / d ≤ h / b := div_le_div_of_nonneg_left hh₀ hb hbd
  rw [show K * a / x ^ 2 - J / d =
        K * (a / x ^ 2 - d⁻¹) + (K - J) / d by ring]
  calc
    _ ≤ |K * (a / x ^ 2 - d⁻¹)| + |(K - J) / d| := abs_add_le _ _
    _ ≤ M * (14 * h / d ^ 2) + C := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul hK hrec (abs_nonneg _) hM) hdiff
    _ = C + (14 * M * (h / d)) * d⁻¹ := by ring
    _ ≤ _ := add_le_add_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by positivity))
        (inv_nonneg.mpr hd.le)) C

/-- In distance coordinates, a bounded error plus a small reciprocal error
gives the explicit logarithmic information remainder for a retained side. -/
theorem log_information_error {b B J C η : ℝ} {info : ℝ → ℝ}
    (hb : 0 < b) (hB : b ≤ B)
    (hi : IntervalIntegrable info volume b B)
    (h : ∀ d ∈ Icc b B, |info d - J * d⁻¹| ≤ C + η * d⁻¹) :
    |(∫ d in b..B, info d) - J * Real.log (B / b)| ≤
      C * (B - b) + η * Real.log (B / b) := by
  have hinv : IntervalIntegrable (fun d : ℝ ↦ d⁻¹) volume b B := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_inv₀.mono
    rw [uIcc_of_le hB]
    intro d hd
    exact ne_of_gt (hb.trans_le hd.1)
  have hJ := hinv.const_mul J
  have hdiff := hi.sub hJ
  have hbound := (intervalIntegrable_const (c := C)).add (hinv.const_mul η)
  have hmono := intervalIntegral.integral_mono_on hB hdiff.abs hbound h
  have hnorm := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := fun d ↦ info d - J * d⁻¹) hB
  have hh := hnorm.trans hmono
  rw [intervalIntegral.integral_sub hi hJ, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hb (hb.trans_le hB)] at hh
  rw [intervalIntegral.integral_add intervalIntegrable_const (hinv.const_mul η),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (B - b) C,
    intervalIntegral.integral_const_mul,
    integral_inv_of_pos hb (hb.trans_le hB)] at hh
  exact hh

/-- With L = log n, the cutoff is exp(-L/3) * L^(α-1/3).
Each partner side's logarithm contributes one third at scale L. -/
theorem normalized_cutoff_log (α : ℝ) :
    Tendsto (fun L : ℝ ↦
      Real.log ((Real.exp (-L / 3) * L ^ (α - 1 / 3 : ℝ))⁻¹) / L)
      atTop (𝓝 (1 / 3)) := by
  have hlog : Tendsto (fun L : ℝ ↦ Real.log L / L) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have ht : Tendsto (fun L : ℝ ↦
      1 / 3 - (α - 1 / 3) * (Real.log L / L)) atTop (𝓝 (1 / 3)) := by
    simpa using tendsto_const_nhds.sub (hlog.const_mul (α - 1 / 3))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [Real.log_inv, Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (Real.rpow_pos_of_pos hL _)),
    Real.log_exp, Real.log_rpow hL]
  field_simp
  ring

/-- The normalization used by the oracle variance and mean calculation. -/
theorem cube_root_normalization {n L : ℝ} (hn : 0 < n) (hL : 0 < L) :
    n * ((n * L) ^ (1 / 3 : ℝ))⁻¹ ^ 3 * L = 1 := by
  have hnl := mul_pos hn hL
  rw [inv_pow, ← Real.rpow_mul_natCast hnl.le,
    show (1 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  field_simp

/-- The row-size times the squared first-moment scale vanishes. -/
theorem centering_scale_vanish :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ))⁻¹) ^ 4)
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hn
  have hproduct := hn.atTop_mul_atTop₀ hL
  have hr := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hproduct).inv_tendsto_atTop
  have h := hr.mul hL.inv_tendsto_atTop
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hn.eventually_gt_atTop 1] with n hn'
  have hL' := Real.log_pos hn'
  have hnorm := cube_root_normalization (lt_trans zero_lt_one hn') hL'
  let r := (((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ))⁻¹
  change r * (Real.log n)⁻¹ = (n : ℝ) * r ^ 4
  change (n : ℝ) * r ^ 3 * Real.log n = 1 at hnorm
  have hs : (n : ℝ) * r ^ 3 = 1 / Real.log n :=
    (eq_div_iff hL'.ne').mpr hnorm
  rw [inv_eq_one_div, ← hs]
  ring

/-- The oracle limiting prefix drift is the quadratic potential anchored at
the left endpoint. -/
theorem oracle_quadratic_drift (R s z σ₂ : ℝ) :
    (∫ u in (-R)..s, σ₂ * (u - z)) = σ₂ / 2 * ((s - z) ^ 2 - (-R - z) ^ 2) := by
  have hId : IntervalIntegrable (fun u : ℝ ↦ u) volume (-R) s :=
    continuous_id.intervalIntegrable (-R) s
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hId intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Normalized contributions from the two partner integrals add to
2J/3. The bounded remainder includes the tail terms. -/
theorem two_sided_information_limit {L left right moment : ℕ → ℝ}
    {J : ℝ} {err : ℕ → ℝ}
    (hleft : Tendsto (fun n ↦ left n / L n) atTop (𝓝 (1 / 3)))
    (hright : Tendsto (fun n ↦ right n / L n) atTop (𝓝 (1 / 3)))
    (herr : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ n in atTop,
      |moment n / L n - J * (left n / L n + right n / L n)| ≤ err n) :
    Tendsto (fun n ↦ moment n / L n) atTop (𝓝 (2 * J / 3)) := by
  let principal n := J * (left n / L n + right n / L n)
  have hmain : Tendsto principal atTop (𝓝 (2 * J / 3)) := by
    convert (hleft.add hright).const_mul J using 2
    ring
  have herror : Tendsto (fun n ↦ moment n / L n - principal n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ herr
    simpa only [Real.norm_eq_abs, principal] using h
  convert herror.add hmain using 1
  · funext n
    simp only [Pi.add_apply, sub_add_cancel]
  · rw [zero_add]

#print axioms signed_score_moments
#print axioms scaled_score_le
#print axioms absolute_score_density_le
#print axioms fourth_le_cutoff_sq_mul_second
#print axioms cutoff_factors_vanish
#print axioms prefix_drift_error
#print axioms truncation_bias_le
#print axioms normalized_prefix_drift
#print axioms two_visit_true_level_cancellation
#print axioms inverse_gap_kernel_error
#print axioms weighted_information_error
#print axioms log_information_error
#print axioms normalized_cutoff_log
#print axioms cube_root_normalization
#print axioms centering_scale_vanish
#print axioms oracle_quadratic_drift
#print axioms two_sided_information_limit

end GW.LEANG4
