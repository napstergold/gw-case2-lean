import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The Jacobian and normalization of the singular stripe density. -/

open MeasureTheory Set

namespace GW.LEANCEX

/-- The proposed stripe first marginal before division by its total mass. -/
noncomputable def stripeWeight (ζ : ℝ → ℝ) (t : ℝ) : ℝ :=
  |t - 1 / 2| ^ (-(9 / 10) : ℝ) * ζ t

private theorem stripeWeight_measurable {ζ : ℝ → ℝ} (hζ : Measurable ζ) :
    Measurable (stripeWeight ζ) := by
  have habs : Continuous (fun t : ℝ => |t - 1 / 2|) :=
    (continuous_id.sub continuous_const).abs
  have hp := ((Real.continuous_rpow_const (q := (9 / 10 : ℝ)) (by norm_num)).comp
    habs).measurable.inv
  unfold stripeWeight
  simp_rw [Real.rpow_neg (abs_nonneg _) (9 / 10 : ℝ)]
  exact hp.mul hζ

/-- The two translated half-interval power integrals dominate the cutoff weight. -/
theorem stripeWeight_integrable {ζ : ℝ → ℝ}
    (hζ : Measurable ζ) (hζ₀ : ∀ t, 0 ≤ ζ t) (hζ₁ : ∀ t, ζ t ≤ 1)
    (hsupp : ∀ t ∉ Icc (3 / 8 : ℝ) (5 / 8), ζ t = 0) :
    Integrable (stripeWeight ζ) := by
  let g : ℝ → ℝ := (Ioc (0 : ℝ) (1 / 8)).indicator (fun x => x ^ (-(9 / 10) : ℝ))
  have hg : Integrable g := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    exact (intervalIntegral.intervalIntegrable_rpow'
      (a := (0 : ℝ)) (b := (1 / 8 : ℝ)) (by norm_num : -1 < -(9 / 10 : ℝ))).1
  have hg₀ (x : ℝ) : 0 ≤ g x :=
    indicator_nonneg (fun x hx => Real.rpow_nonneg hx.1.le _) _
  apply ((hg.comp_sub_right (1 / 2)).add (hg.comp_sub_left (1 / 2))).mono'
    (stripeWeight_measurable hζ).aestronglyMeasurable
  filter_upwards with t
  have hpow := Real.rpow_nonneg (abs_nonneg (t - 1 / 2)) (-(9 / 10) : ℝ)
  change ‖stripeWeight ζ t‖ ≤ g (t - 1 / 2) + g (1 / 2 - t)
  have hw₀ : 0 ≤ stripeWeight ζ t := mul_nonneg hpow (hζ₀ t)
  rw [Real.norm_of_nonneg hw₀]
  by_cases ht : t ∈ Icc (3 / 8 : ℝ) (5 / 8)
  · rcases lt_trichotomy t (1 / 2) with h | h | h
    · have hm : 1 / 2 - t ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by linarith, by linarith [ht.1]⟩
      calc
        stripeWeight ζ t ≤ |t - 1 / 2| ^ (-(9 / 10) : ℝ) :=
          mul_le_of_le_one_right hpow (hζ₁ t)
        _ = g (1 / 2 - t) := by
          dsimp only [g]
          rw [indicator_of_mem hm, abs_of_neg (sub_neg.mpr h), neg_sub]
        _ ≤ _ := le_add_of_nonneg_left (hg₀ _)
    · subst t
      simp [stripeWeight, g]
    · have hm : t - 1 / 2 ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by linarith, by linarith [ht.2]⟩
      calc
        stripeWeight ζ t ≤ |t - 1 / 2| ^ (-(9 / 10) : ℝ) :=
          mul_le_of_le_one_right hpow (hζ₁ t)
        _ = g (t - 1 / 2) := by
          dsimp only [g]
          rw [indicator_of_mem hm, abs_of_pos (sub_pos.mpr h)]
        _ ≤ _ := le_add_of_nonneg_right (hg₀ _)
  · simpa only [stripeWeight, hsupp t ht, mul_zero] using add_nonneg (hg₀ (t - 1 / 2)) (hg₀ (1 / 2 - t))

/-- A cutoff that equals one on a right neighborhood of the center has positive mass. -/
theorem stripeWeight_integral_pos {ζ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hζ₀ : ∀ t, 0 ≤ ζ t) (hζnear : ∀ t ∈ Ioo (1 / 2) (1 / 2 + r), ζ t = 1)
    (hi : Integrable (stripeWeight ζ)) : 0 < ∫ t, stripeWeight ζ t := by
  have hw₀ : ∀ t, 0 ≤ stripeWeight ζ t :=
    fun t => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hζ₀ t)
  apply (integral_pos_iff_support_of_nonneg hw₀ hi).2
  have hsub : Ioo (1 / 2 : ℝ) (1 / 2 + r) ⊆ Function.support (stripeWeight ζ) := by
    intro t ht
    rw [Function.mem_support, stripeWeight, hζnear t ht, mul_one]
    exact (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr ht.1.ne')) _).ne'
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; simpa using hr) (measure_mono hsub)

/-- Apply the inverse affine map on each fiber, with its scalar Jacobian. -/
noncomputable def affineFiberDensity (w a ψ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  w p.1 * (ψ ((1 - p.2) / a p.1) / a p.1)

/-- Integrating a rescaled fiber recovers its mass. At zero scale the weight
must vanish so the zero-density convention preserves the marginal. -/
theorem affineFiber_first_marginal {w a ψ : ℝ → ℝ} (hψ : (∫ v, ψ v) = 1)
    (ha : ∀ t, 0 ≤ a t) (hzero : ∀ t, a t = 0 → w t = 0) (t : ℝ) :
    (∫ u, affineFiberDensity w a ψ (t, u)) = w t := by
  by_cases ht : a t = 0
  · simp [affineFiberDensity, ht, hzero t ht]
  have hat := lt_of_le_of_ne (ha t) (Ne.symm ht)
  change (∫ u, w t * (ψ ((1 - u) / a t) / a t)) = w t
  rw [integral_const_mul]
  calc
    w t * (∫ u, ψ ((1 - u) / a t) / a t)
        = w t * ((∫ u, ψ ((1 - u) / a t)) * (a t)⁻¹) := by
          simp only [div_eq_mul_inv (ψ _) (a t), integral_mul_const]
    _ = w t := by
      rw [integral_sub_left_eq_self (fun s : ℝ => ψ (s / a t)) volume 1,
        Measure.integral_comp_div, abs_of_pos hat, smul_eq_mul, hψ, mul_one,
        mul_inv_cancel₀ ht, mul_one]

private theorem affineFiber_integrable {w a ψ : ℝ → ℝ}
    (hw : Measurable w) (hw₀ : ∀ t, 0 ≤ w t) (hwi : Integrable w)
    (ha : Measurable a) (ha₀ : ∀ t, 0 ≤ a t) (hzero : ∀ t, a t = 0 → w t = 0)
    (hψ : Measurable ψ) (hψ₀ : ∀ v, 0 ≤ ψ v)
    (hψi : Integrable ψ) (hψ₁ : (∫ v, ψ v) = 1) :
    Integrable (affineFiberDensity w a ψ) (volume.prod volume) := by
  have hm : Measurable (affineFiberDensity w a ψ) := by
    unfold affineFiberDensity
    fun_prop
  have hn (t u : ℝ) : ‖affineFiberDensity w a ψ (t, u)‖ = affineFiberDensity w a ψ (t, u) :=
    Real.norm_of_nonneg (mul_nonneg (hw₀ t) (div_nonneg (hψ₀ _) (ha₀ t)))
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  constructor
  · apply Filter.Eventually.of_forall
    intro t
    by_cases ht : a t = 0
    · simp [affineFiberDensity, ht]
    have hdiv := (integrable_comp_div_iff ψ ht).2 hψi
    have hsub := (integrable_comp_sub_left (fun s : ℝ => ψ (s / a t)) (1 : ℝ)).2 hdiv
    exact (hsub.div_const (a t)).const_mul (w t)
  · simp_rw [hn, affineFiber_first_marginal hψ₁ ha₀ hzero]
    exact hwi

/-- The equality of fiber integrals yields equality of first marginal measures. -/
theorem affineFiber_fst_map {w a ψ : ℝ → ℝ}
    (hi : Integrable (affineFiberDensity w a ψ) (volume.prod volume))
    (hw₀ : ∀ t, 0 ≤ w t) (ha₀ : ∀ t, 0 ≤ a t) (hzero : ∀ t, a t = 0 → w t = 0)
    (hψ₀ : ∀ v, 0 ≤ ψ v) (hψ₁ : (∫ v, ψ v) = 1) :
    Measure.map Prod.fst ((volume.prod volume).withDensity
      (fun p => ENNReal.ofReal (affineFiberDensity w a ψ p))) =
      volume.withDensity (fun t => ENNReal.ofReal (w t)) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) := by
    ext p
    simp
  rw [hpre, setLIntegral_prod _ hi.aemeasurable.ennreal_ofReal.restrict]
  simp only [Measure.restrict_univ]
  apply lintegral_congr_ae
  have hfibers := ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).1
  filter_upwards [ae_restrict_of_ae hfibers (s := s)] with t ht
  have hnonneg : ∀ u, 0 ≤ affineFiberDensity w a ψ (t, u) :=
    fun u => mul_nonneg (hw₀ t) (div_nonneg (hψ₀ _) (ha₀ t))
  rw [← ofReal_integral_eq_lintegral_ofReal ht (Filter.Eventually.of_forall hnonneg),
    affineFiber_first_marginal hψ₁ ha₀ hzero]

/-- The stripe's joint density integrates to the mass of its first marginal. -/
theorem stripeJoint_mass {ζ ψ : ℝ → ℝ}
    (hζ : Measurable ζ) (hζ₀ : ∀ t, 0 ≤ ζ t) (hweight : Integrable (stripeWeight ζ))
    (hψ : Measurable ψ) (hψ₀ : ∀ v, 0 ≤ ψ v)
    (hψi : Integrable ψ) (hψ₁ : (∫ v, ψ v) = 1) :
    let f := affineFiberDensity (stripeWeight ζ) (fun t => |t - 1 / 2| ^ 3) ψ
    Integrable f (volume.prod volume) ∧ (∫ p, f p ∂(volume.prod volume)) = ∫ t, stripeWeight ζ t := by
  dsimp only
  have hw := stripeWeight_measurable hζ
  have ha : Measurable (fun t : ℝ => |t - 1 / 2| ^ 3) := by fun_prop
  have ha₀ (t : ℝ) : 0 ≤ |t - 1 / 2| ^ 3 := pow_nonneg (abs_nonneg _) _
  have hz (t : ℝ) (ht : |t - 1 / 2| ^ 3 = 0) : stripeWeight ζ t = 0 := by
    unfold stripeWeight
    rw [(pow_eq_zero ht : |t - 1 / 2| = 0),
      Real.zero_rpow (by norm_num : -(9 / 10 : ℝ) ≠ 0), zero_mul]
  have hi := affineFiber_integrable hw
    (fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hζ₀ _))
    hweight ha ha₀ hz hψ hψ₀ hψi hψ₁
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp_rw [affineFiber_first_marginal hψ₁ ha₀ hz]

/-- Dividing by the positive first-coordinate mass gives a probability measure. -/
theorem stripeJoint_probability {ζ ψ : ℝ → ℝ}
    (hζ : Measurable ζ) (hζ₀ : ∀ t, 0 ≤ ζ t) (hweight : Integrable (stripeWeight ζ))
    (hψ : Measurable ψ) (hψ₀ : ∀ v, 0 ≤ ψ v)
    (hψi : Integrable ψ) (hψ₁ : (∫ v, ψ v) = 1)
    (hpos : 0 < ∫ t, stripeWeight ζ t) :
    IsProbabilityMeasure ((volume.prod volume).withDensity
      (fun p => ENNReal.ofReal
        (affineFiberDensity (stripeWeight ζ) (fun t => |t - 1 / 2| ^ 3) ψ p /
          (∫ t, stripeWeight ζ t)))) := by
  obtain ⟨hi, hmass⟩ := stripeJoint_mass hζ hζ₀ hweight hψ hψ₀ hψi hψ₁
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)]
  · simp_rw [div_eq_mul_inv _ (∫ t, stripeWeight ζ t), integral_mul_const]
    rw [hmass, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]
  · apply Filter.Eventually.of_forall
    intro p
    exact div_nonneg
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hζ₀ _))
        (div_nonneg (hψ₀ _) (pow_nonneg (abs_nonneg _) _))) hpos.le

/-- Local and remote cutoffs used for an explicit instance of the stripe. -/
noncomputable def localBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

noncomputable def remoteBump : ContDiffBump (7 / 8 : ℝ) :=
  ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩

/-- The normalized singular stripe law with concrete smooth cutoffs. -/
noncomputable def explicitStripe : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (fun p => ENNReal.ofReal
    (affineFiberDensity (stripeWeight localBump) (fun t => |t - 1 / 2| ^ 3)
      (remoteBump.normed volume) p / (∫ t, stripeWeight localBump t)))

private theorem localBump_weight_integrable : Integrable (stripeWeight localBump) := by
  apply stripeWeight_integrable localBump.continuous.measurable localBump.nonneg'
    (fun _ => localBump.le_one)
  intro t ht
  by_contra hne
  have hb : t ∈ Function.support (⇑localBump) := hne
  rw [localBump.support_eq, Metric.mem_ball, Real.dist_eq] at hb
  change |t - 1 / 2| < (1 / 8 : ℝ) at hb
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hb
  exact ht ⟨by linarith, by linarith⟩

private theorem localBump_eq_one {t : ℝ} (ht : |t - 1 / 2| ≤ 1 / 16) :
    localBump t = 1 := by
  apply localBump.one_of_mem_closedBall
  rwa [Metric.mem_closedBall, Real.dist_eq]

private theorem localBump_weight_integral_pos : 0 < ∫ t, stripeWeight localBump t := by
  apply stripeWeight_integral_pos (by norm_num : 0 < (1 / 16 : ℝ)) localBump.nonneg' _
    localBump_weight_integrable
  intro t ht
  exact localBump_eq_one (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)

theorem explicitStripe_probability : IsProbabilityMeasure explicitStripe :=
  stripeJoint_probability localBump.continuous.measurable localBump.nonneg'
    localBump_weight_integrable remoteBump.continuous_normed.measurable remoteBump.nonneg_normed
    remoteBump.integrable_normed remoteBump.integral_normed localBump_weight_integral_pos

/-- The first coordinate of the normalized law has the normalized power density. -/
theorem explicitStripe_fst_map :
    Measure.map Prod.fst explicitStripe =
      volume.withDensity (fun t => ENNReal.ofReal
        (stripeWeight localBump t / (∫ x, stripeWeight localBump x))) := by
  let m := ∫ x, stripeWeight localBump x
  let w := fun t => stripeWeight localBump t / m
  let a := fun t : ℝ => |t - 1 / 2| ^ 3
  let ψ := remoteBump.normed volume
  have hform (p : ℝ × ℝ) :
      affineFiberDensity w a ψ p = affineFiberDensity (stripeWeight localBump) a ψ p / m := by
    dsimp only [affineFiberDensity, w]
    ring
  have hi := (stripeJoint_mass localBump.continuous.measurable localBump.nonneg'
    localBump_weight_integrable remoteBump.continuous_normed.measurable remoteBump.nonneg_normed
    remoteBump.integrable_normed remoteBump.integral_normed).1
  change Integrable (affineFiberDensity (stripeWeight localBump) a ψ) (volume.prod volume) at hi
  have hscaled : Integrable (affineFiberDensity w a ψ) (volume.prod volume) := by
    rw [funext hform]
    exact hi.div_const m
  have hw₀ (t : ℝ) : 0 ≤ w t := div_nonneg
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) localBump.nonneg)
    localBump_weight_integral_pos.le
  have ha₀ (t : ℝ) : 0 ≤ a t := pow_nonneg (abs_nonneg _) _
  have hz (t : ℝ) (ht : a t = 0) : w t = 0 := by
    change |t - 1 / 2| ^ 3 = 0 at ht
    dsimp only [w, stripeWeight]
    rw [(pow_eq_zero ht : |t - 1 / 2| = 0),
      Real.zero_rpow (by norm_num : -(9 / 10 : ℝ) ≠ 0), zero_mul, zero_div]
  have hmap := affineFiber_fst_map hscaled hw₀ ha₀ hz
    (remoteBump.nonneg_normed (μ := volume)) remoteBump.integral_normed
  simp_rw [hform] at hmap
  exact hmap

/-- Drift supplied by the local marginal under the manuscript's midpoint tilt.
The positive information multiplier in the oracle score can only increase this
bound when it is at least one. The density is used before normalization. -/
theorem explicitStripe_prefix_drift {a l : ℝ}
    (ha : 0 < a) (hal : a ≤ l) (ha₀ : a ≤ 1 / 16) (hl₀ : l - a ≤ 1 / 16) :
    (l * l ^ (1 / 10 : ℝ)) / 8 ≤
      ∫ t in ((1 / 2 : ℝ) - a)..(1 / 2 - a + l),
        ((t - (1 / 2 - 2 * a)) / 2) * stripeWeight localBump t := by
  let b : ℝ := 1 / 2 - a
  let g := fun t : ℝ => ((t - (1 / 2 - 2 * a)) / 2) * stripeWeight localBump t
  change _ ≤ ∫ t in b..(b + l), g t
  have hl := ha.trans_le hal
  have hmid : b + l / 2 ≤ b + l := by linarith
  have hg : IntervalIntegrable g volume b (b + l) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : b ≤ b + l)]
    apply IntegrableOn.continuousOn_mul _ localBump_weight_integrable.integrableOn isCompact_Icc
    exact ((continuous_id.sub continuous_const).div_const _).continuousOn
  have hg' : IntervalIntegrable g volume (b + l / 2) (b + l) :=
    hg.mono_set (by rw [uIcc_of_le hmid, uIcc_of_le (by linarith : b ≤ b + l)]
                    exact Icc_subset_Icc (by linarith) le_rfl)
  have hs : ∀ᵐ t ∂volume.restrict (Icc (b + l / 2) (b + l)),
      (l / 4) * l ^ (-(9 / 10) : ℝ) ≤ g t := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 / 2 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with t ht hty
    have hhalf : b ≤ b + l / 2 := le_add_of_nonneg_right (div_nonneg hl.le (by norm_num))
    have hlo : b ≤ t := hhalf.trans ht.1
    have habs : |t - 1 / 2| ≤ (1 / 16 : ℝ) :=
      abs_le.mpr ⟨by dsimp [b] at hlo; linarith, by dsimp [b] at ht; linarith [ht.2]⟩
    have hdist : |t - 1 / 2| ≤ l :=
      abs_le.mpr ⟨by dsimp [b] at hlo; linarith, by dsimp [b] at ht; linarith [ht.2]⟩
    have hpow := Real.rpow_le_rpow_of_nonpos
      (abs_pos.mpr (sub_ne_zero.mpr hty)) hdist (by norm_num : -(9 / 10 : ℝ) ≤ 0)
    have htilt : l / 4 ≤ (t - (1 / 2 - 2 * a)) / 2 := by dsimp [b] at ht; linarith [ht.1]
    unfold g stripeWeight
    rw [localBump_eq_one habs, mul_one]
    exact mul_le_mul htilt hpow (Real.rpow_nonneg hl.le _) (by linarith)
  have hbnd := intervalIntegral.integral_mono_ae_restrict hmid intervalIntegrable_const hg' hs
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbnd
  calc
    (l * l ^ (1 / 10 : ℝ)) / 8 = (b + l - (b + l / 2)) * ((l / 4) * l ^ (-(9 / 10) : ℝ)) := by
      have he : (1 / 10 : ℝ) = 1 + -(9 / 10 : ℝ) := by norm_num
      rw [he, Real.rpow_add hl, Real.rpow_one]
      ring
    _ ≤ ∫ t in (b + l / 2)..(b + l), g t := hbnd
    _ ≤ ∫ t in b..(b + l), g t :=
      intervalIntegral.integral_mono_interval (by linarith) hmid le_rfl
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => mul_nonneg
          (by dsimp [b] at ht; linarith [ht.1])
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) localBump.nonneg))) hg

/-- Prefix drift under the normalized first marginal density from
`explicitStripe_fst_map`. -/
theorem normalizedStripe_prefix_drift {a l : ℝ}
    (ha : 0 < a) (hal : a ≤ l) (ha₀ : a ≤ 1 / 16) (hl₀ : l - a ≤ 1 / 16) :
    ((l * l ^ (1 / 10 : ℝ)) / 8) / (∫ x, stripeWeight localBump x) ≤
      ∫ t in ((1 / 2 : ℝ) - a)..(1 / 2 - a + l),
        ((t - (1 / 2 - 2 * a)) / 2) * (stripeWeight localBump t / (∫ x, stripeWeight localBump x)) := by
  let m := ∫ x, stripeWeight localBump x
  change _ ≤ ∫ t in ((1 / 2 : ℝ) - a)..(1 / 2 - a + l),
    ((t - (1 / 2 - 2 * a)) / 2) * (stripeWeight localBump t / m)
  simp_rw [← mul_div_assoc, intervalIntegral.integral_div]
  exact div_le_div_of_nonneg_right (explicitStripe_prefix_drift ha hal ha₀ hl₀)
    localBump_weight_integral_pos.le

#print axioms stripeWeight_integrable
#print axioms stripeWeight_integral_pos
#print axioms affineFiber_first_marginal
#print axioms affineFiber_fst_map
#print axioms stripeJoint_mass
#print axioms stripeJoint_probability
#print axioms explicitStripe_probability
#print axioms explicitStripe_fst_map
#print axioms explicitStripe_prefix_drift
#print axioms normalizedStripe_prefix_drift

end GW.LEANCEX
