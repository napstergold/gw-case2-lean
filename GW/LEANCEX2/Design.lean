import GW.LEANCEX.StripeLaw
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-! The explicit stripe inspection density and the ordered-triangle baseline. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff
open GW.LEANCEX

namespace GW.LEANCEX2

noncomputable def stripeDensity (p : ℝ × ℝ) : ℝ :=
  affineFiberDensity (stripeWeight localBump) (fun t => |t - 1 / 2| ^ 3)
    (remoteBump.normed volume) p / (∫ t, stripeWeight localBump t)

def triangle : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}

noncomputable def mixtureDensity (p : ℝ × ℝ) : ℝ :=
  triangle.indicator (fun _ => (2 / 3 : ℝ)) p + (2 / 3) * stripeDensity p

private theorem local_support {t : ℝ} (h : localBump t ≠ 0) :
    |t - 1 / 2| < (1 / 8 : ℝ) := by
  change t ∈ Function.support (⇑localBump) at h
  rwa [localBump.support_eq, Metric.mem_ball, Real.dist_eq] at h

private theorem remote_support {v : ℝ} (h : remoteBump.normed volume v ≠ 0) :
    |v - 7 / 8| < (1 / 16 : ℝ) := by
  change v ∈ Function.support (remoteBump.normed volume) at h
  rwa [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq] at h

/-- A nonzero density value identifies an ordered pair with a uniformly positive gap. -/
theorem stripe_support {p : ℝ × ℝ} (h : stripeDensity p ≠ 0) :
    0 < p.1 ∧ 1 / 3 < p.2 - p.1 ∧ p.2 < 1 ∧ 3 / 4 < p.2 := by
  let d := |p.1 - 1 / 2|
  let v := (1 - p.2) / d ^ 3
  change (d ^ (-(9 / 10) : ℝ) * localBump p.1 *
    (remoteBump.normed volume v / d ^ 3)) / (∫ t, stripeWeight localBump t) ≠ 0 at h
  have hd : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm fun hz => h (by simp [hz]))
  have hlocal : localBump p.1 ≠ 0 := fun hz => h (by rw [hz, mul_zero, zero_mul, zero_div])
  have hremote : remoteBump.normed volume v ≠ 0 :=
    fun hz => h (by rw [hz, zero_div, mul_zero, zero_div])
  have ht := abs_lt.mp (local_support hlocal)
  have hv := abs_lt.mp (remote_support hremote)
  have hv₀ : 0 < v := by linarith [hv.1]
  have hv₁ : v ≤ 1 := by linarith [hv.2]
  have he : v * d ^ 3 = 1 - p.2 := div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')
  have hd₁ : d ≤ (1 / 8 : ℝ) := (local_support hlocal).le
  have hmul := mul_pos hv₀ (pow_pos hd 3)
  have hle := (mul_le_mul_of_nonneg_right hv₁ (pow_nonneg hd.le 3)).trans
    (by simpa only [one_mul] using pow_le_pow_left₀ hd.le hd₁ 3)
  norm_num at hle
  exact ⟨by linarith [ht.1], by linarith [ht.2], by linarith, by linarith⟩

theorem mixture_density_near_diagonal {p : ℝ × ℝ}
    (hp : p ∈ triangle) (hgap : p.2 - p.1 ≤ 1 / 3) :
    mixtureDensity p = 2 / 3 := by
  have hz : stripeDensity p = 0 := by
    by_contra h
    exact (not_lt_of_ge hgap) (stripe_support h).2.1
  simp [mixtureDensity, hp, hz]

/-- The stripe vanishes locally on its singular first-coordinate line below the top edge. -/
theorem stripe_eventually_zero {u : ℝ} (hu : u < 1) :
    stripeDensity =ᶠ[𝓝 ((1 / 2 : ℝ), u)] fun _ => 0 := by
  have hc : Continuous (fun p : ℝ × ℝ => 1 - p.2 - |p.1 - 1 / 2| ^ 3) :=
    (continuous_const.sub continuous_snd).sub ((continuous_fst.sub continuous_const).abs.pow 3)
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 ((1 / 2 : ℝ), u),
      0 < 1 - p.2 - |p.1 - 1 / 2| ^ 3 :=
    hc.continuousAt.eventually (lt_mem_nhds (by simpa using sub_pos.mpr hu))
  filter_upwards [hpos] with p hp
  simp only [stripeDensity, affineFiberDensity, Prod.fst, Prod.snd]
  by_cases hz : |p.1 - 1 / 2| = 0
  · rw [hz]
    simp
  · have hd : 0 < |p.1 - 1 / 2| ^ 3 := pow_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)) 3
    have hv : 1 < (1 - p.2) / |p.1 - 1 / 2| ^ 3 := by
      rw [lt_div_iff₀ hd]
      linarith
    have he : remoteBump.normed volume ((1 - p.2) / |p.1 - 1 / 2| ^ 3) = 0 := by
      by_contra hne
      have hupper := (abs_lt.mp (remote_support hne)).2
      linarith
    rw [he, zero_div, mul_zero, zero_div]

theorem stripe_smooth :
    ContDiffOn ℝ ∞ stripeDensity {p : ℝ × ℝ | p.2 < 1} := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  by_cases ht : p.1 = 1 / 2
  · have he := stripe_eventually_zero hp
    rw [show ((1 / 2 : ℝ), p.2) = p from Prod.ext ht.symm rfl] at he
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have ha : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1 - 1 / 2) p :=
      contDiffAt_fst.sub contDiffAt_const
    have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => |q.1 - 1 / 2|) p :=
      by
        have hc := ha.continuousAt
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr ht) with hn | hp
        · apply ha.neg.congr_of_eventuallyEq
          filter_upwards [hc.eventually (gt_mem_nhds hn)] with q hq
          exact abs_of_neg hq
        · apply ha.congr_of_eventuallyEq
          filter_upwards [hc.eventually (lt_mem_nhds hp)] with q hq
          exact abs_of_pos hq
    have hne : |p.1 - 1 / 2| ≠ 0 := (abs_pos.mpr (sub_ne_zero.mpr ht)).ne'
    have hv : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (1 - q.2) / |q.1 - 1 / 2| ^ 3) p :=
      (contDiffAt_const.sub contDiffAt_snd).div (hd.pow 3) (pow_ne_zero 3 hne)
    exact (((hd.rpow_const_of_ne hne).mul
      (localBump.contDiff.contDiffAt.comp p contDiffAt_fst)).mul
      ((remoteBump.contDiff_normed.contDiffAt.comp p hv).div (hd.pow 3)
        (pow_ne_zero 3 hne))).div_const _

theorem mixture_smooth : ContDiffOn ℝ ∞ mixtureDensity triangle := by
  have hs := stripe_smooth.mono (show triangle ⊆ {p : ℝ × ℝ | p.2 < 1} from
    fun _ hp => hp.2.2)
  have hc : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ => (2 / 3 : ℝ)) triangle :=
    contDiffOn_const
  apply (hc.add (hc.mul hs)).congr
  intro p hp
  simp [mixtureDensity, hp]

private theorem local_weight_integrable : Integrable (stripeWeight localBump) :=
  stripeWeight_integrable localBump.continuous.measurable localBump.nonneg'
    (fun _ => localBump.le_one) (by
      intro t ht
      by_contra h
      obtain ⟨h₁, h₂⟩ := abs_lt.mp (local_support h)
      exact ht ⟨by linarith, by linarith⟩)

theorem stripe_normalizer_pos : 0 < ∫ t, stripeWeight localBump t := by
  apply stripeWeight_integral_pos (by norm_num : 0 < (1 / 16 : ℝ)) localBump.nonneg' _ local_weight_integrable
  intro t ht
  apply localBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |t - 1 / 2| ≤ (1 / 16 : ℝ)
  exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The local first-marginal density is exactly a multiple of the negative power. -/
theorem stripe_first_density_on_plateau {t : ℝ} (ht : |t - 1 / 2| ≤ 1 / 16) :
    stripeWeight localBump t / (∫ x, stripeWeight localBump x) =
      |t - 1 / 2| ^ (-(9 / 10) : ℝ) / (∫ x, stripeWeight localBump x) := by
  have hb : localBump t = 1 := localBump.one_of_mem_closedBall
    (by rwa [Metric.mem_closedBall, Real.dist_eq])
  simp [stripeWeight, hb]

private theorem triangle_measurable : MeasurableSet triangle :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))

noncomputable def triangleMeasure : Measure (ℝ × ℝ) :=
  (volume.prod volume).restrict triangle

noncomputable def mixture : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (2 / 3 : ℝ) • triangleMeasure +
    ENNReal.ofReal (2 / 3 : ℝ) • explicitStripe

private theorem triangle_fst_map :
    Measure.map Prod.fst triangleMeasure =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun t => ENNReal.ofReal (1 - t)) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, triangleMeasure,
    Measure.restrict_apply (measurable_fst hs), Measure.prod_apply
      ((measurable_fst hs).inter triangle_measurable), withDensity_apply _ hs,
    Measure.restrict_restrict hs]
  rw [← lintegral_indicator (hs.inter measurableSet_Ioo)]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ s ∩ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem ht]
    have he : Prod.mk t ⁻¹' (Prod.fst ⁻¹' s ∩ triangle) = Ioo t 1 := by
      ext u
      simp [triangle, ht.1, ht.2.1]
    rw [he, Real.volume_Ioo]
  · rw [indicator_of_not_mem ht]
    have he : Prod.mk t ⁻¹' (Prod.fst ⁻¹' s ∩ triangle) = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro u hu
      change t ∈ s ∧ 0 < t ∧ t < u ∧ u < 1 at hu
      exact ht ⟨hu.1, hu.2.1, hu.2.2.1.trans hu.2.2.2⟩
    simp [he]

private theorem triangle_snd_map :
    Measure.map Prod.snd triangleMeasure =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity ENNReal.ofReal := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, triangleMeasure,
    Measure.restrict_apply (measurable_snd hs), Measure.prod_apply_symm
      ((measurable_snd hs).inter triangle_measurable), withDensity_apply _ hs,
    Measure.restrict_restrict hs]
  rw [← lintegral_indicator (hs.inter measurableSet_Ioo)]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ s ∩ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hu]
    have he : (fun t => (t, u)) ⁻¹' (Prod.snd ⁻¹' s ∩ triangle) = Ioo 0 u := by
      ext t
      simp [triangle, hu.1, hu.2.2]
    rw [he, Real.volume_Ioo, sub_zero]
  · rw [indicator_of_not_mem hu]
    have he : (fun t => (t, u)) ⁻¹' (Prod.snd ⁻¹' s ∩ triangle) = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro t ht
      change u ∈ s ∧ 0 < t ∧ t < u ∧ u < 1 at ht
      exact hu ⟨ht.1, ht.2.1.trans ht.2.2.1, ht.2.2.2⟩
    simp [he]

private theorem triangle_mass : triangleMeasure univ = ENNReal.ofReal (1 / 2 : ℝ) := by
  calc
    triangleMeasure univ = Measure.map Prod.snd triangleMeasure univ := by
      rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
    _ = _ := ?_
  rw [triangle_snd_map, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : IntegrableOn (fun t : ℝ => t) (Ioo 0 1) :=
    continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ht.1.le

theorem mixture_probability : IsProbabilityMeasure mixture := by
  letI : IsProbabilityMeasure explicitStripe := explicitStripe_probability
  constructor
  simp only [mixture, Measure.add_apply, Measure.smul_apply, smul_eq_mul, triangle_mass,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2 / 3 * (1 / 2)) (by norm_num)]
  norm_num

/-- The sum of the base visit measures is the constant-density measure. -/
theorem triangle_visit_measure :
    Measure.map Prod.fst triangleMeasure + Measure.map Prod.snd triangleMeasure =
      volume.restrict (Ioo (0 : ℝ) 1) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  rw [triangle_fst_map, triangle_snd_map,
    ← withDensity_add_right _ (show Measurable ENNReal.ofReal from measurable_id.ennreal_ofReal)]
  have he : (fun t : ℝ => ENNReal.ofReal (1 - t)) + ENNReal.ofReal =ᵐ[μ] fun _ => 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    change ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2.le) ht.1.le, sub_add_cancel, ENNReal.ofReal_one]
  rw [withDensity_congr_ae he]
  exact withDensity_one

/-- The sum of the mixture visit measures dominates two thirds of Lebesgue measure on the unit interval. -/
theorem mixture_visit_lower :
    ENNReal.ofReal (2 / 3 : ℝ) • volume.restrict (Ioo (0 : ℝ) 1) ≤
      Measure.map Prod.fst mixture + Measure.map Prod.snd mixture := by
  rw [← triangle_visit_measure, smul_add]
  refine add_le_add ?_ ?_
  · rw [mixture, Measure.map_add _ _ measurable_fst, Measure.map_smul]
    exact Measure.le_add_right le_rfl
  · rw [mixture, Measure.map_add _ _ measurable_snd, Measure.map_smul]
    exact Measure.le_add_right le_rfl

private theorem stripeDensity_measurable : Measurable stripeDensity := by
  have habs : Continuous (fun p : ℝ × ℝ => |p.1 - 1 / 2|) :=
    (continuous_fst.sub continuous_const).abs
  have hr := ((Real.continuous_rpow_const (q := (9 / 10 : ℝ)) (by norm_num)).comp habs).measurable.inv
  have hpoly := (habs.pow 3).measurable
  have hv : Measurable (fun p : ℝ × ℝ => (1 - p.2) / |p.1 - 1 / 2| ^ 3) :=
    (measurable_const.sub measurable_snd).div hpoly
  change Measurable (fun p : ℝ × ℝ => (|p.1 - 1 / 2| ^ (-(9 / 10) : ℝ) *
    localBump p.1 * (remoteBump.normed volume ((1 - p.2) / |p.1 - 1 / 2| ^ 3) /
    |p.1 - 1 / 2| ^ 3)) / (∫ t, stripeWeight localBump t))
  simp_rw [Real.rpow_neg (abs_nonneg _) (9 / 10 : ℝ)]
  exact ((hr.mul (localBump.continuous.measurable.comp measurable_fst)).mul
    ((remoteBump.continuous_normed.measurable.comp hv).div hpoly)).div_const _

private theorem stripeDensity_nonneg (p : ℝ × ℝ) : 0 ≤ stripeDensity p := by
  have hm : 0 ≤ ∫ t, stripeWeight localBump t :=
    integral_nonneg fun t => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) localBump.nonneg
  unfold stripeDensity affineFiberDensity stripeWeight
  exact div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) localBump.nonneg)
    (div_nonneg (remoteBump.nonneg_normed _) (pow_nonneg (abs_nonneg _) _))) hm

theorem mixture_withDensity :
    mixture = (volume.prod volume).withDensity (fun p => ENNReal.ofReal (mixtureDensity p)) := by
  let c := ENNReal.ofReal (2 / 3 : ℝ)
  let f : ℝ × ℝ → ℝ≥0∞ := triangle.indicator (fun _ => c)
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (stripeDensity p)
  have hnonneg : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have he : (fun p => ENNReal.ofReal (mixtureDensity p)) = f + c • g := by
    funext p
    change ENNReal.ofReal (mixtureDensity p) = f p + c * g p
    by_cases hp : p ∈ triangle <;>
      simp [mixtureDensity, hp, f, c, g, ENNReal.ofReal_mul hnonneg,
        ENNReal.ofReal_add hnonneg (mul_nonneg hnonneg (stripeDensity_nonneg p))]
  have hf : Measurable f := measurable_const.indicator triangle_measurable
  rw [he, withDensity_add_left hf, withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  change c • triangleMeasure + c • explicitStripe =
    (volume.prod volume).withDensity (triangle.indicator (fun _ => c)) + c • explicitStripe
  rw [withDensity_indicator triangle_measurable]
  exact congrArg (fun m : Measure (ℝ × ℝ) => m + c • explicitStripe) (withDensity_const c).symm

theorem mixture_supported : mixture triangleᶜ = 0 := by
  rw [mixture_withDensity, withDensity_apply _ triangle_measurable.compl]
  rw [← lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume.prod volume) triangle_measurable.compl] with p hp
  have hnot : p ∉ triangle := hp
  have hzero : stripeDensity p = 0 := by
    by_contra h
    obtain ⟨h₁, h₂, h₃, _⟩ := stripe_support h
    exact hnot ⟨h₁, by linarith, h₃⟩
  simp [mixtureDensity, hnot, hzero]

private theorem atomless_marginals_of_ac {μ : Measure (ℝ × ℝ)}
    (hμ : μ ≪ volume.prod volume) :
    NoAtoms (μ.map Prod.fst) ∧ NoAtoms (μ.map Prod.snd) := by
  constructor <;> constructor
  · intro t
    rw [Measure.map_apply measurable_fst (measurableSet_singleton t)]
    apply hμ
    have he : Prod.fst ⁻¹' {t} = {t} ×ˢ (univ : Set ℝ) := by ext p; simp
    simp [he, Measure.prod_prod]
  · intro u
    rw [Measure.map_apply measurable_snd (measurableSet_singleton u)]
    apply hμ
    have he : Prod.snd ⁻¹' {u} = (univ : Set ℝ) ×ˢ {u} := by ext p; simp
    simp [he, Measure.prod_prod]

theorem mixture_atomless_marginals :
    NoAtoms (mixture.map Prod.fst) ∧ NoAtoms (mixture.map Prod.snd) := by
  rw [mixture_withDensity]
  exact atomless_marginals_of_ac (withDensity_absolutelyContinuous _ _)

theorem stripe_atomless_marginals :
    NoAtoms (explicitStripe.map Prod.fst) ∧ NoAtoms (explicitStripe.map Prod.snd) :=
  atomless_marginals_of_ac (withDensity_absolutelyContinuous _ _)

theorem mixture_fst_map :
    Measure.map Prod.fst mixture =
      ENNReal.ofReal (2 / 3 : ℝ) •
        (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun t => ENNReal.ofReal (1 - t)) +
      ENNReal.ofReal (2 / 3 : ℝ) • volume.withDensity
        (fun t => ENNReal.ofReal (stripeWeight localBump t / (∫ x, stripeWeight localBump x))) := by
  simp only [mixture, Measure.map_add _ _ measurable_fst, Measure.map_smul,
    triangle_fst_map, explicitStripe_fst_map]

noncomputable def mixtureFirstDensity (t : ℝ) : ℝ :=
  (2 / 3) * ((Ioo (0 : ℝ) 1).indicator (fun x => 1 - x) t +
    stripeWeight localBump t / (∫ x, stripeWeight localBump x))

theorem mixture_first_density :
    Measure.map Prod.fst mixture =
      volume.withDensity (ENNReal.ofReal ∘ mixtureFirstDensity) := by
  rw [mixture_fst_map]
  let f : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (1 - t))
  let g : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (stripeWeight localBump t / (∫ x, stripeWeight localBump x))
  let c := ENNReal.ofReal (2 / 3 : ℝ)
  have hmeas : Measurable f :=
    (measurable_const.sub measurable_id).ennreal_ofReal.indicator measurableSet_Ioo
  have hnn : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have he : ENNReal.ofReal ∘ mixtureFirstDensity = c • (f + g) := by
    funext t
    have hg : 0 ≤ stripeWeight localBump t / (∫ x, stripeWeight localBump x) :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) localBump.nonneg)
        stripe_normalizer_pos.le
    change ENNReal.ofReal (mixtureFirstDensity t) = c * (f t + g t)
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp [mixtureFirstDensity, ht, f, g, c, ENNReal.ofReal_mul hnn,
        ENNReal.ofReal_add (sub_nonneg.mpr ht.2.le) hg]
    · simp [mixtureFirstDensity, ht, f, g, c, ENNReal.ofReal_mul hnn]
  rw [he, withDensity_smul' _ _ ENNReal.ofReal_ne_top, withDensity_add_left hmeas,
    smul_add, withDensity_indicator measurableSet_Ioo]

theorem mixture_first_density_asymptotic :
    Tendsto (fun t => |t - 1 / 2| ^ (9 / 10 : ℝ) * mixtureFirstDensity t)
      (𝓝[≠] (1 / 2 : ℝ)) (𝓝 ((2 / 3 : ℝ) / (∫ x, stripeWeight localBump x))) := by
  let m := ∫ x, stripeWeight localBump x
  let g := fun t : ℝ => (2 / 3 : ℝ) * (|t - 1 / 2| ^ (9 / 10 : ℝ) * (1 - t) + 1 / m)
  have hc : Continuous (fun t : ℝ => |t - 1 / 2| ^ (9 / 10 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).comp (continuous_id.sub continuous_const).abs
  have hg : Continuous g :=
    continuous_const.mul ((hc.mul (continuous_const.sub continuous_id)).add continuous_const)
  have hlimit : g (1 / 2) = (2 / 3 : ℝ) / m := by
    simp [g, Real.zero_rpow (by norm_num : (9 / 10 : ℝ) ≠ 0), div_eq_mul_inv]
  rw [← hlimit]
  refine (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hclose : ∀ᶠ t : ℝ in 𝓝[≠] (1 / 2 : ℝ), t ∈ Ioo (7 / 16 : ℝ) (9 / 16) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hpunct : ∀ᶠ t : ℝ in 𝓝[≠] (1 / 2 : ℝ), t ≠ 1 / 2 := self_mem_nhdsWithin
  filter_upwards [hclose, hpunct] with t ht hne
  have hunit : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hplateau : |t - 1 / 2| ≤ 1 / 16 :=
    abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hp : |t - 1 / 2| ^ (9 / 10 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) _).ne'
  rw [mixtureFirstDensity, indicator_of_mem hunit, stripe_first_density_on_plateau hplateau,
    Real.rpow_neg (abs_nonneg _)]
  change (2 / 3 : ℝ) * (|t - 1 / 2| ^ (9 / 10 : ℝ) * (1 - t) + 1 / m) =
    |t - 1 / 2| ^ (9 / 10 : ℝ) *
      ((2 / 3) * (1 - t + (|t - 1 / 2| ^ (9 / 10 : ℝ))⁻¹ / m))
  conv_rhs =>
    rw [mul_left_comm, mul_add (|t - 1 / 2| ^ (9 / 10 : ℝ)), ← mul_div_assoc, mul_inv_cancel₀ hp]

/-- The contribution from the two base tail marks, with the mixture weight included. -/
noncomputable def baseTailLoss (F : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 / 3 : ℝ) *
    ((∫⁻ p, ENNReal.ofReal ((Real.sqrt (F p.1) - Real.sqrt p.1) ^ 2) ∂triangleMeasure) +
     (∫⁻ p, ENNReal.ofReal ((Real.sqrt (1 - F p.2) - Real.sqrt (1 - p.2)) ^ 2)
        ∂triangleMeasure))

private theorem square_le_hellinger {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    (p - q) ^ 2 ≤ 4 * (Real.sqrt p - Real.sqrt q) ^ 2 := by
  have hsp : Real.sqrt p ≤ 1 := by simpa using Real.sqrt_le_sqrt hp.2
  have hsq : Real.sqrt q ≤ 1 := by simpa using Real.sqrt_le_sqrt hq.2
  have hb : (Real.sqrt p + Real.sqrt q) ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q))
      (show Real.sqrt p + Real.sqrt q ≤ 2 by linarith) 2
    norm_num at h
    exact h
  calc
    (p - q) ^ 2 = (Real.sqrt p + Real.sqrt q) ^ 2 * (Real.sqrt p - Real.sqrt q) ^ 2 := by
      calc
        _ = (Real.sqrt p ^ 2 - Real.sqrt q ^ 2) ^ 2 := by
          rw [Real.sq_sqrt hp.1, Real.sq_sqrt hq.1]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)

/-- The base tails already control the integrated square error in Proposition 3. -/
theorem base_tail_coercivity {F : ℝ → ℝ} (hF : Measurable F)
    (hFunit : ∀ t ∈ Ioo (0 : ℝ) 1, F t ∈ Icc 0 1) :
    ENNReal.ofReal (2 / 3 : ℝ) *
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((F t - t) ^ 2)) ≤ 4 * baseTailLoss F := by
  let e : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((F t - t) ^ 2)
  let a : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((Real.sqrt (F t) - Real.sqrt t) ^ 2)
  let b : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal
    ((Real.sqrt (1 - F t) - Real.sqrt (1 - t)) ^ 2)
  have he : Measurable e := ((hF.sub measurable_id).pow_const 2).ennreal_ofReal
  have ha : Measurable a :=
    (((Real.continuous_sqrt.measurable.comp hF).sub Real.continuous_sqrt.measurable).pow_const 2).ennreal_ofReal
  have hb : Measurable b :=
    (((Real.continuous_sqrt.measurable.comp (measurable_const.sub hF)).sub
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))).pow_const 2).ennreal_ofReal
  have htri : ∀ᵐ p ∂triangleMeasure, p ∈ triangle := ae_restrict_mem triangle_measurable
  have hl : (∫⁻ p, e p.1 ∂triangleMeasure) ≤ 4 * ∫⁻ p, a p.1 ∂triangleMeasure := by
    rw [← lintegral_const_mul (f := fun p : ℝ × ℝ => a p.1) _ (ha.comp measurable_fst)]
    apply lintegral_mono_ae
    filter_upwards [htri] with p hp
    have h₁ : p.1 ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.1.trans hp.2.2⟩
    have h := ENNReal.ofReal_le_ofReal (square_le_hellinger (hFunit _ h₁)
      ⟨h₁.1.le, h₁.2.le⟩)
    simpa [e, a, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)] using h
  have hr : (∫⁻ p, e p.2 ∂triangleMeasure) ≤ 4 * ∫⁻ p, b p.2 ∂triangleMeasure := by
    rw [← lintegral_const_mul (f := fun p : ℝ × ℝ => b p.2) _ (hb.comp measurable_snd)]
    apply lintegral_mono_ae
    filter_upwards [htri] with p hp
    have h₂ : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans hp.2.1, hp.2.2⟩
    have hv := hFunit _ h₂
    have h := square_le_hellinger (p := 1 - F p.2) (q := 1 - p.2)
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
      ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
    have hsq : (1 - F p.2 - (1 - p.2)) ^ 2 = (F p.2 - p.2) ^ 2 := by ring
    rw [hsq] at h
    simpa [e, b, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)] using
      ENNReal.ofReal_le_ofReal h
  have hleft := lintegral_map (μ := triangleMeasure) he measurable_fst
  have hright := lintegral_map (μ := triangleMeasure) he measurable_snd
  have h := add_le_add hl hr
  rw [← hleft, ← hright, ← lintegral_add_measure, triangle_visit_measure, ← mul_add] at h
  change ENNReal.ofReal (2 / 3 : ℝ) * (∫⁻ t in Ioo (0 : ℝ) 1, e t) ≤
    4 * (ENNReal.ofReal (2 / 3 : ℝ) *
      ((∫⁻ p, a p.1 ∂triangleMeasure) + (∫⁻ p, b p.2 ∂triangleMeasure)))
  rw [mul_left_comm]
  exact mul_le_mul_left' h _

/-- The local joint CDF on either side of the diagonal. -/
theorem mixture_local_cdf {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (hu' : u ≤ 3 / 4) :
    mixture (Iic t ×ˢ Iic u) =
      ENNReal.ofReal ((2 * (min t u) * u - (min t u) ^ 2) / 3) := by
  let s : Set (ℝ × ℝ) := Iic t ×ˢ Iic u
  let m := min t u
  have hs : MeasurableSet s := measurableSet_Iic.prod measurableSet_Iic
  have hsm : explicitStripe s = 0 := by
    change (volume.prod volume).withDensity (fun p => ENNReal.ofReal (stripeDensity p)) s = 0
    rw [withDensity_apply _ hs]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem (μ := volume.prod volume) hs] with p hp
    have hz : stripeDensity p = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hp.2.trans hu')) (stripe_support hn).2.2.2
    simp [hz]
  have hbase : triangleMeasure s = ENNReal.ofReal (m * u - m ^ 2 / 2) := by
    rw [triangleMeasure, Measure.restrict_apply hs,
      Measure.prod_apply (hs.inter triangle_measurable)]
    have he : (fun a : ℝ => volume (Prod.mk a ⁻¹' (s ∩ triangle))) =
        (Ioc 0 m).indicator (fun a => ENNReal.ofReal (u - a)) := by
      funext a
      by_cases ha : a ∈ Ioc 0 m
      · have hat : a ≤ t := ha.2.trans (min_le_left _ _)
        rw [indicator_of_mem ha]
        have hf : Prod.mk a ⁻¹' (s ∩ triangle) = Ioc a u := by
          ext b
          change (a ≤ t ∧ b ≤ u) ∧ (0 < a ∧ a < b ∧ b < 1) ↔ a < b ∧ b ≤ u
          constructor
          · exact fun h => ⟨h.2.2.1, h.1.2⟩
          · exact fun h => ⟨⟨hat, h.2⟩, ha.1, h.1, by linarith [h.2]⟩
        rw [hf, Real.volume_Ioc]
      · rw [indicator_of_not_mem ha]
        have hf : Prod.mk a ⁻¹' (s ∩ triangle) = ∅ := by
          apply eq_empty_iff_forall_not_mem.mpr
          intro b hb
          change (a ≤ t ∧ b ≤ u) ∧ (0 < a ∧ a < b ∧ b < 1) at hb
          exact ha ⟨hb.2.1, le_min hb.1.1 (hb.2.2.1.le.trans hb.1.2)⟩
        simp [hf]
    rw [he, lintegral_indicator measurableSet_Ioc]
    have hm : 0 ≤ m := le_min ht.le hu.le
    have hic : IntervalIntegrable (fun a : ℝ => u - a) volume 0 m :=
      (continuous_const.sub continuous_id).intervalIntegrable _ _
    have hi : IntegrableOn (fun a : ℝ => u - a) (Ioc 0 m) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hm).mp hic
    rw [← ofReal_integral_eq_lintegral_ofReal hi, ← intervalIntegral.integral_of_le hm]
    · have hc : IntervalIntegrable (fun _ : ℝ => u) volume 0 m :=
        continuous_const.intervalIntegrable _ _
      have hx : IntervalIntegrable (fun x : ℝ => x) volume 0 m :=
        continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hc hx, intervalIntegral.integral_const, integral_id]
      congr 1
      simp only [smul_eq_mul]
      ring
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun a ha =>
        sub_nonneg.mpr (ha.2.trans (min_le_right _ _))
  change mixture s = _
  rw [mixture, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, hsm, mul_zero, add_zero, hbase, ←
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  congr 1
  ring

theorem mixture_cdf_at_target :
    mixture (Iic (1 / 2 : ℝ) ×ˢ Iic (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 12 : ℝ) := by
  rw [mixture_local_cdf (by norm_num) (by norm_num) (by norm_num), min_self]
  norm_num

theorem stripe_remote_band_mass {δ : ℝ} (hδ : 0 < δ)
    (hsmall : (7 / 4 * δ) ^ (1 / 3 : ℝ) ≤ 1 / 16) :
    ENNReal.ofReal
      ((10 * ((7 / 4 : ℝ) ^ (1 / 30 : ℝ) - (3 / 2 : ℝ) ^ (1 / 30 : ℝ)) /
        (∫ t, stripeWeight localBump t)) * δ ^ (1 / 30 : ℝ)) ≤
      explicitStripe (Prod.snd ⁻¹' Icc (1 - 2 * δ) (1 - δ)) := by
  let l := (3 / 2 * δ) ^ (1 / 3 : ℝ)
  let r := (7 / 4 * δ) ^ (1 / 3 : ℝ)
  let s : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioc (1 / 2 + l) (1 / 2 + r)
  let b : Set (ℝ × ℝ) := Prod.snd ⁻¹' Icc (1 - 2 * δ) (1 - δ)
  let mass := ∫ t, stripeWeight localBump t
  have hl : 0 < l := Real.rpow_pos_of_pos (by positivity) _
  have hle : l ≤ r := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hcube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hs : MeasurableSet s := measurable_fst measurableSet_Ioc
  have hb : MeasurableSet b := measurable_snd measurableSet_Icc
  have hin {p : ℝ × ℝ} (hp : p ∈ s) (hn : stripeDensity p ≠ 0) : p ∈ b := by
    let d := |p.1 - 1 / 2|
    let v := (1 - p.2) / d ^ 3
    change p.1 ∈ Ioc (1 / 2 + l) (1 / 2 + r) at hp
    have hp₁ : 0 < p.1 - 1 / 2 := by linarith [hp.1]
    have hda : d = p.1 - 1 / 2 := abs_of_pos hp₁
    have hd : 0 < d := hda.symm ▸ hp₁
    have hlo : l ≤ d := by linarith [hp.1]
    have hhi : d ≤ r := by linarith [hp.2]
    have h₁ := pow_le_pow_left₀ hl.le hlo 3
    have h₂ := pow_le_pow_left₀ hd.le hhi 3
    change (d ^ (-(9 / 10) : ℝ) * localBump p.1 *
      (remoteBump.normed volume v / d ^ 3)) / mass ≠ 0 at hn
    have hv := abs_lt.mp (remote_support (v := v)
      (fun hz => hn (by rw [hz, zero_div, mul_zero, zero_div])))
    have hv₁ : v ≤ 1 := by linarith [hv.2]
    have hv₂ : 3 / 4 ≤ v := by linarith [hv.1]
    have he : v * d ^ 3 = 1 - p.2 := div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')
    have hlow := mul_le_mul_of_nonneg_right hv₂ (pow_nonneg hd.le 3)
    have hhigh := mul_le_mul_of_nonneg_right hv₁ (pow_nonneg hd.le 3)
    change ((3 / 2 * δ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ d ^ 3 at h₁
    change d ^ 3 ≤ ((7 / 4 * δ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) at h₂
    rw [hcube (by positivity)] at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  have hzero : explicitStripe (s \ b) = 0 := by
    change (volume.prod volume).withDensity (fun p => ENNReal.ofReal (stripeDensity p)) (s \ b) = 0
    rw [withDensity_apply _ (hs.diff hb)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem (μ := volume.prod volume) (hs.diff hb)] with p hp
    have hz : stripeDensity p = 0 := by
      by_contra h
      exact hp.2 (hin hp.1 h)
    simp [hz]
  have hmeasure : explicitStripe s ≤ explicitStripe b := by
    have hsub : s ⊆ b ∪ (s \ b) := by
      intro p hp
      by_cases hb' : p ∈ b
      · exact Or.inl hb'
      · exact Or.inr ⟨hp, hb'⟩
    calc
      explicitStripe s ≤ explicitStripe (b ∪ (s \ b)) := measure_mono hsub
      _ ≤ explicitStripe b + explicitStripe (s \ b) := measure_union_le _ _
      _ = explicitStripe b := by rw [hzero, add_zero]
  have hlocal : explicitStripe s =
      ENNReal.ofReal ((∫ x in l..r, x ^ (-(9 / 10) : ℝ)) / mass) := by
    change explicitStripe (Prod.fst ⁻¹' Ioc (1 / 2 + l) (1 / 2 + r)) = _
    rw [← Measure.map_apply measurable_fst measurableSet_Ioc, explicitStripe_fst_map,
      withDensity_apply _ measurableSet_Ioc]
    have hcongr : (fun x => ENNReal.ofReal (stripeWeight localBump x / mass)) =ᵐ[
        volume.restrict (Ioc (1 / 2 + l) (1 / 2 + r))]
        fun x => ENNReal.ofReal ((x - 1 / 2) ^ (-(9 / 10) : ℝ) / mass) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      have hpos : 0 < x - 1 / 2 := by linarith [hx.1]
      have hs' : |x - 1 / 2| ≤ 1 / 16 := by
        rw [abs_of_pos hpos]
        linarith [hx.2]
      rw [stripe_first_density_on_plateau hs', abs_of_pos hpos]
    rw [lintegral_congr_ae hcongr]
    have hint : IntervalIntegrable (fun x : ℝ => (x - 1 / 2) ^ (-(9 / 10) : ℝ) / mass)
        volume (1 / 2 + l) (1 / 2 + r) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by linarith : 1 / 2 + l ≤ 1 / 2 + r)]
      exact ((continuous_id.sub continuous_const).continuousOn.rpow_const
        (fun x hx => Or.inl (by change x - 1 / 2 ≠ 0; linarith [hx.1]))).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_div]
    · apply congrArg (fun q : ℝ => ENNReal.ofReal (q / mass))
      have hh := intervalIntegral.integral_comp_add_left
        (fun x : ℝ => (x - 1 / 2) ^ (-(9 / 10) : ℝ)) (a := l) (b := r) (1 / 2)
      simpa only [add_sub_cancel_left] using hh.symm
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
        div_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _) (integral_nonneg fun t =>
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) localBump.nonneg)
  have hp : (∫ x in l..r, x ^ (-(9 / 10) : ℝ)) =
      10 * ((7 / 4 : ℝ) ^ (1 / 30 : ℝ) - (3 / 2 : ℝ) ^ (1 / 30 : ℝ)) * δ ^ (1 / 30 : ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num [show (-(9 / 10) : ℝ) + 1 = 1 / 10 by norm_num]
    dsimp only [l, r]
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num [show (1 / 3 : ℝ) * (1 / 10) = 1 / 30 by norm_num]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7 / 4) hδ.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) hδ.le]
    ring
  rw [hlocal, hp] at hmeasure
  simpa only [mul_div_right_comm] using hmeasure

theorem stripe_remote_band_pos {δ : ℝ} (hδ : 0 < δ)
    (hsmall : (7 / 4 * δ) ^ (1 / 3 : ℝ) ≤ 1 / 16) :
    0 < explicitStripe (Prod.snd ⁻¹' Icc (1 - 2 * δ) (1 - δ)) := by
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ?_) (stripe_remote_band_mass hδ hsmall)
  have hp : (3 / 2 : ℝ) ^ (1 / 30 : ℝ) < (7 / 4 : ℝ) ^ (1 / 30 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  exact mul_pos (div_pos (mul_pos (by norm_num) (sub_pos.mpr hp)) stripe_normalizer_pos)
    (Real.rpow_pos_of_pos hδ _)

/-- The right-tail mark controls the fitted endpoint on the remote band. The
cross-multiplied form retains the bound even before dividing by the band mass. -/
theorem stripe_remote_coercivity {δ : ℝ} (hδ : 0 ≤ δ) {F : ℝ → ℝ}
    (hF : Monotone F) (hunit : ∀ t, F t ≤ 1) :
    let b := Prod.snd ⁻¹' Icc (1 - 2 * δ) (1 - δ)
    ENNReal.ofReal (1 - F (1 - δ)) * explicitStripe b ≤
      ENNReal.ofReal (4 * δ) * explicitStripe b +
        2 * ∫⁻ p in b,
          ENNReal.ofReal ((Real.sqrt (1 - F p.2) - Real.sqrt (1 - p.2)) ^ 2) ∂explicitStripe := by
  dsimp only
  let b : Set (ℝ × ℝ) := Prod.snd ⁻¹' Icc (1 - 2 * δ) (1 - δ)
  let e : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((Real.sqrt (1 - F p.2) - Real.sqrt (1 - p.2)) ^ 2)
  change ENNReal.ofReal (1 - F (1 - δ)) * explicitStripe b ≤
    ENNReal.ofReal (4 * δ) * explicitStripe b + 2 * (∫⁻ p in b, e p ∂explicitStripe)
  have hb : MeasurableSet b := measurable_snd measurableSet_Icc
  have he : Measurable e := (((Real.continuous_sqrt.measurable.comp
    (measurable_const.sub (hF.measurable.comp measurable_snd))).sub
    (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_snd))).pow_const 2).ennreal_ofReal
  calc
    _ = ∫⁻ _ in b, ENNReal.ofReal (1 - F (1 - δ)) ∂explicitStripe := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ p in b, ENNReal.ofReal (4 * δ) + 2 * e p ∂explicitStripe := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := explicitStripe) hb] with p hp
      change p.2 ∈ Icc (1 - 2 * δ) (1 - δ) at hp
      have hq : 0 ≤ 1 - p.2 := by linarith [hp.2]
      have hmark : 1 - F p.2 ≤ 2 * (1 - p.2) +
          2 * (Real.sqrt (1 - F p.2) - Real.sqrt (1 - p.2)) ^ 2 := by
        nlinarith [Real.sq_sqrt (sub_nonneg.mpr (hunit p.2)), Real.sq_sqrt hq,
          sq_nonneg (Real.sqrt (1 - F p.2) - 2 * Real.sqrt (1 - p.2))]
      have hmono := hF hp.2
      have hbound : 1 - F (1 - δ) ≤ 4 * δ +
          2 * (Real.sqrt (1 - F p.2) - Real.sqrt (1 - p.2)) ^ 2 := by
        linarith [hp.1]
      simpa [e, ENNReal.ofReal_add (by positivity : 0 ≤ 4 * δ)
        (by positivity : 0 ≤ 2 * (Real.sqrt (1 - F p.2) - Real.sqrt (1 - p.2)) ^ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using ENNReal.ofReal_le_ofReal hbound
    _ = _ := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ he]

private theorem oracle_mean_ge_tilt {t u w : ℝ} (h : 0 ≤ t - w) (hw : 0 < w)
    (h₁ : w ≤ 1) (h₂ : w < u) :
    t - w ≤ t / w - (u - t) / (u - w) := by
  have hform : t / w - (u - t) / (u - w) = (t - w) / w + (t - w) / (u - w) := by
    field_simp [hw.ne', sub_ne_zero.mpr h₂.ne']
    ring
  rw [hform]
  exact ((le_div_iff₀ hw).2 (mul_le_of_le_one_right h h₁)).trans
    (le_add_of_nonneg_right (div_nonneg h (sub_nonneg.mpr h₂.le)))

/-- The actual expected oracle score of the right stripe dominates the drift
integral on every manuscript prefix that reaches the target. The three mark
probabilities are t, u-t, and 1-u, and the right tail has zero local score. -/
theorem stripe_oracle_prefix_drift {a l : ℝ}
    (ha : 0 < a) (hal : a ≤ l) (ha₀ : a ≤ 1 / 16) (hl₀ : l - a ≤ 1 / 16) :
    ENNReal.ofReal (((l * l ^ (1 / 10 : ℝ)) / 8) / (∫ x, stripeWeight localBump x)) ≤
      ∫⁻ p in Prod.fst ⁻¹' Ioc (1 / 2 - a) (1 / 2 - a + l),
        ENNReal.ofReal (p.1 / ((p.1 + (1 / 2 - 2 * a)) / 2) -
          (p.2 - p.1) / (p.2 - (p.1 + (1 / 2 - 2 * a)) / 2)) ∂explicitStripe := by
  let m := ∫ x, stripeWeight localBump x
  let s := Ioc (1 / 2 - a) (1 / 2 - a + l)
  let w := fun t : ℝ => (t + (1 / 2 - 2 * a)) / 2
  let d := fun t : ℝ => (t - (1 / 2 - 2 * a)) / 2
  let f := fun t : ℝ => stripeWeight localBump t / m
  have hc : Continuous d := (continuous_id.sub continuous_const).div_const _
  have hf₀ (t) : 0 ≤ f t :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) localBump.nonneg)
      stripe_normalizer_pos.le
  have hdm (t) (ht : t ∈ s) : 0 ≤ d t := by
    change 1 / 2 - a < t ∧ t ≤ 1 / 2 - a + l at ht
    dsimp [d]
    linarith [ht.1]
  have hf : Measurable f := by
    have habs : Continuous (fun t : ℝ => |t - 1 / 2|) :=
      (continuous_id.sub continuous_const).abs
    have hr := ((Real.continuous_rpow_const (q := (9 / 10 : ℝ)) (by norm_num)).comp habs).measurable.inv
    dsimp only [f, stripeWeight]
    simp_rw [Real.rpow_neg (abs_nonneg _) (9 / 10 : ℝ)]
    exact (hr.mul localBump.continuous.measurable).div_const _
  have hi : IntegrableOn (fun t => d t * f t) s :=
    IntegrableOn.continuousOn_mul_of_subset hc.continuousOn
      (local_weight_integrable.div_const _).integrableOn isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self
  have hset :
      (∫⁻ p in Prod.fst ⁻¹' s, ENNReal.ofReal (d p.1) ∂explicitStripe) =
        ENNReal.ofReal (∫ t in s, d t * f t) := by
    rw [← setLIntegral_map measurableSet_Ioc hc.measurable.ennreal_ofReal measurable_fst,
      explicitStripe_fst_map]
    change (∫⁻ t in s, ENNReal.ofReal (d t) ∂volume.withDensity (fun t => ENNReal.ofReal (f t))) = _
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hf.ennreal_ofReal
      hc.measurable.ennreal_ofReal measurableSet_Ioc]
    rw [ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => mul_nonneg (hdm t ht) (hf₀ t)))]
    apply lintegral_congr_ae
    filter_upwards with t
    change ENNReal.ofReal (f t) * ENNReal.ofReal (d t) = ENNReal.ofReal (d t * f t)
    rw [mul_comm, ENNReal.ofReal_mul' (hf₀ t)]
  have hbound : ENNReal.ofReal (((l * l ^ (1 / 10 : ℝ)) / 8) / m) ≤
      (∫⁻ p in Prod.fst ⁻¹' s, ENNReal.ofReal (d p.1) ∂explicitStripe) := by
    rw [hset]
    apply ENNReal.ofReal_le_ofReal
    have h := normalizedStripe_prefix_drift ha hal ha₀ hl₀
    rw [intervalIntegral.integral_of_le (by linarith : 1 / 2 - a ≤ 1 / 2 - a + l)] at h
    exact h
  refine hbound.trans ?_
  apply lintegral_mono_ae
  have hstripe : ∀ᵐ p ∂explicitStripe.restrict (Prod.fst ⁻¹' s), stripeDensity p ≠ 0 := by
    apply ae_restrict_of_ae
    change ∀ᵐ p ∂(volume.prod volume).withDensity (fun p => ENNReal.ofReal (stripeDensity p)), _
    rw [ae_withDensity_iff stripeDensity_measurable.ennreal_ofReal]
    filter_upwards with p hp hz
    simp [hz] at hp
  filter_upwards [ae_restrict_mem (μ := explicitStripe) (measurable_fst measurableSet_Ioc), hstripe]
    with p hp hns
  have ht : p.1 ∈ s := hp
  change 1 / 2 - a < p.1 ∧ p.1 ≤ 1 / 2 - a + l at ht
  have hgeom := stripe_support hns
  have hdif : d p.1 = p.1 - w p.1 := by dsimp [d, w]; ring
  rw [hdif]
  apply ENNReal.ofReal_le_ofReal
  exact oracle_mean_ge_tilt (hdif ▸ hdm p.1 hp) (by dsimp [w]; linarith [ht.1])
    (by dsimp [w]; linarith [ht.2]) (by dsimp [w]; linarith [ht.2, hgeom.2.2.2])

#print axioms stripe_oracle_prefix_drift
#print axioms mixture_atomless_marginals
#print axioms stripe_atomless_marginals
#print axioms mixture_first_density
#print axioms mixture_first_density_asymptotic
#print axioms stripe_remote_band_pos
#print axioms stripe_remote_coercivity
#print axioms stripe_normalizer_pos
#print axioms stripe_remote_band_mass
#print axioms mixture_local_cdf
#print axioms mixture_cdf_at_target
#print axioms base_tail_coercivity
#print axioms mixture_withDensity
#print axioms mixture_supported
#print axioms mixture_fst_map
#print axioms mixture_probability
#print axioms triangle_visit_measure
#print axioms mixture_visit_lower
#print axioms stripe_support
#print axioms mixture_density_near_diagonal
#print axioms stripe_eventually_zero
#print axioms stripe_smooth
#print axioms mixture_smooth
#print axioms stripe_first_density_on_plateau

end GW.LEANCEX2
