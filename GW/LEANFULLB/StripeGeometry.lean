import GW.LEANFULLB.Statement
import GW.LEANCEX2.Design

/-! The explicit inspection law and its continuous diagonal representative. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

namespace GW.LEANFULLB

open LEANG1 (orderedTriangle originalDesign)
open LEANCEX (localBump remoteBump stripeWeight affineFiberDensity explicitStripe)
open LEANCEX2 (mixture triangle triangleMeasure mixtureDensity mixtureFirstDensity stripeDensity
  stripe_support stripe_normalizer_pos)

open private stripeDensity_nonneg triangle_measurable
  from GW.LEANCEX2.Design

noncomputable def stripeJointDensity (p : ℝ × ℝ) : ℝ :=
  2 / 3 + (2 / 3) * stripeDensity p

private theorem orderedTriangle_eq_stripe : orderedTriangle 0 1 = triangle := by
  ext p
  exact ⟨fun h => ⟨h.1.1, h.2.2, h.2.1.2⟩, fun h =>
    ⟨⟨h.1, h.2.1.trans h.2.2⟩, ⟨h.1.trans h.2.1, h.2.2⟩, h.2.1⟩⟩

private theorem stripeJointDensity_eqOn : EqOn stripeJointDensity mixtureDensity triangle := by
  intro p hp
  simp [stripeJointDensity, mixtureDensity, indicator_of_mem hp]

theorem stripeJointDensity_law : mixture = originalDesign 0 1 stripeJointDensity := by
  have hs : mixture.restrict triangle = mixture :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr LEANCEX2.mixture_supported)
  calc
    mixture = mixture.restrict triangle := hs.symm
    _ = ((volume.prod volume).restrict triangle).withDensity (ENNReal.ofReal ∘ mixtureDensity) := by
      rw [LEANCEX2.mixture_withDensity, restrict_withDensity triangle_measurable]
      rfl
    _ = originalDesign 0 1 stripeJointDensity := by
      rw [originalDesign, orderedTriangle_eq_stripe, Measure.volume_eq_prod]
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume.prod volume) triangle_measurable] with p hp
      exact congrArg ENNReal.ofReal (stripeJointDensity_eqOn hp).symm

theorem stripeJointDensity_regular :
    (∀ p ∈ orderedTriangle 0 1, 0 ≤ stripeJointDensity p) ∧
      ContDiffOn ℝ ∞ stripeJointDensity (orderedTriangle 0 1) ∧
      ∃ δ > 0, ∃ c > 0, ∀ p ∈ orderedTriangle 0 1, p.2 - p.1 < δ → stripeJointDensity p = c := by
  rw [orderedTriangle_eq_stripe]
  refine ⟨fun p _ => add_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (stripeDensity_nonneg p)), ?_, ?_⟩
  · exact LEANCEX2.mixture_smooth.congr stripeJointDensity_eqOn
  · refine ⟨1 / 3, by norm_num, 2 / 3, by norm_num, fun p hp hgap => ?_⟩
    exact (stripeJointDensity_eqOn hp).trans (LEANCEX2.mixture_density_near_diagonal hp hgap.le)

theorem stripeJointDensity_boundary :
    ∀ δ > 0, ∀ C : ℝ, ∃ p ∈ orderedTriangle 0 1,
      p ∈ Metric.ball ((1 / 2 : ℝ), (1 : ℝ)) δ ∧ C < stripeJointDensity p := by
  intro δ hδ C
  let m := ∫ t, stripeWeight localBump t
  let q := remoteBump.normed volume (7 / 8)
  have hm : 0 < m := stripe_normalizer_pos
  have hq : 0 < q := by
    have hcenter : remoteBump (7 / 8) = 1 :=
      remoteBump.one_of_mem_closedBall (Metric.mem_closedBall_self remoteBump.rIn_pos.le)
    dsimp only [q]
    rw [remoteBump.normed_def, hcenter]
    exact div_pos one_pos remoteBump.integral_pos
  let κ := (2 / 3 : ℝ) * q / m
  have hκ : 0 < κ := div_pos (mul_pos (by norm_num) hq) hm
  let p (d : ℝ) : ℝ × ℝ := (1 / 2 + d, 1 - (7 / 8) * d ^ 3)
  have hp : Continuous p := (continuous_const.add continuous_id).prodMk
    (continuous_const.sub (continuous_const.mul (continuous_id.pow 3)))
  have hnear : ∀ᶠ d : ℝ in 𝓝[>] 0, p d ∈ Metric.ball ((1 / 2 : ℝ), (1 : ℝ)) δ := by
    have hzero : p 0 = ((1 / 2 : ℝ), (1 : ℝ)) := by norm_num [p]
    have ht : Tendsto p (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ), (1 : ℝ))) := by
      rw [← hzero]
      exact hp.continuousAt.continuousWithinAt
    exact ht.eventually (Metric.ball_mem_nhds _ hδ)
  have hlarge : ∀ᶠ d : ℝ in 𝓝[>] 0, C < κ / d := by
    have ht : Tendsto (fun d : ℝ => κ / d) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv, mul_comm κ] using
        (tendsto_inv_nhdsGT_zero.atTop_mul_const hκ)
    exact ht.eventually_gt_atTop C
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 16 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨d, hnear, hlarge, hsmall, hd⟩ :=
    (hnear.and (hlarge.and (hsmall.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))))).exists
  have hd₀ : 0 < d := hd
  have hd₁ : d ≤ 1 := by linarith
  have hd₃ : d ^ 3 ≤ d := by
    calc
      d ^ 3 = d * d ^ 2 := by ring
      _ ≤ d * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀.le hd₁ _) hd₀.le
      _ = d := by ring
  have hpair : p d ∈ triangle := by
    refine ⟨by dsimp [p]; linarith, ?_, ?_⟩
    · dsimp [p]
      linarith
    · dsimp [p]
      exact sub_lt_self _ (mul_pos (by norm_num) (pow_pos hd₀ 3))
  have habs : |(p d).1 - 1 / 2| = d := by
    rw [show (p d).1 - 1 / 2 = d by dsimp [p]; ring, abs_of_pos hd₀]
  have hlocal : localBump (p d).1 = 1 := by
    apply localBump.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, Real.dist_eq, habs] using hsmall.le
  have hratio : (1 - (p d).2) / d ^ 3 = 7 / 8 := by
    apply (div_eq_iff (pow_ne_zero _ hd₀.ne')).mpr
    dsimp [p]
    ring
  have hstripe : stripeJointDensity (p d) = 2 / 3 + (d ^ (-(9 / 10) : ℝ)) * (κ / d ^ 3) := by
    unfold stripeJointDensity stripeDensity affineFiberDensity stripeWeight
    simp only [habs, hratio, hlocal, κ, q, m, stripeWeight]
    ring
  have hone : 1 ≤ d ^ (-(9 / 10) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd₀ hd₁ (by norm_num)
  refine ⟨p d, orderedTriangle_eq_stripe.symm ▸ hpair, hnear, hlarge.trans_le ?_⟩
  calc
    κ / d ≤ κ / d ^ 3 := div_le_div_of_nonneg_left hκ.le (pow_pos hd₀ 3) hd₃
    _ ≤ (d ^ (-(9 / 10) : ℝ)) * (κ / d ^ 3) :=
      le_mul_of_one_le_left (div_nonneg hκ.le (pow_nonneg hd₀.le _)) hone
    _ ≤ stripeJointDensity (p d) := by rw [hstripe]; linarith

#print axioms stripeJointDensity_law
#print axioms stripeJointDensity_regular
#print axioms stripeJointDensity_boundary

end GW.LEANFULLB
