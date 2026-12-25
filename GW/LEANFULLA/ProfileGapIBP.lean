import GW.LEANFULLA.ProfileSlopeThresholds
import GW.LEANFULLA.ProfileBrownianBands
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Integration by parts for one sign of the level gap. -/

open Filter Function MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace GW.LEANFULLA

private def profileRightDerivative (f : ℝ → ℝ) (v : ℝ) := -derivWithin (-f) (Ioi v) v

private theorem hasDerivWithinAt_profileRightDerivative {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ univ f) (v : ℝ) :
    HasDerivWithinAt f (profileRightDerivative f v) (Ioi v) v := by
  simpa only [Pi.neg_apply,neg_neg,profileRightDerivative] using
    (hf.neg.hasDerivWithinAt_rightDeriv_of_mem_interior
      (show v ∈ interior (univ : Set ℝ) by simp)).neg

private theorem antitone_profileRightDerivative {f : ℝ → ℝ} (hf : ConcaveOn ℝ univ f) :
    Antitone (profileRightDerivative f) := by
  intro s t hst
  exact neg_le_neg (hf.neg.monotoneOn_rightDeriv (by simp) (by simp) hst)

private theorem profileRightDerivative_eq_deriv {f : ℝ → ℝ} {v : ℝ}
    (hd : DifferentiableAt ℝ f v) : profileRightDerivative f v = deriv f v := by
  have h : HasDerivWithinAt (-f) (-deriv f v) (Ioi v) v := hd.hasDerivAt.neg.hasDerivWithinAt
  rw [profileRightDerivative,h.derivWithin (uniqueDiffWithinAt_Ioi v),neg_neg]

/-- On either sign band, the derivative of the difference of the tilted
minimum values is the free split minus the pinned split. -/
theorem integral_profile_gap_eq_split_moment {A : Set ℝ} (hA : 0 ∈ A)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop) (l u : ℝ) :
    let G (v : ℝ) := profileTiltedMinimum A f v - profileTiltedMinimum univ f v
    (∫ v in l..u, G v) = u*G u-l*G l +
      ∫ v in l..u, v*(profileSplit A f v-profileSplit univ f v) := by
  intro G
  let P := profileTiltedMinimum A f
  let F := profileTiltedMinimum univ f
  have hb (D : Set ℝ) (v : ℝ) : BddBelow ((fun x => f x-v*x) '' D) := by
    let g (x : ℝ) := f x-v*x
    have hg : Continuous g := hf.sub (by fun_prop)
    refine ⟨g (LEANINT.wholeMin g),?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact LEANINT.wholeMin_optimal hg (hcoer v) x
  have hP : ConcaveOn ℝ univ P := profile_tiltedMinimum_concave ⟨0,hA⟩ (hb A)
  have hF : ConcaveOn ℝ univ F := profile_tiltedMinimum_concave univ_nonempty (hb univ)
  have hPc : Continuous P := continuous_iff_continuousOn_univ.mpr (hP.continuousOn isOpen_univ)
  have hFc : Continuous F := continuous_iff_continuousOn_univ.mpr (hF.continuousOn isOpen_univ)
  let W (v : ℝ) := profileRightDerivative P v - profileRightDerivative F v
  have hW (v : ℝ) : HasDerivWithinAt G (W v) (Ioi v) v :=
    (hasDerivWithinAt_profileRightDerivative hP v).sub
      (hasDerivWithinAt_profileRightDerivative hF v)
  have hi : IntervalIntegrable W volume l u :=
    (antitone_profileRightDerivative hP).intervalIntegrable.sub
      (antitone_profileRightDerivative hF).intervalIntegrable
  have hGc : Continuous G := hPc.sub hFc
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := fun v => v) (u' := fun _ => 1) (v := G) (v' := W)
    (a := l) (b := u) continuous_id.continuousOn hGc.continuousOn
    (fun x _ => (hasDerivAt_id x).hasDerivWithinAt) (fun x _ => hW x)
    (intervalIntegrable_const) hi
  have he : (∫ v in l..u, v*W v) =
      -(∫ v in l..u, v*(profileSplit A f v-profileSplit univ f v)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_differentiable_profile_tiltedMinimum hA hf hcoer,
      ae_differentiable_profile_tiltedMinimum (mem_univ 0) hf hcoer] with v hdP hdF _
    change v*(profileRightDerivative P v-profileRightDerivative F v) =
      -(v*(-deriv P v- -deriv F v))
    rw [profileRightDerivative_eq_deriv hdP,profileRightDerivative_eq_deriv hdF]
    ring
  simp only [one_mul] at h
  rw [he] at h
  linarith only [h]

/-- The whole-line integral splits at zero. For large bands the outer
boundary terms vanish, and the factor of the level kills the term at zero. -/
theorem profile_whole_gap_integral_eq_split_moments {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop) :
    ∀ᶠ K : ℝ in atTop,
      (∫ v, profileWholeGap f 1 v) =
        (∫ v in -K..0, v*(profileSplit (Iic 0) f v-profileSplit univ f v)) +
        (∫ v in (0:ℝ)..K, v*(profileSplit (Ici 0) f v-profileSplit univ f v)) := by
  have hb (v : ℝ) : BddBelow (range fun x => f x-v*x) := by
    let g (x : ℝ) := f x-v*x
    have hg : Continuous g := hf.sub (by fun_prop)
    refine ⟨g (LEANINT.wholeMin g),?_⟩
    rintro _ ⟨x,rfl⟩
    exact LEANINT.wholeMin_optimal hg (hcoer v) x
  have hfB : BddBelow (range f) := by simpa only [zero_mul,sub_zero] using hb 0
  have hb' (v : ℝ) : BddBelow (range fun x => f x-v*(1*x)) := by
    simpa only [one_mul] using hb v
  obtain ⟨K₀,hK₀⟩ := (eventually_profile_whole_gap_support hfB one_pos hb').exists
  let G := profileWholeGap f 1
  let L (v : ℝ) := profileTiltedMinimum (Iic 0) f v-profileTiltedMinimum univ f v
  let U (v : ℝ) := profileTiltedMinimum (Ici 0) f v-profileTiltedMinimum univ f v
  have hLc : Continuous L := by
    have hconc (A : Set ℝ) (h0 : 0 ∈ A) : Continuous (profileTiltedMinimum A f) :=
      continuous_iff_continuousOn_univ.mpr ((profile_tiltedMinimum_concave ⟨0,h0⟩
        (fun v => (hb v).mono (image_subset_range _ _))).continuousOn isOpen_univ)
    exact (hconc _ (mem_Iic.mpr le_rfl)).sub (hconc _ (mem_univ _))
  have hUc : Continuous U := by
    have hconc (A : Set ℝ) (h0 : 0 ∈ A) : Continuous (profileTiltedMinimum A f) :=
      continuous_iff_continuousOn_univ.mpr ((profile_tiltedMinimum_concave ⟨0,h0⟩
        (fun v => (hb v).mono (image_subset_range _ _))).continuousOn isOpen_univ)
    exact (hconc _ (mem_Ici.mpr le_rfl)).sub (hconc _ (mem_univ _))
  filter_upwards [eventually_gt_atTop (max 0 K₀)] with K hK
  have hpos := (le_max_left 0 K₀).trans_lt hK
  have hlarge := (le_max_right 0 K₀).trans_lt hK
  have hLK : L (-K) = G (-K) := by
    simp only [L,G,profileWholeGap,profileHalfLine,one_mul,if_pos (neg_lt_zero.mpr hpos),
      profileTiltedMinimum]
  have hUK : U K = G K := by
    simp only [U,G,profileWholeGap,profileHalfLine,one_mul,if_neg (not_lt_of_ge hpos.le),
      profileTiltedMinimum]
  have hZL : G (-K) = 0 := by
    by_contra h
    exact not_lt_of_ge (neg_le_neg hlarge.le) (hK₀ (mem_support.mpr h)).1
  have hZU : G K = 0 := by
    by_contra h
    exact not_le_of_gt hlarge (hK₀ (mem_support.mpr h)).2
  have hsup : support G ⊆ Ioc (-K) K :=
    hK₀.trans (Ioc_subset_Ioc (neg_le_neg hlarge.le) hlarge.le)
  have hln : -(K:ℝ) ≤ 0 := neg_nonpos.mpr hpos.le
  have haeL : L =ᵐ[volume.restrict (uIoc (-K) 0)] G := by
    rw [uIoc_of_le hln,EventuallyEq,ae_restrict_iff' measurableSet_Ioc]
    have hn : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ 0 := by
      rw [ae_iff]
      simpa only [not_ne_iff,← mem_singleton_iff] using
        (measure_singleton (μ := (volume : Measure ℝ)) (0:ℝ))
    filter_upwards [hn] with v hne hv
    simp only [L,G,profileWholeGap,profileHalfLine,one_mul,profileTiltedMinimum,
      if_pos (lt_of_le_of_ne hv.2 hne)]
  have haeU : U =ᵐ[volume.restrict (uIoc 0 K)] G := by
    rw [uIoc_of_le hpos.le,EventuallyEq,ae_restrict_iff' measurableSet_Ioc]
    apply ae_of_all
    intro v hv
    simp only [U,G,profileWholeGap,profileHalfLine,one_mul,profileTiltedMinimum,
      if_neg (not_lt_of_ge hv.1.le)]
  have hneg := integral_profile_gap_eq_split_moment (mem_Iic.mpr (le_refl (0:ℝ))) hf hcoer (-K) 0
  have hright := integral_profile_gap_eq_split_moment (mem_Ici.mpr (le_refl (0:ℝ))) hf hcoer 0 K
  change (∫ v in -K..0, L v) = _ at hneg
  change (∫ v in (0:ℝ)..K, U v) = _ at hright
  have hL₀ : L (-K) = 0 := hLK.trans hZL
  have hU₀ : U K = 0 := hUK.trans hZU
  change (∫ v in -K..0, L v) = 0 * L 0 - (-K)*L (-K) + _ at hneg
  change (∫ v in (0:ℝ)..K, U v) = K*U K - 0*U 0 + _ at hright
  simp only [hL₀,hU₀,mul_zero,zero_mul,sub_self,zero_add] at hneg hright
  change (∫ v, G v) = _
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsup,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hLc.continuousOn.intervalIntegrable.congr haeL)
      (hUc.continuousOn.intervalIntegrable.congr haeU),
    ← intervalIntegral.integral_congr_ae_restrict haeL,← intervalIntegral.integral_congr_ae_restrict haeU,
    hneg,hright]

#print axioms profile_whole_gap_integral_eq_split_moments
#print axioms integral_profile_gap_eq_split_moment

end GW.LEANFULLA
