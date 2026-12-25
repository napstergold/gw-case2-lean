import GW.LEANFULLA.ProfileGapIBP
import GW.LEANFULLA.ProfileLayerSections
import GW.LEANFULLA.ProfileCoverageAE

/-! The squared-slope identity for the Brownian likelihood ratio. -/

open Filter Function MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace GW.LEANFULLA

open private profile_tilt_bdd_on profile_bdd_on from GW.LEANFULLA.ProfileSlopeThresholds
open private profileRightDerivative antitone_profileRightDerivative
  profileRightDerivative_eq_deriv from GW.LEANFULLA.ProfileGapIBP

private theorem profile_split_moment_intervalIntegrable {A : Set ℝ} (hA : 0 ∈ A)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hc : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop) (a b : ℝ) :
    IntervalIntegrable (fun v => v*(profileSplit A f v-profileSplit univ f v)) volume a b := by
  let P := profileTiltedMinimum A f
  let F := profileTiltedMinimum univ f
  have hP := profile_tiltedMinimum_concave ⟨0,hA⟩ (profile_tilt_bdd_on hf hc A)
  have hF := profile_tiltedMinimum_concave univ_nonempty (profile_tilt_bdd_on hf hc univ)
  have hi : IntervalIntegrable (fun z => profileRightDerivative F z-profileRightDerivative P z) volume a b :=
    (antitone_profileRightDerivative hF).intervalIntegrable.sub
      (antitone_profileRightDerivative hP).intervalIntegrable
  apply (hi.continuousOn_mul continuous_id.continuousOn).congr
  apply ae_restrict_le
  filter_upwards [ae_differentiable_profile_tiltedMinimum hA hf hc,
    ae_differentiable_profile_tiltedMinimum (mem_univ 0) hf hc] with v hdP hdF
  change v*(profileRightDerivative F v-profileRightDerivative P v) = v*(-deriv P v- -deriv F v)
  rw [profileRightDerivative_eq_deriv hdP,profileRightDerivative_eq_deriv hdF]
  ring

private theorem profile_split_tail_agreement {f : ℝ → ℝ} (hf : Continuous f)
    (hc : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop) :
    ∀ᶠ K : ℝ in atTop, ∀ᵐ v ∂(volume : Measure ℝ),
      (K ≤ v → profileSplit (Ici 0) f v = profileSplit univ f v) ∧
      (v ≤ -K → profileSplit (Iic 0) f v = profileSplit univ f v) := by
  have hB : BddBelow (range f) := by
    simpa only [image_univ] using profile_bdd_on hf hc univ
  have h0L : (0:ℝ) ∈ Iic 0 := mem_Iic.mpr le_rfl
  have h0R : (0:ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  filter_upwards [profile_end_tilt_strict hB one_pos] with K hK
  filter_upwards [ae_differentiable_profile_tiltedMinimum (mem_univ 0) hf hc,
    ae_differentiable_profile_tiltedMinimum h0R hf hc,
    ae_differentiable_profile_tiltedMinimum h0L hf hc] with v hdF hdR hdL
  let t := profileSplit univ f v
  obtain ⟨_,ht⟩ := profile_split_minimizes convex_univ isClosed_univ (mem_univ 0) hf hc hdF
  refine ⟨fun hR => ?_,fun hL => ?_⟩
  · have hsign := hK.1 v hR
    simp only [one_mul] at hsign
    have htR : t ∈ Ici 0 := by
      by_contra hn
      have he : t ∈ Iic 0 := mem_Iic.mpr (le_of_not_ge hn)
      have hl := csInf_le (profile_tilt_bdd_on hf hc (Iic 0) v)
        (mem_image_of_mem (fun x => f x-v*x) he)
      exact not_lt_of_ge ((ht 1 (mem_univ _)).trans' hl) hsign
    exact (profile_split_eq_of_min (convex_Ici _) hf hc htR (fun x _ => ht x (mem_univ _)) hdR).symm
  · have hsign := hK.2 v hL
    simp only [one_mul] at hsign
    have htL : t ∈ Iic 0 := by
      by_contra hn
      have he : t ∈ Ici 0 := mem_Ici.mpr (le_of_not_ge hn)
      have hl := csInf_le (profile_tilt_bdd_on hf hc (Ici 0) v)
        (mem_image_of_mem (fun x => f x-v*x) he)
      exact not_lt_of_ge ((ht (-1) (mem_univ _)).trans' hl) hsign
    exact (profile_split_eq_of_min (convex_Iic _) hf hc htL (fun x _ => ht x (mem_univ _)) hdL).symm

set_option maxHeartbeats 900000 in
/-- Layer cake identifies the full-line minimum gap with the difference
of the squared slopes for any continuous path with coercive tilts. -/
theorem profile_whole_gap_eq_squared_slopes {f : ℝ → ℝ} (hf : Continuous f)
    (hc : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop) :
    2 * (∫ v, profileWholeGap f 1 v) = profileFunctional f := by
  have hB : BddBelow (range f) := by simpa only [image_univ] using profile_bdd_on hf hc univ
  obtain ⟨hS,hT⟩ := measurable_profile_slopes hB
  let S := leftSlope (greatestConvexMinorant univ f)
  let T := clippedSlope f
  obtain ⟨K,hK,hMoment,htail⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((profile_whole_gap_integral_eq_split_moments hf hc).and (profile_split_tail_agreement hf hc))).exists
  let P (v : ℝ) := v*(profileSplit (Ici 0) f v-profileSplit univ f v)
  let N (v : ℝ) := v*(profileSplit (Iic 0) f v-profileSplit univ f v)
  let p := (Ioc 0 K).indicator (fun v => 2*P v)
  let n₀ := (Ioc (-K) 0).indicator (fun v => 2*N v)
  let n (v : ℝ) := n₀ (-v)
  have hiP := profile_split_moment_intervalIntegrable (mem_Ici.mpr (le_refl (0:ℝ))) hf hc 0 K
  have hiN := profile_split_moment_intervalIntegrable (mem_Iic.mpr (le_refl (0:ℝ))) hf hc (-K) 0
  have hnegMP : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg _
  have hinv := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hip : Integrable p volume := by
    dsimp only [p]
    rw [integrable_indicator_iff measurableSet_Ioc,← uIoc_of_le hK.le]
    exact hiP.def'.const_mul 2
  have hin₀ : Integrable n₀ volume := by
    dsimp only [n₀]
    rw [integrable_indicator_iff measurableSet_Ioc,← uIoc_of_le (neg_nonpos.mpr hK.le)]
    exact hiN.def'.const_mul 2
  have hin : Integrable n volume := (hnegMP.integrable_comp_emb hinv).2 hin₀
  let SP (x : ℝ) := max (S x) 0
  let TP (x : ℝ) := max (T x) 0
  let SN (x : ℝ) := max (-S x) 0
  let TN (x : ℝ) := max (-T x) 0
  have hPos : ∀ᵐ v ∂(volume : Measure ℝ),
      (Integrable (profileSquareLayer SP TP v) volume ∧ (∫ x, profileSquareLayer SP TP v x) = p v) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), profileSquareLayer TP SP v x = 0) := by
    filter_upwards [ae_differentiable_profile_tiltedMinimum (mem_univ 0) hf hc,
      ae_differentiable_profile_tiltedMinimum (mem_Ici.mpr (le_refl (0:ℝ))) hf hc,htail] with v hdF hdP ht
    by_cases hv : 0 < v
    · obtain ⟨hI,hIeq,hR⟩ := profile_positive_layer_section hf hc hv hdF hdP
      have he : p v = 2*v*(profileSplit (Ici 0) f v-profileSplit univ f v) := by
        by_cases hvK : v ≤ K
        · dsimp only [p]
          rw [indicator_of_mem (show v ∈ Ioc 0 K from ⟨hv,hvK⟩)]
          dsimp only [P]
          ring
        · dsimp only [p]
          rw [indicator_of_not_mem (show v ∉ Ioc 0 K from fun h => hvK h.2),
            ht.1 (le_of_not_ge hvK),sub_self,mul_zero]
      exact ⟨⟨hI,hIeq.trans he.symm⟩,hR⟩
    · rw [profileSquareLayer_eq_zero_of_nonpos (F := SP) (G := TP)
        (fun _ => le_max_right _ _) (le_of_not_gt hv),
        profileSquareLayer_eq_zero_of_nonpos (F := TP) (G := SP)
          (fun _ => le_max_right _ _) (le_of_not_gt hv)]
      have hp₀ : p v = 0 := indicator_of_not_mem (fun h => hv h.1) _
      simp [hp₀]
      exact integrable_zero ℝ ℝ volume
  have hNeg : ∀ᵐ v ∂(volume : Measure ℝ),
      (Integrable (profileSquareLayer SN TN v) volume ∧ (∫ x, profileSquareLayer SN TN v x) = n v) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), profileSquareLayer TN SN v x = 0) := by
    have hd : ∀ᵐ w ∂(volume : Measure ℝ), DifferentiableAt ℝ (profileTiltedMinimum univ f) w ∧
        DifferentiableAt ℝ (profileTiltedMinimum (Iic 0) f) w ∧
        (w ≤ -K → profileSplit (Iic 0) f w = profileSplit univ f w) :=
      (ae_differentiable_profile_tiltedMinimum (mem_univ 0) hf hc).and
        ((ae_differentiable_profile_tiltedMinimum (mem_Iic.mpr (le_refl (0:ℝ))) hf hc).and
          (htail.mono fun _ h => h.2))
    filter_upwards [hnegMP.quasiMeasurePreserving.tendsto_ae.eventually hd] with v ⟨hdF,hdP,ht⟩
    by_cases hv : 0 < v
    · obtain ⟨hI,hIeq,hR⟩ := profile_negative_layer_section hf hc hv hdF hdP
      have he : n v = 2*v*(profileSplit univ f (-v)-profileSplit (Iic 0) f (-v)) := by
        by_cases hvK : v < K
        · dsimp only [n,n₀]
          rw [indicator_of_mem (show -v ∈ Ioc (-K) 0 from ⟨neg_lt_neg hvK,neg_nonpos.mpr hv.le⟩)]
          dsimp only [N]
          ring
        · dsimp only [n,n₀]
          rw [indicator_of_not_mem (show -v ∉ Ioc (-K) 0 from fun h => hvK (neg_lt_neg_iff.mp h.1)),
            ht (neg_le_neg (le_of_not_gt hvK)),sub_self,mul_zero]
      exact ⟨⟨hI,hIeq.trans he.symm⟩,hR⟩
    · rw [profileSquareLayer_eq_zero_of_nonpos (F := SN) (G := TN)
        (fun _ => le_max_right _ _) (le_of_not_gt hv),
        profileSquareLayer_eq_zero_of_nonpos (F := TN) (G := SN)
          (fun _ => le_max_right _ _) (le_of_not_gt hv)]
      have hn₀ : n v = 0 := by
        by_cases h : -v ∈ Ioc (-K) 0
        · dsimp only [n,n₀]
          rw [indicator_of_mem h,le_antisymm h.2 (neg_nonneg.mpr (le_of_not_gt hv))]
          simp [N]
        · exact indicator_of_not_mem h _
      simp [hn₀]
      exact integrable_zero ℝ ℝ volume
  obtain ⟨hIP,hEP⟩ := integral_profile_square_difference (hS.max measurable_const)
    (hT.max measurable_const) (fun _ => le_max_right _ _) hip
    (hPos.mono fun _ h => h.1) (hPos.mono fun _ h => h.2)
  obtain ⟨hIN,hEN⟩ := integral_profile_square_difference (hS.neg.max measurable_const)
    (hT.neg.max measurable_const) (fun _ => le_max_right _ _) hin
    (hNeg.mono fun _ h => h.1) (hNeg.mono fun _ h => h.2)
  have hsquares (x : ℝ) :
      (S x)^2-(T x)^2 = ((SP x)^2-(TP x)^2) + ((SN x)^2-(TN x)^2) := by
    have h (sq : ℝ) : (max sq 0)^2+(max (-sq) 0)^2 = sq^2 := by
      rcases le_total sq 0 with hs | hs
      · rw [max_eq_right hs,max_eq_left (neg_nonneg.mpr hs)]
        ring
      · rw [max_eq_left hs,max_eq_right (neg_nonpos.mpr hs)]
        ring
    dsimp only [SP,TP,SN,TN]
    linarith only [h (S x),h (T x)]
  have heP : (∫ x, p x) = 2*(∫ v in (0:ℝ)..K, P v) := by
    dsimp only [p]
    rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le hK.le,integral_const_mul]
  have heN : (∫ x, n x) = 2*(∫ v in -K..0, N v) := by
    change (∫ x, n₀ (-x)) = _
    rw [hnegMP.integral_comp hinv n₀]
    dsimp only [n₀]
    rw [integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (neg_nonpos.mpr hK.le),integral_const_mul]
  change 2 * (∫ v, profileWholeGap f 1 v) = ∫ x, (S x)^2-(T x)^2
  simp only [hsquares]
  rw [integral_add hIP hIN,hEP,hEN,heP,heN,hMoment]
  ring

theorem ae_standard_brownian_gap_eq_profile :
    standardBrownianGapIntegral =ᵐ[(LEANI1.brownianProbability : Measure LEANI1.BrownianPair)]
      brownianProfile := by
  filter_upwards [ae_profile_brownian_coercive (c := 4) (by norm_num)] with ω hω
  let f := profileScaledBrownianPath 1 ω
  have hEq (x : ℝ) : profileBrownianScore 4 ω x = 2*f x := by
    simp only [profileBrownianScore,LEANG5.oracleScore,f,profileScaledBrownianPath,sub_zero,
      Real.sqrt_one,inv_one,one_mul]
    rw [show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_mul_self_eq] ]
    ring
  have hfc : Continuous f := by
    have he : f = fun x => (1/2:ℝ)*profileBrownianScore 4 ω x := funext fun x => by rw [hEq]; ring
    rw [he]
    exact continuous_const.mul hω.1
  have hc (v : ℝ) : Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop := by
    have h := Tendsto.const_mul_atTop (show (0:ℝ) < 1/2 by norm_num) (hω.2 (v/2))
    convert h using 1
    funext x
    rw [hEq]
    ring
  change 2 * (∫ v, profileWholeGap f 1 v) = profileFunctional
    (fun x => LEANBM.twoSided LEANH3.continuousDyadic x ω + x^2)
  have he : f = fun x => LEANBM.twoSided LEANH3.continuousDyadic x ω + x^2 := by
    funext x
    simp only [f,profileScaledBrownianPath,Real.sqrt_one,inv_one,one_mul]
  rw [← he]
  exact profile_whole_gap_eq_squared_slopes hfc hc

theorem mixed_profile_limit : MixedProfileLimit :=
  mixed_profile_limit_of_brownian_gap_identity ae_standard_brownian_gap_eq_profile

#print axioms profile_whole_gap_eq_squared_slopes
#print axioms ae_standard_brownian_gap_eq_profile
#print axioms mixed_profile_limit

end GW.LEANFULLA
