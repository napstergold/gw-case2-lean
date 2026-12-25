import GW.LEANFULLB.FixedTruthConditionalMean
import GW.LEANFULLB.FixedTruthConditionalSigns

/-! Both nonzero score signs have positive probability after conditioning
on a coordinate in the preceding-jump window. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal ProbabilityTheory Topology

namespace GW.LEANFULLB

open LEANMIX (Design)
open LEANFULLA (cellLaw)
open LEANQR (symmetricRow)
open LEANG1 (orderedTriangle)
open private partnerSide partnerGap retainedPartners measurableSet_partnerSide
  measurableSet_retainedPartners symmetricRow_integrableOn symmetricRow_nonneg_on_side
  partnerSide_mass retainedPartners_loss from GW.LEANFULLB.FixedTruthConditionalMean
open private orderedPair_mem from GW.LEANFULLA.VisitDensity
open private isCompact_closedTriangle from GW.LEANFULLA.Marginals
open private precedingWindowWidth_le_cutoff from GW.LEANFULLB.FixedTruthRecordedBudgets

noncomputable section

private def gapWeightedPair (J : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  J p*(p.2-p.1)

private theorem continuousOn_gapWeightedPair {J : ℝ × ℝ → ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1)) :
    ContinuousOn (gapWeightedPair J) (closedTriangle 0 1) :=
  hJ.mul (continuous_snd.sub continuous_fst).continuousOn

private theorem gapWeightedPair_nonneg {J : ℝ × ℝ → ℝ}
    (hJ : ∀ p ∈ closedTriangle 0 1, 0 ≤ J p) (p : ℝ × ℝ)
    (hp : p ∈ closedTriangle 0 1) : 0 ≤ gapWeightedPair J p :=
  mul_nonneg (hJ p hp) (sub_nonneg.mpr hp.2.2)

private theorem gapWeightedPair_on_side (J : ℝ × ℝ → ℝ) {upper : Bool}
    {x v : ℝ} (hv : v ∈ partnerSide upper x) :
    0 < partnerGap upper x v ∧
      symmetricRow (gapWeightedPair J) x v = symmetricRow J x v * partnerGap upper x v := by
  cases upper
  · change v ∈ Ioo x 1 at hv
    exact ⟨sub_pos.mpr hv.1, by simp [symmetricRow, gapWeightedPair, partnerGap,
      min_eq_left hv.1.le, max_eq_right hv.1.le]⟩
  · change v ∈ Ioo 0 x at hv
    exact ⟨sub_pos.mpr hv.2, by simp [symmetricRow, gapWeightedPair, partnerGap,
      min_eq_right hv.2.le, max_eq_left hv.2.le]⟩

private def signTail (s₀ s₁ : ℝ → ℝ) (positive : Bool) (x : ℝ) : ℝ :=
  if positive then s₀ x*x else s₁ x*(1-x)

private def fullSignMass (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ) (positive : Bool) (x : ℝ) : ℝ :=
  signTail s₀ s₁ positive x + ∫ v in partnerSide positive x, symmetricRow (gapWeightedPair J) x v

private def retainedSignMass (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ)
    (positive : Bool) (x D : ℝ) : ℝ :=
  signTail s₀ s₁ positive x +
    ∫ v in retainedPartners positive x D, symmetricRow (gapWeightedPair J) x v

private theorem continuousOn_fullSignMass {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) (positive : Bool) :
    ContinuousOn (fullSignMass s₀ s₁ J positive) (Icc 0 1) := by
  have hc := LEANFULLA.adjacent_rowMass_continuousOn
    (continuousOn_gapWeightedPair hμ.2.2.2.2.2.1.continuousOn)
  cases positive
  · refine ((hμ.2.2.1.continuousOn.mul ((show Continuous (fun _ : ℝ => (1 : ℝ)) from continuous_const).sub continuous_id).continuousOn).add
      hc.1).congr (fun x hx => ?_)
    simp only [fullSignMass, signTail, partnerSide_mass hx, Bool.false_eq_true, if_false, id_eq]
  · refine ((hμ.2.1.continuousOn.mul continuous_id.continuousOn).add hc.2).congr (fun x hx => ?_)
    simp only [fullSignMass, signTail, partnerSide_mass hx, if_true, id_eq]

private theorem signTail_nonneg {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {x : ℝ} (hx : x ∈ Icc 0 1) (positive : Bool) :
    0 ≤ signTail s₀ s₁ positive x := by
  cases positive
  · exact mul_nonneg (hμ.2.2.2.2.1 x hx) (sub_nonneg.mpr hx.2)
  · exact mul_nonneg (hμ.2.2.2.1 x hx) hx.1

private theorem fullSignMass_pos {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (htail : 0 < s₀ y+s₁ y) (positive : Bool) : 0 < fullSignMass s₀ s₁ J positive y := by
  have hyc := Ioo_subset_Icc_self hy
  have hJ := hμ.2.2.2.2.2.1.continuousOn
  have hJ₀ := hμ.2.2.2.2.2.2.1
  have hbal := (LEANFULLA.mixed_visit_density μ hμ.2.2.2.2.2.2.2.1 hμ.2.2.2.2.2.2.2.2.1
    hμ.2.2.2.2.2.2.2.2.2.1 hμ.2.1.continuousOn hμ.2.2.1.continuousOn hJ
    hμ.2.2.2.1 hμ.2.2.2.2.1 hJ₀).1 hyc
  change s₀ y + LEANANC.lowerMass (symmetricRow J) y =
    s₁ y + LEANANC.upperMass (symmetricRow J) y at hbal
  have hnn (b : Bool) : 0 ≤ ∫ v in partnerSide b y, symmetricRow J y v :=
    setIntegral_nonneg (measurableSet_partnerSide b y) fun _ hv =>
      symmetricRow_nonneg_on_side hJ₀ hyc hv
  have hl := hnn true
  have hu := hnn false
  rw [partnerSide_mass hyc true, if_pos rfl] at hl
  rw [partnerSide_mass hyc false, if_neg Bool.false_ne_true] at hu
  have hfull : 0 < (if positive then s₀ y else s₁ y) +
      ∫ v in partnerSide positive y, symmetricRow J y v := by
    rcases lt_or_ge 0 (s₀ y) with hp | hp
    · have h := add_pos_of_pos_of_nonneg hp hl
      cases positive <;> simpa [partnerSide_mass hyc, ← hbal] using h
    · have h := add_pos_of_pos_of_nonneg (show 0 < s₁ y by linarith) hu
      cases positive <;> simpa [partnerSide_mass hyc, hbal] using h
  let S := partnerSide positive y
  let f := symmetricRow J y
  let g := symmetricRow (gapWeightedPair J) y
  have hg₀ : 0 ≤ᵐ[volume.restrict S] g :=
    (ae_restrict_mem (measurableSet_partnerSide positive y)).mono fun _ hv =>
      symmetricRow_nonneg_on_side (gapWeightedPair_nonneg hJ₀) hyc hv
  have hgi : IntegrableOn g S := symmetricRow_integrableOn (continuousOn_gapWeightedPair hJ) hyc positive
  have htn := signTail_nonneg hμ hyc positive
  by_contra! hnot
  have hg : (∫ v in S, g v) = 0 := le_antisymm (by
    change signTail s₀ s₁ positive y + (∫ v in S, g v) ≤ 0 at hnot
    linarith) (integral_nonneg_of_ae hg₀)
  have hz : f =ᵐ[volume.restrict S] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hg₀ hgi).mp hg,
      ae_restrict_mem (measurableSet_partnerSide positive y)] with v hv hvS
    obtain ⟨hpos, heq⟩ := gapWeightedPair_on_side J hvS
    change g v = 0 at hv
    have hprod : f v * partnerGap positive y v = 0 := heq.symm.trans hv
    exact (mul_eq_zero.mp hprod).resolve_right hpos.ne'
  have hz' : (∫ v in S, f v) = 0 := by
    simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hz
  change 0 < (if positive then s₀ y else s₁ y) + (∫ v in S, f v) at hfull
  rw [hz', add_zero] at hfull
  have htailpos : 0 < signTail s₀ s₁ positive y := by
    cases positive
    · exact mul_pos hfull (sub_pos.mpr hy.2)
    · exact mul_pos hfull hy.1
  exact (not_lt_of_ge hnot) (add_pos_of_pos_of_nonneg htailpos (integral_nonneg_of_ae hg₀))

private theorem retainedSignMass_loss {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {x D K : ℝ} (hx : x ∈ Icc 0 1) (hD : 0 ≤ D)
    (hK : 0 ≤ K) (hJ : ∀ p ∈ closedTriangle 0 1, J p ≤ K) (positive : Bool) :
    fullSignMass s₀ s₁ J positive x - retainedSignMass s₀ s₁ J positive x D ≤ K*D^2 := by
  have hc := continuousOn_gapWeightedPair hμ.2.2.2.2.2.1.continuousOn
  have hnm := gapWeightedPair_nonneg hμ.2.2.2.2.2.2.1
  have hl := (retainedPartners_loss positive hD (mul_nonneg hK hD)
    (symmetricRow_integrableOn hc hx positive)
    (fun _ hv => symmetricRow_nonneg_on_side hnm hx hv) (by
      intro v hv hg
      obtain ⟨hg₀, heq⟩ := gapWeightedPair_on_side J hv
      rw [heq]
      refine mul_le_mul ?_ hg hg₀.le hK
      have hv' : v ∈ Icc 0 1 := by
        cases positive
        · exact ⟨hx.1.trans hv.1.le,hv.2.le⟩
        · exact ⟨hv.1.le,hv.2.le.trans hx.2⟩
      exact hJ _ (orderedPair_mem hx hv'))).2
  simpa only [fullSignMass, retainedSignMass, add_sub_add_left_eq_sub, pow_two, ← mul_assoc] using hl

private theorem middle_density_slice (J : ℝ × ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1)
    (upper : Bool) (v : ℝ) :
    fixedTruthMiddleDensity J (if upper then (v,x) else (x,v)) =
      (partnerSide upper x).indicator
        (fun v => ENNReal.ofReal (symmetricRow (gapWeightedPair J) x v)) v := by
  cases upper
  · have hT : (x,v) ∈ orderedTriangle (0 : ℝ) 1 ↔ v ∈ Ioo x 1 :=
      ⟨fun h => ⟨h.2.2,h.2.1.2⟩, fun h => ⟨hx,⟨hx.1.trans h.1,h.2⟩,h.1⟩⟩
    by_cases hv : v ∈ Ioo x 1
    · simp [fixedTruthMiddleDensity, hT, hv, partnerSide, symmetricRow, gapWeightedPair,
        min_eq_left hv.1.le, max_eq_right hv.1.le]
    · simp [fixedTruthMiddleDensity, hT, hv, partnerSide]
  · have hT : (v,x) ∈ orderedTriangle (0 : ℝ) 1 ↔ v ∈ Ioo 0 x :=
      ⟨fun h => ⟨h.1.1,h.2.2⟩, fun h => ⟨⟨h.1,h.2.trans hx.2⟩,hx,h.2⟩⟩
    by_cases hv : v ∈ Ioo 0 x
    · simp [fixedTruthMiddleDensity, hT, hv, partnerSide, symmetricRow, gapWeightedPair,
        min_eq_right hv.2.le, max_eq_left hv.2.le]
    · simp [fixedTruthMiddleDensity, hT, hv, partnerSide]

private theorem weighted_slice_integral {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {x : ℝ} (hx : x ∈ Icc 0 1)
    {upper : Bool} {S : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ partnerSide upper x) :
    (∫⁻ v, S.indicator (fun v => ENNReal.ofReal (symmetricRow (gapWeightedPair J) x v)) v) =
      ENNReal.ofReal (∫ v in S, symmetricRow (gapWeightedPair J) x v) := by
  rw [lintegral_indicator hS, ofReal_integral_eq_lintegral_ofReal]
  · exact (symmetricRow_integrableOn (continuousOn_gapWeightedPair hμ.2.2.2.2.2.1.continuousOn)
      hx upper).mono_set hsub
  · exact (ae_restrict_mem hS).mono fun _ hv =>
      symmetricRow_nonneg_on_side (gapWeightedPair_nonneg hμ.2.2.2.2.2.2.1) hx (hsub hv)

private theorem retained_middle_density {J : ℝ × ℝ → ℝ} {W : Set ℝ} {D x : ℝ}
    (hx : x ∈ Ioo 0 1) (hWD : ∀ v ∈ W, |v-x| ≤ D) (upper : Bool) (v : ℝ) :
    (if v ∉ W ∧ D < partnerGap upper x v then
        fixedTruthMiddleDensity J (if upper then (v,x) else (x,v)) else 0) =
      (retainedPartners upper x D).indicator
        (fun v => ENNReal.ofReal (symmetricRow (gapWeightedPair J) x v)) v := by
  have hv (hg : D < partnerGap upper x v) : v ∉ W := by
    intro hv
    have h := hWD v hv
    cases upper
    · exact (not_lt_of_ge ((le_abs_self (v-x)).trans h)) hg
    · exact (not_lt_of_ge ((neg_le_abs (v-x)).trans h)) (by
        simpa only [partnerGap, if_true, neg_sub] using hg)
  rw [middle_density_slice J hx upper]
  by_cases hD : D < partnerGap upper x v <;> by_cases hs : v ∈ partnerSide upper x <;>
    simp [retainedPartners, indicator_apply, hs, hD, hv]

private theorem sign_density_eq {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {W : Set ℝ} {D x : ℝ}
    (hx : x ∈ Ioo 0 1) (hWD : ∀ v ∈ W, |v-x| ≤ D) (positive : Bool) :
    fixedTruthSignDensity s₀ s₁ J W D positive x =
      ENNReal.ofReal (retainedSignMass s₀ s₁ J positive x D) := by
  have hxc := Ioo_subset_Icc_self hx
  have h := weighted_slice_integral hμ hxc (measurableSet_retainedPartners positive x D)
    (show retainedPartners positive x D ⊆ partnerSide positive x from inter_subset_left)
  have hn : 0 ≤ ∫ v in retainedPartners positive x D, symmetricRow (gapWeightedPair J) x v :=
    setIntegral_nonneg (measurableSet_retainedPartners positive x D) fun _ hv =>
      symmetricRow_nonneg_on_side (gapWeightedPair_nonneg hμ.2.2.2.2.2.2.1) hxc hv.1
  rw [retainedSignMass, ENNReal.ofReal_add (signTail_nonneg hμ hxc positive) hn, ← h]
  have hm := lintegral_congr (μ := volume) (retained_middle_density (J := J) hx hWD positive)
  cases positive <;> simp only [fixedTruthSignDensity, signTail, fixedTruthScoreTailDensity,
    indicator_of_mem hx, Bool.false_eq_true, if_false, if_true] <;> rw [← hm] <;> rfl

private theorem record_density_le_full_sign_sum {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {W : Set ℝ} {D x : ℝ}
    (hx : x ∈ W) (hxu : x ∈ Ioo 0 1) :
    fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1) x ≤
      ENNReal.ofReal (fullSignMass s₀ s₁ J true x) +
        ENNReal.ofReal (fullSignMass s₀ s₁ J false x) := by
  have hxc := Ioo_subset_Icc_self hxu
  have hw (b : Bool) := weighted_slice_integral hμ hxc (measurableSet_partnerSide b x) Subset.rfl
  have hi (b : Bool) : (∫⁻ v, fixedTruthMiddleDensity J (if b then (v,x) else (x,v)) *
      fixedTruthMiddleTest W D (fun _ => 1) b (if b then (v,x) else (x,v))) ≤
        ENNReal.ofReal (∫ v in partnerSide b x, symmetricRow (gapWeightedPair J) x v) := by
    rw [← hw b]
    simp_rw [← middle_density_slice J hxu b]
    apply lintegral_mono
    intro v
    refine mul_le_of_le_one_right (zero_le _) ?_
    unfold fixedTruthMiddleTest
    by_cases h : (if b then (if b then (v,x) else (x,v)).1 else
      (if b then (v,x) else (x,v)).2) ∈ W <;> simp [h]
  have hn (b : Bool) : 0 ≤ ∫ v in partnerSide b x, symmetricRow (gapWeightedPair J) x v :=
    setIntegral_nonneg (measurableSet_partnerSide b x) fun _ hv =>
      symmetricRow_nonneg_on_side (gapWeightedPair_nonneg hμ.2.2.2.2.2.2.1) hxc hv
  have hl := hi true
  have hr := hi false
  simp only [if_true] at hl
  simp only [Bool.false_eq_true, if_false] at hr
  rw [fullSignMass, fullSignMass, ENNReal.ofReal_add (signTail_nonneg hμ hxc true) (hn true),
    ENNReal.ofReal_add (signTail_nonneg hμ hxc false) (hn false),
    fixedTruthRecordDensity, indicator_of_mem hx]
  simp only [fixedTruthScoreTailDensity, indicator_of_mem hxu, signTail,
    Bool.false_eq_true, if_false, if_true, mul_one]
  exact (add_le_add_right (add_le_add (add_le_add_left hr _) hl) _).trans_eq (by simp only [add_assoc, add_left_comm, add_comm])

/-- Both sign probabilities stay uniformly positive under the actual
record law. Balance gives this even when one tail intensity vanishes. -/
theorem eventual_fixed_truth_conditional_sign_lower {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y+s₁ y) :
    letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
      rw [cellLaw, LEANFULLA.withDensity_eq_occupied,
        LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
    ∃ π : ℝ≥0∞, 0 < π ∧ ∀ᶠ n : ℕ in atTop,
      let W := Ioc (y-precedingWindowWidth n) y
      let D := precedingGapCutoff n
      let d := fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1)
      ∀ᵐ x ∂(volume.withDensity d), ∀ positive : Bool,
        π ≤ fixedTruthScoreKernel μ W D (.inl x) (fixedTruthScoreSignSet positive) := by
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, LEANFULLA.withDensity_eq_occupied,
      LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
  let N := fullSignMass s₀ s₁ J
  let c := min (N true y) (N false y)/4
  let B := (N true y+1) + (N false y+1)
  have hpos (b : Bool) : 0 < N b y := fullSignMass_pos hμ hy htail b
  have hc : 0 < c := div_pos (lt_min (hpos true) (hpos false)) (by norm_num)
  have hc₂ (b : Bool) : 2*c < N b y := by
    have h : min (N true y) (N false y) ≤ N b y := by
      cases b
      · exact min_le_right _ _
      · exact min_le_left _ _
    dsimp [c]
    linarith [hpos b]
  have hU : Ioo (0 : ℝ) 1 ∈ 𝓝 y := Ioo_mem_nhds hy.1 hy.2
  have hcont (b : Bool) : ContinuousAt (N b) y :=
    (continuousOn_fullSignMass hμ b).continuousAt (mem_of_superset hU Ioo_subset_Icc_self)
  have ha (b : Bool) : ∀ᶠ x in 𝓝 y, 2*c ≤ N b x ∧ N b x ≤ N b y+1 := by
    have h : ∀ᶠ x in 𝓝 y, 2*c < N b x := (hcont b) (Ioi_mem_nhds (hc₂ b))
    exact (h.mono fun _ hx => hx.le).and
      ((hcont b).eventually_le_const (lt_add_of_pos_right _ zero_lt_one))
  obtain ⟨r,hr,hrb⟩ := Metric.eventually_nhds_iff.mp (((ha true).and (ha false)).and hU)
  obtain ⟨K₀,hK₀⟩ := isCompact_closedTriangle.exists_bound_of_continuousOn hμ.2.2.2.2.2.1.continuousOn
  let K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have hJK (p : ℝ × ℝ) (hp : p ∈ closedTriangle 0 1) : J p ≤ K :=
    (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans (hK₀ p hp)).trans (le_max_left _ _))
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hw : Tendsto precedingWindowWidth atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11/18)).comp hN
  have hD : Tendsto precedingGapCutoff atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/6)).comp hN
  have hKD : Tendsto (fun n => K*(precedingGapCutoff n)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using tendsto_const_nhds.mul (hD.pow 2)
  refine ⟨ENNReal.ofReal c / ENNReal.ofReal B,
    ENNReal.div_pos (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [hw.eventually_lt_const hr, hKD.eventually_le_const hc,
    eventually_ge_atTop (1 : ℕ)] with n hwr hsmall hn
  let w := precedingWindowWidth n
  let W := Ioc (y-w) y
  let D := precedingGapCutoff n
  let d := fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1)
  have hwD : w ≤ D := precedingWindowWidth_le_cutoff hn
  have hD₀ : 0 ≤ D := by unfold D precedingGapCutoff; positivity
  have hlocal (x : ℝ) (hx : x ∈ W) :
      ((2*c ≤ N true x ∧ N true x ≤ N true y+1) ∧
        (2*c ≤ N false x ∧ N false x ≤ N false y+1)) ∧ x ∈ Ioo 0 1 := by
    apply hrb
    have hx' : x ∈ Ioc (y-w) y := hx
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx'.2)]
    linarith [hx'.1, hwr]
  have hW : W ⊆ Ioo (0 : ℝ) 1 := fun x hx => (hlocal x hx).2
  change ∀ᵐ x ∂(volume.withDensity d), ∀ positive : Bool, _ ≤ _
  filter_upwards [fixed_truth_record_density_ae_pos_finite hμ measurableSet_Ioc D,
    fixed_truth_conditional_sign_probability_ae hμ measurableSet_Ioc hW D true,
    fixed_truth_conditional_sign_probability_ae hμ measurableSet_Ioc hW D false] with x hx ht hf b
  have hxb := hlocal x hx.1
  have hxu := hxb.2
  have hWD (v : ℝ) (hv : v ∈ W) : |v-x| ≤ D := by
    have hx' : x ∈ Ioc (y-w) y := hx.1
    have hv' : v ∈ Ioc (y-w) y := hv
    exact (abs_le.mpr ⟨by linarith [hx'.2, hv'.1], by linarith [hx'.1, hv'.2]⟩).trans hwD
  have hbc : 2*c ≤ N b x := by cases b; exact hxb.1.2.1; exact hxb.1.1.1
  have hloss := retainedSignMass_loss hμ (Ioo_subset_Icc_self hxu) hD₀ hK hJK b
  have hret : c ≤ retainedSignMass s₀ s₁ J b x D := by
    change K*D^2 ≤ c at hsmall
    change 2*c ≤ fullSignMass s₀ s₁ J b x at hbc
    linarith
  have hd : d x ≤ ENNReal.ofReal B :=
    (record_density_le_full_sign_sum hμ hx.1 hxu).trans (by
      have hB : ENNReal.ofReal B = ENNReal.ofReal (N true y+1) + ENNReal.ofReal (N false y+1) :=
        ENNReal.ofReal_add (by linarith [hpos true]) (by linarith [hpos false])
      rw [hB]
      exact add_le_add (ENNReal.ofReal_le_ofReal hxb.1.1.2) (ENNReal.ofReal_le_ofReal hxb.1.2.2))
  have hsign : fixedTruthScoreKernel μ W D (.inl x) (fixedTruthScoreSignSet b) =
      fixedTruthSignDensity s₀ s₁ J W D b x / d x := by cases b; exact hf; exact ht
  rw [hsign, sign_density_eq hμ hxu hWD b]
  exact (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hret) _).trans (ENNReal.div_le_div_left hd _)

/-- A closed interval of length one misses at least one of the two
score half-lines. This gives the individual concentration bound. -/
theorem fixed_truth_unit_interval_of_sign_lower (P : Measure ℝ)
    [IsProbabilityMeasure P] {π : ℝ≥0∞}
    (hπ : ∀ positive : Bool, π ≤ P (fixedTruthScoreSignSet positive)) (a : ℝ) :
    P (Icc a (a+1)) + π ≤ 1 := by
  have h : π ≤ P (Icc a (a+1))ᶜ := by
    by_cases ha : -1 < a
    · refine (hπ false).trans (measure_mono (fun z hz hzI => ?_))
      have hz' : z ≤ -1 := hz
      linarith [hzI.1]
    · refine (hπ true).trans (measure_mono (fun z hz hzI => ?_))
      have hz' : 1 ≤ z := hz
      linarith [hzI.2, le_of_not_gt ha]
  calc
    _ ≤ P (Icc a (a+1)) + P (Icc a (a+1))ᶜ := add_le_add_left h _
    _ = 1 := (measure_add_measure_compl measurableSet_Icc).trans (measure_univ (μ := P))

#print axioms eventual_fixed_truth_conditional_sign_lower
#print axioms fixed_truth_unit_interval_of_sign_lower

end
end GW.LEANFULLB
