import GW.LEANPEEL2.Exterior
import GW.LEANQR.Tilt

/-! Signed population cancellation for the clipped middle bands. -/

open Set MeasureTheory Filter
open scoped ENNReal BigOperators

namespace GW.LEANPEEL2

open LEANMIX LEANG1 LEANPEEL LEANBRK FG_GWC4 LEANQR
open private annulusSide_measurable annulusSide_bound from GW.LEANQR.Tilt
open private signed_kernel_linearization from GW.LEANPEEL.Assembly

noncomputable section

/-- A deterministic visit coordinate has no atoms in the marked law.
This is the one-record projection of the existing finite-sample result. -/
theorem observation_no_endpoint (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hμ : μ.map visitPair = originalDesign 0 1 J) (q : Fin 2) (c : ℝ) :
    ∀ᵐ o ∂observationLaw μ id, o.1.val q ≠ c := by
  let pr (s : Sample 1) := s 0
  have hp : Measurable pr := measurable_pi_apply 0
  have hs : MeasurableSet {o : Observation | o.1.val q ≠ c} :=
    (measurableSet_eq_fun ((measurable_visit q).comp measurable_fst) measurable_const).compl
  have h := (LEANJ4B.ae_no_endpoint μ hμ 1 c).mono fun s hs => hs 0 q
  have he := (ae_map_iff (μ := sampleLaw μ id 1) hp.aemeasurable
    (p := fun o => o.1.val q ≠ c) hs).mpr h
  rwa [(LEANH1.sample_iid μ 1).2 0] at he

/-- The clipped annuli partition the checked signed linear score up to the
single deterministic outer endpoint in each orientation. -/
theorem clipped_linear_population (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hμ : μ.map visitPair = originalDesign 0 1 J)
    (upper : Bool) {y l t d D m : ℝ} (hd : 0 < d) (hm : 0 ≤ m)
    (H : ℕ) (hH : D ≤ FG_GWC2.dyad d H)
    {F : ℝ → ℝ} (hF : Measurable F)
    (hfit : ∀ v, |v-y| ∈ Icc d D → |F v-v| ≤ m)
    (hlocal : ∀ v ∈ Ioc l t, |v-y| < d) :
    (∑ j : Fin H, ∫ o in eligible upper (Ioc l t) (partnerBand upper y d D j),
      (F (visits upper o).2 - (visits upper o).2) / |(visits upper o).2-y|^2
        ∂observationLaw μ id) =
      ∫ o, annulusSide upper y l t d D F o ∂observationLaw μ id := by
  classical
  let P := observationLaw μ id
  letI : IsProbabilityMeasure P := observationLaw_probability μ validCDF_id
  let A := annulusSide upper y l t d D F
  let V (j : Fin H) := partnerBand upper y d D j
  let W (j : Fin H) := {o : Observation | (visits upper o).2 ∈ V j}
  have hW (j : Fin H) : MeasurableSet (W j) :=
    (measurable_visits upper).snd ((partnerBand_ordConnected upper y d D j).measurableSet)
  have hA : Integrable A P :=
    ⟨(annulusSide_measurable upper y l t d D hF).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (ae_of_all _ fun o => by
        rw [Real.norm_eq_abs]
        exact annulusSide_bound upper hd hm hfit o)⟩
  have hmask (j : Fin H) (o : Observation) :
      (eligible upper (Ioc l t) (V j)).indicator
        (fun o => (F (visits upper o).2 - (visits upper o).2) / |(visits upper o).2-y|^2) o =
        (W j).indicator A o := by
    by_cases ho : o ∈ W j
    · have hv : (visits upper o).2 ∈ partnerDistance upper y ⁻¹' Ico d D := by
        rw [← partnerBand_union upper y d D hd.le hH]
        exact mem_iUnion.mpr ⟨j,ho⟩
      have hdist : |(visits upper o).2-y| ∈ Icc d D := by
        cases upper
        · change (visits false o).2-y ∈ Ico d D at hv
          rw [abs_of_nonneg (hd.le.trans hv.1)]
          exact ⟨hv.1,hv.2.le⟩
        · change y-(visits true o).2 ∈ Ico d D at hv
          rw [abs_sub_comm, abs_of_nonneg (hd.le.trans hv.1)]
          exact ⟨hv.1,hv.2.le⟩
      simp [indicator_of_mem ho, A, annulusSide, eligible, indicator_apply,
        show (visits upper o).2 ∈ V j from ho, hdist]
    · have he : o ∉ eligible upper (Ioc l t) (V j) := fun h => ho h.2.2
      simp [indicator_of_not_mem ho, indicator_of_not_mem he]
  have heach (j : Fin H) :
      (∫ o in eligible upper (Ioc l t) (partnerBand upper y d D j),
        (F (visits upper o).2 - (visits upper o).2) / |(visits upper o).2-y|^2 ∂P) =
        ∫ o, (W j).indicator A o ∂P := by
    rw [← integral_indicator (measurable_eligible upper measurableSet_Ioc
      ((partnerBand_ordConnected upper y d D j).measurableSet))]
    exact integral_congr_ae (ae_of_all _ (hmask j))
  change (∑ j : Fin H, ∫ o in eligible upper (Ioc l t) (partnerBand upper y d D j),
    (F (visits upper o).2 - (visits upper o).2) / |(visits upper o).2-y|^2 ∂P) = ∫ o, A o ∂P
  simp_rw [heach]
  rw [← integral_finset_sum _ (fun j _ => hA.indicator (hW j))]
  apply integral_congr_ae
  have hne : ∀ᵐ o ∂P, |(visits upper o).2-y| ≠ D := by
    filter_upwards [observation_no_endpoint μ hμ 0 (y-D),
      observation_no_endpoint μ hμ 0 (y+D),
      observation_no_endpoint μ hμ 1 (y-D),
      observation_no_endpoint μ hμ 1 (y+D)] with o hlo0 hhi0 hlo1 hhi1
    intro h
    rcases abs_choice ((visits upper o).2-y) with hu | hu
    · have he : (visits upper o).2 = y+D := by linarith
      cases upper
      · exact hhi1 he
      · exact hhi0 he
    · have he : (visits upper o).2 = y-D := by linarith
      cases upper
      · exact hlo1 he
      · exact hlo0 he
  filter_upwards [hne] with o ho
  by_cases hA₀ : A o = 0
  · simp [indicator_apply, hA₀]
  · have ha : o.2 = 1 ∧ (visits upper o).1 ∈ Ioc l t ∧ |(visits upper o).2-y| ∈ Icc d D := by
      by_contra h
      exact hA₀ (if_neg h)
    have hv : (visits upper o).2 ∈ partnerDistance upper y ⁻¹' Ico d D := by
      have hh := abs_lt.mp (hlocal _ ha.2.1)
      have habs := ha.2.2.1
      have hlt : |(visits upper o).2-y| < D := lt_of_le_of_ne ha.2.2.2 ho
      cases upper
      · have hord : (visits false o).1 < (visits false o).2 := visitPair_lt o.1
        change d ≤ (visits false o).2-y ∧ (visits false o).2-y < D
        have hv₀ : 0 ≤ (visits false o).2-y := by
          by_contra! hh'
          rw [abs_of_neg hh'] at habs
          linarith
        rw [abs_of_nonneg hv₀] at habs hlt
        exact ⟨habs,hlt⟩
      · have hord : (visits true o).2 < (visits true o).1 := visitPair_lt o.1
        change d ≤ y-(visits true o).2 ∧ y-(visits true o).2 < D
        have hv₀ : (visits true o).2-y ≤ 0 := by
          by_contra! hh'
          rw [abs_of_pos hh'] at habs
          linarith
        rw [abs_of_nonpos hv₀] at habs hlt
        constructor <;> linarith
    rw [← partnerBand_union upper y d D hd.le hH] at hv
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · exact indicator_of_mem (show o ∈ W j from hj) A
    · intro k _ hkj
      have hk : o ∉ W k := fun h => Set.disjoint_left.mp
        (partnerBand_disjoint upper y d D hd.le (fun he => hkj (Fin.ext he))) h hj
      exact indicator_of_not_mem hk A

/-- The nonlinear dyadic band means differ from the signed linear
population integral by the summed quadratic remainder. -/
theorem clipped_middle_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (upper : Bool) {y l t d D a m : ℝ} (hlt : l ≤ t) (hlo : y-a ≤ l) (hhi : t ≤ y+a)
    (hd : 0 < d) (hm : 0 ≤ m) (hbuf : 8*(a+m) ≤ d)
    (H : ℕ) (hH : D ≤ FG_GWC2.dyad d H)
    {F w : ℝ → ℝ} (hF : Measurable F) (hw : Measurable w)
    (hlevel : ∀ t', |w t'-y| ≤ a)
    (hfit : ∀ v, |v-y| ∈ Icc d D → |F v-v| ≤ m) :
    |(∑ j : Fin H, ∫ o, cellScore upper (Ioc l t) (partnerBand upper y d D j) F w o
        ∂observationLaw μ id) -
      ∫ o, annulusSide upper y l t d D F o ∂observationLaw μ id| ≤
      12*m*(a+m)*(3*M*(t-l))/d := by
  let P := observationLaw μ id
  letI : IsProbabilityMeasure P := observationLaw_probability μ validCDF_id
  have ha : 0 ≤ a := (abs_nonneg _).trans (hlevel 0)
  have hl (t' : ℝ) (ht : t' ∈ Ioc l t) : |t'-y| < d := by
    have hh : |t'-y| ≤ a := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hh.trans_lt (by linarith)
  have hdist (k : ℕ) {v : ℝ} (hv : v ∈ partnerBand upper y d D k) :
      d * 2^k ≤ |v-y| ∧ |v-y| < D := by
    have hq : FG_GWC2.dyad d k = d*2^k := by unfold FG_GWC2.dyad; ring
    have hdn : d ≤ d*2^k := le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))
    cases upper
    · change v-y ∈ Ico (FG_GWC2.dyad d k) _ ∩ Iio D at hv
      rw [hq] at hv
      rw [abs_of_nonneg (hd.le.trans (hdn.trans hv.1.1))]
      exact ⟨hv.1.1,hv.2⟩
    · change y-v ∈ Ico (FG_GWC2.dyad d k) _ ∩ Iio D at hv
      rw [hq] at hv
      rw [abs_sub_comm, abs_of_nonneg (hd.le.trans (hdn.trans hv.1.1))]
      exact ⟨hv.1.1,hv.2⟩
  have hb (k : ℕ) {v : ℝ} (hv : v ∈ partnerBand upper y d D k) :
      d * 2^k ≤ |v-y| ∧ |F v-v| ≤ m := by
    have h := hdist k hv
    exact ⟨h.1, hfit _ ⟨(le_mul_of_one_le_right hd.le
      (one_le_pow₀ (by norm_num))).trans h.1,h.2.le⟩⟩
  let z (o : Observation) := (visits upper o).2
  let L (o : Observation) := w (visits upper o).1
  let linear (o : Observation) := (F (z o)-z o)/|z o-y|^2
  let full (o : Observation) := (L o-F (z o))⁻¹ - (L o-z o)⁻¹
  have hz : Measurable z := (measurable_visits upper).snd
  have hL : Measurable L := hw.comp (measurable_visits upper).fst
  have hlin : Measurable linear :=
    ((hF.comp hz).sub hz).div ((hz.sub_const y).abs.pow_const 2)
  have hfull : Measurable full := (hL.sub (hF.comp hz)).inv.sub ((hL.sub hz).inv)
  let W (k : ℕ) := eligible upper (Ioc l t) (partnerBand upper y d D k)
  have hW (k : ℕ) : MeasurableSet (W k) :=
    measurable_eligible upper measurableSet_Ioc ((partnerBand_ordConnected upper y d D k).measurableSet)
  have hlam (k : ℕ) : IntegrableOn linear (W k) P := by
    apply (integrable_const (m/d^2)).mono' hlin.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := P) (hW k)] with o ho
    have h := hb k ho.2.2
    have hdv : d ≤ |z o-y| :=
      (le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))).trans h.1
    rw [Real.norm_eq_abs]
    dsimp [linear]
    rw [abs_div, abs_of_nonneg (sq_nonneg |z o-y|)]
    refine (div_le_div_of_nonneg_right h.2 (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left hm (by positivity) (pow_le_pow_left₀ hd.le hdv 2)
  have hrem (k : ℕ) : IntegrableOn (fun o => full o - linear o) (W k) P := by
    apply (integrable_const (6*m*(a+m)/d^3)).mono' (hfull.sub hlin).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := P) (hW k)] with o ho
    have h := hb k ho.2.2
    have hdv : d ≤ |z o-y| :=
      (le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))).trans h.1
    rw [Real.norm_eq_abs]
    exact signed_kernel_linearization hm hd hbuf (hlevel _) h.2 hdv
  have hfint (k : ℕ) : IntegrableOn full (W k) P := by
    have heq : (fun o => full o - linear o + linear o) = full :=
      funext (fun _ => sub_add_cancel _ _)
    have h := (hrem k).add (hlam k)
    change IntegrableOn (fun o => full o - linear o + linear o) (W k) P at h
    simpa only [heq] using h
  rw [← clipped_linear_population μ hμ upper hd hm H hH hF hfit hl]
  have hpop := middle_population_remainder P upper (S := Ioc l t) measurableSet_Ioc
    (partnerBand upper y d D) (fun k => (partnerBand_ordConnected upper y d D k).measurableSet)
    H hm hd (mul_nonneg (by positivity) (sub_nonneg.mpr hlt)) hbuf hlevel
    (fun k _ _ hv => hb k hv) (fun k _ =>
      compact_partnerBand_mass μ hJ hμ hM₀ hM upper hlt Ioc_subset_Icc_self
        hlo hhi (by linarith) hd.le k)
  simp only at hpop
  rw [← Fin.sum_univ_eq_sum_range] at hpop
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun j _ => ?_))) hpop
  rw [cellScore, integral_indicator (hW j)]
  change |(∫ o in W j, full o ∂P) - (∫ o in W j, linear o ∂P)| = _
  rw [← integral_sub (hfint j) (hlam j)]

/-- Add the two population orientations before applying the signed
tilt. The cut length multiplies the common frozen annulus integral. -/
theorem clipped_middle_tilt (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M K : ℝ} (hM₀ : 0 ≤ M) (hK : 0 ≤ K)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hJreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1, |J p-J q| ≤ K * dist p q)
    {y l t d D a m : ℝ} (hlt : l ≤ t) (hlo : y-a ≤ l) (hhi : t ≤ y+a)
    (hd : 0 < d) (hdD : d ≤ D) (hm : 0 ≤ m) (hbuf : 8*(a+m) ≤ d)
    (hL : 0 < y-D) (hR : y+D < 1) (H : ℕ) (hH : D ≤ FG_GWC2.dyad d H)
    {F w : ℝ → ℝ} (hF : Measurable F) (hw : Measurable w)
    (hlevel : ∀ t', |w t'-y| ≤ a)
    (hfit : ∀ v, |v-y| ∈ Icc d D → |F v-v| ≤ m) :
    let mean (upper : Bool) :=
      ∑ j : Fin H, ∫ o, cellScore upper (Ioc l t) (partnerBand upper y d D j) F w o
        ∂observationLaw μ id
    |mean false + mean true -
        (t-l) * LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D d| ≤
      2 * (12*m*(a+m)*(3*M*(t-l))/d) + 2 * (t-l) * ((K+M)*a*m/d) := by
  dsimp only
  let P := observationLaw μ id
  letI : IsProbabilityMeasure P := observationLaw_probability μ validCDF_id
  have ha := (abs_nonneg _).trans (hlevel 0)
  have hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M :=
    fun p hp => (le_abs_self _).trans (hJM p hp)
  have hlocal (t' : ℝ) (ht : t' ∈ Ioc l t) : |t'-y| < d ∧ |t'-y| ≤ a := by
    have h := abs_le.mpr ⟨show -a ≤ t'-y by linarith [ht.1],
      show t'-y ≤ a by linarith [ht.2]⟩
    exact ⟨h.trans_lt (by linarith),h⟩
  have hnonlinear (upper : Bool) := clipped_middle_mean μ hJ hμ hM₀ hM upper
    hlt hlo hhi hd hm hbuf H hH hF hw hlevel hfit
  have htilt := annulus_population_tilt μ hJ hμ hlt hd hdD ha hm hK hM₀ hL hR
    hJ₀ hJM hJreg hF hfit hlocal
  have hI (upper : Bool) : Integrable (annulusSide upper y l t d D F) P :=
    ⟨(annulusSide_measurable upper y l t d D hF).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (ae_of_all _ fun o => by
        rw [Real.norm_eq_abs]
        exact annulusSide_bound upper hd hm hfit o)⟩
  rw [integral_add (hI false) (hI true)] at htilt
  let v (upper : Bool) := ∫ o, annulusSide upper y l t d D F o ∂P
  let q (upper : Bool) :=
    ∑ j : Fin H, ∫ o, cellScore upper (Ioc l t) (partnerBand upper y d D j) F w o ∂P
  let target := (t-l) * LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D d
  change |q false + q true - target| ≤ _
  rw [show q false + q true - target =
    ((q false - v false) + (q true - v true)) + (v false + v true - target) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans ((add_le_add (hnonlinear false) (hnonlinear true)).trans_eq (by ring)))
    htilt)

#print axioms observation_no_endpoint
#print axioms clipped_linear_population
#print axioms clipped_middle_mean
#print axioms clipped_middle_tilt

end
end GW.LEANPEEL2
