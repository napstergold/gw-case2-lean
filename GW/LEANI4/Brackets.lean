import GW.LEANI3.Brackets
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic

/-! Transport monotone bracket families to atomless compactly supported visit laws.
Flat parts of the visit CDF are allowed. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANI4

theorem continuous_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    Continuous (cdf μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hs := (cdf μ).measure_singleton x
  rw [measure_cdf, measure_singleton] at hs
  have h := ENNReal.ofReal_eq_zero.mp hs.symm
  apply ((cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim).mpr
  rw [(cdf μ).rightLim_eq x]
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) (sub_nonpos.mp h)

/-- The uniform law on the unit interval has a monotone transport to any atomless
probability supported on a compact interval. Its composition with the CDF is the
identity on the entire unit interval. -/
theorem exists_visit_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    {a b : ℝ} (hab : a ≤ b) (hsupp : μ (Icc a b)ᶜ = 0) :
    ∃ Q : ℝ → ℝ, Monotone Q ∧
      (∀ r ∈ Icc (0 : ℝ) 1, cdf μ (Q r) = r) ∧
      (volume.restrict (Icc (0 : ℝ) 1)).map Q = μ := by
  let C := cdf μ
  have hcont : Continuous C := continuous_cdf_of_noAtoms μ
  have ha : C a = 0 := by
    have hzero : μ (Iic a) = 0 := by
      have hsub : Iio a ⊆ (Icc a b)ᶜ := fun t ht hc => (not_le_of_gt ht) hc.1
      rw [← Iio_union_right]
      exact measure_union_null (measure_mono_null hsub hsupp) (measure_singleton a)
    have he : ENNReal.ofReal (C a) = 0 := (ofReal_cdf μ a).trans hzero
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp he) (cdf_nonneg μ a)
  have hb : C b = 1 := by
    have hnull : μ (Iic b)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr Icc_subset_Iic_self) hsupp
    have he := measure_add_measure_compl (μ := μ) (measurableSet_Iic (a := b))
    rw [hnull, add_zero, measure_univ] at he
    simp [C, cdf_eq_real, measureReal_def, he]
  let c (r : ℝ) := max 0 (min 1 r)
  let S (r : ℝ) := Icc a b ∩ C ⁻¹' Ici (c r)
  let Q (r : ℝ) := sInf (S r)
  have hc (r : ℝ) : c r ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hS (r : ℝ) : IsLeast (S r) (Q r) := by
    apply IsCompact.isLeast_sInf
    · exact isCompact_Icc.inter_right (isClosed_Ici.preimage hcont)
    · exact ⟨b, ⟨hab, le_rfl⟩, show c r ≤ C b by rw [hb]; exact hc r⟩
  have hQ : Monotone Q := by
    intro r s hrs
    exact (hS r).2 ⟨(hS s).1.1, (max_le_max_left _ (min_le_min_left _ hrs)).trans (hS s).1.2⟩
  have hclamp (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : c r = r := by
    simp [c, min_eq_right hr.2, max_eq_right hr.1]
  have hinv (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : C (Q r) = r := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab hcont.continuousOn
      (show r ∈ Icc (C a) (C b) by simpa only [ha, hb] using hr)
    have hmem : t ∈ S r := ⟨ht, (hclamp r hr).trans he.symm |>.le⟩
    exact le_antisymm ((monotone_cdf μ ((hS r).2 hmem)).trans_eq he)
      ((hclamp r hr).symm.le.trans (hS r).1.2)
  refine ⟨Q, hQ, hinv, ?_⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hQ.measurable measurableSet_Iic,
    Measure.restrict_apply (hQ.measurable measurableSet_Iic)]
  by_cases hxa : x < a
  · have hempty : Q ⁻¹' Iic x ∩ Icc 0 1 = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro r hr
      exact (not_le_of_gt hxa) ((hS r).1.1.1.trans hr.1)
    rw [hempty, measure_empty]
    have hsub : Iic x ⊆ (Icc a b)ᶜ := fun t ht hc =>
      (not_le_of_gt (lt_of_le_of_lt ht hxa)) hc.1
    exact (measure_mono_null hsub hsupp).symm
  have hp (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : Q r ≤ x ↔ r ≤ C x := by
    constructor
    · intro hx
      exact (hinv r hr).symm.le.trans (monotone_cdf μ hx)
    · intro hx
      by_cases hxb : b ≤ x
      · exact (hS r).1.1.2.trans hxb
      · exact (hS r).2 ⟨⟨le_of_not_gt hxa, le_of_not_ge hxb⟩, (hclamp r hr).le.trans hx⟩
  have he : Q ⁻¹' Iic x ∩ Icc 0 1 = Icc 0 (C x) := by
    ext r
    constructor
    · rintro ⟨hx, hr⟩
      exact ⟨hr.1, (hp r hr).mp hx⟩
    · intro hr
      have hunit : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans (cdf_le_one μ x)⟩
      exact ⟨(hp r hunit).mpr hr.2, hunit⟩
  rw [he, Real.volume_Icc, sub_zero, ofReal_cdf]

/-- A family covering every monotone unit-interval map with squared width at most E. -/
def UnitBracketCover {ι : Type*} (L U : ι → ℝ → ℝ) (E : ℝ≥0∞) : Prop :=
  ∀ G : ℝ → ℝ, Monotone G → Set.MapsTo G (Icc 0 1) (Icc 0 1) →
    ∃ i, (∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), L i r ≤ G r ∧ G r ≤ U i r) ∧
      (∫⁻ r in Icc (0 : ℝ) 1, ENNReal.ofReal ((U i r - L i r) ^ 2)) ≤ E

/-- A fixed family of unit-interval brackets transfers unchanged in size to the
visit law. Only its endpoint functions are composed with the visit CDF. -/
theorem transfer_visit_brackets (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    {a b : ℝ} (hab : a ≤ b) (hsupp : μ (Icc a b)ᶜ = 0)
    {ι : Type*} (L U : ι → ℝ → ℝ) (hL : ∀ i, Measurable (L i))
    (hU : ∀ i, Measurable (U i)) (E : ℝ≥0∞)
    (hcover : UnitBracketCover L U E)
    (F : ℝ → ℝ) (hF : Monotone F) (hF01 : Set.MapsTo F univ (Icc 0 1)) :
    ∃ i, (∀ᵐ t ∂μ, L i (cdf μ t) ≤ F t ∧ F t ≤ U i (cdf μ t)) ∧
      (∫⁻ t, ENNReal.ofReal ((U i (cdf μ t) - L i (cdf μ t)) ^ 2) ∂μ) ≤ E := by
  obtain ⟨Q, hQ, hInv, hLaw⟩ := exists_visit_quantile μ hab hsupp
  obtain ⟨i, hi, hwidth⟩ := hcover (F ∘ Q) (hF.comp hQ) (fun r _ => hF01 (mem_univ (Q r)))
  have hC := (continuous_cdf_of_noAtoms μ).measurable
  have hInv' : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), cdf μ (Q r) = r :=
    (ae_restrict_mem measurableSet_Icc).mono hInv
  refine ⟨i, ?_, ?_⟩
  · have h : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)).map Q,
        L i (cdf μ t) ≤ F t ∧ F t ≤ U i (cdf μ t) := by
      apply (ae_map_iff hQ.measurable.aemeasurable
        ((measurableSet_le ((hL i).comp hC) hF.measurable).inter
          (measurableSet_le hF.measurable ((hU i).comp hC)))).mpr
      filter_upwards [hInv', hi] with r hr hbr
      change L i (cdf μ (Q r)) ≤ F (Q r) ∧ F (Q r) ≤ U i (cdf μ (Q r))
      simpa only [hr, Function.comp_apply] using hbr
    rwa [hLaw] at h
  · let W (t : ℝ) := ENNReal.ofReal ((U i (cdf μ t) - L i (cdf μ t)) ^ 2)
    have hm : Measurable W :=
      ((((hU i).comp hC).sub ((hL i).comp hC)).pow_const 2).ennreal_ofReal
    have h := lintegral_map (μ := volume.restrict (Icc (0 : ℝ) 1)) hm hQ.measurable
    rw [hLaw] at h
    change (∫⁻ t, W t ∂μ) ≤ E
    rw [h]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hwidth
    filter_upwards [hInv'] with r hr
    simp [W, hr]

open GW.LEANCEX GW.LEANCEX2 GW.LEANPRE

private theorem stripe_ae_unit_visits :
    ∀ᵐ p ∂explicitStripe, p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  change ((volume.prod volume).withDensity (fun p => ENNReal.ofReal (stripeDensity p)))
    {p | ¬(p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1)} = 0
  have hm : MeasurableSet {p : ℝ × ℝ | ¬(p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1)} :=
    ((measurable_fst measurableSet_Icc).inter (measurable_snd measurableSet_Icc)).compl
  rw [withDensity_apply _ hm, ← lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume.prod volume) hm] with p hp
  have hz : stripeDensity p = 0 := by
    by_contra hn
    obtain ⟨ht, hg, hu, _⟩ := stripe_support hn
    exact hp ⟨⟨ht.le, by linarith⟩, ⟨by linarith, hu.le⟩⟩
  simp [hz]

/-- A unit-interval cover gives a product-indexed cover of the midpoint-root
middle marks for the actual stripe. The two pullbacks use their own visit CDFs. -/
theorem stripe_middle_cover {ι : Type*} (L U : ι → ℝ → ℝ)
    (hL : ∀ i, Measurable (L i)) (hU : ∀ i, Measurable (U i))
    (E : ℝ≥0∞) (hcover : UnitBracketCover L U E) (F : ℝ → ℝ)
    (hF : Monotone F) (hF01 : Set.MapsTo F univ (Icc 0 1)) :
    let Ct := cdf (explicitStripe.map Prod.fst)
    let Cu := cdf (explicitStripe.map Prod.snd)
    let lower (i : ι) (j : ι) (p : ℝ × ℝ) :=
      midpointRoot (max 0 (L j (Cu p.2) - U i (Ct p.1))) (p.2 - p.1)
    let upper (i : ι) (j : ι) (p : ℝ × ℝ) :=
      midpointRoot (U j (Cu p.2) - L i (Ct p.1)) (p.2 - p.1)
    ∃ i j, (∀ᵐ p ∂explicitStripe,
      lower i j p ≤ midpointRoot (F p.2 - F p.1) (p.2 - p.1) ∧
        midpointRoot (F p.2 - F p.1) (p.2 - p.1) ≤ upper i j p) ∧
      (∫⁻ p, ENNReal.ofReal ((upper i j p - lower i j p) ^ 2) ∂explicitStripe) ≤
        6 * (E + E) := by
  let μt := explicitStripe.map Prod.fst
  let μu := explicitStripe.map Prod.snd
  letI : IsProbabilityMeasure explicitStripe := explicitStripe_probability
  letI : IsProbabilityMeasure μt := isProbabilityMeasure_map measurable_fst.aemeasurable
  letI : IsProbabilityMeasure μu := isProbabilityMeasure_map measurable_snd.aemeasurable
  letI : NoAtoms μt := stripe_atomless_marginals.1
  letI : NoAtoms μu := stripe_atomless_marginals.2
  have ht : μt (Icc (0 : ℝ) 1)ᶜ = 0 := by
    exact ae_iff.mp ((ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).mpr
      (stripe_ae_unit_visits.mono fun _ h => h.1))
  have hu : μu (Icc (0 : ℝ) 1)ᶜ = 0 := by
    exact ae_iff.mp ((ae_map_iff measurable_snd.aemeasurable measurableSet_Icc).mpr
      (stripe_ae_unit_visits.mono fun _ h => h.2))
  obtain ⟨i, hi, hEi⟩ := transfer_visit_brackets μt zero_le_one ht L U hL hU E hcover F hF hF01
  obtain ⟨j, hj, hEj⟩ := transfer_visit_brackets μu zero_le_one hu L U hL hU E hcover F hF hF01
  have hCt := (continuous_cdf_of_noAtoms μt).measurable
  have hCu := (continuous_cdf_of_noAtoms μu).measurable
  obtain ⟨hbr, hw⟩ := GW.LEANI3.stripe_middle_l2_bracket hF
    ((hL i).comp hCt) ((hU i).comp hCt) ((hL j).comp hCu) ((hU j).comp hCu) hi hj
  exact ⟨i, j, hbr, hw.trans (mul_le_mul_left' (add_le_add hEi hEj) 6)⟩

#print axioms continuous_cdf_of_noAtoms
#print axioms exists_visit_quantile
#print axioms transfer_visit_brackets
#print axioms stripe_middle_cover

end GW.LEANI4
