import GW.LEANFULLB.PartnerPrefix
import GW.LEANFULLB.PartnerRectangle
import GW.LEANANN.Localized

/-! Center the empirical partner error on the same rectangle event. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX LEANG1
open LEANFULLA (RectangleCounts taggedCell cellLaw tailDensity)
open private countingSample countingSample_integral countingSample_real from GW.LEANANN.Localized

abbrev TaggedVisit := Fin 3 × (ℝ × ℝ)

/-- Keep middle marks with the anchor in the window and retain their
partner coordinate. `anchor` and `partner` can be either pair of projections. -/
noncomputable def windowPartnerMeasure (P : Measure TaggedVisit) (anchor partner : ℝ × ℝ → ℝ)
    (a b : ℝ) : Measure ℝ :=
  (P.restrict ({(1 : Fin 3)} ×ˢ (anchor ⁻¹' Ioc a b))).map (partner ∘ Prod.snd)

private instance finite_windowPartnerMeasure (P : Measure TaggedVisit) [IsFiniteMeasure P]
    (anchor partner : ℝ × ℝ → ℝ) (a b : ℝ) :
    IsFiniteMeasure (windowPartnerMeasure P anchor partner a b) := by
  unfold windowPartnerMeasure
  infer_instance

/-- Pull the partner integral back to the two visit coordinates. -/
theorem window_partner_integral_eq (P : Measure TaggedVisit) {anchor partner : ℝ × ℝ → ℝ}
    (hpartner : Measurable partner) (a b : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ v in Ioc (0 : ℝ) 1, f v ∂windowPartnerMeasure P anchor partner a b) =
      ∫ p in {(1 : Fin 3)} ×ˢ ((anchor ⁻¹' Ioc a b) ∩ (partner ⁻¹' Ioc 0 1)),
        f (partner p.2) ∂P := by
  unfold windowPartnerMeasure
  rw [setIntegral_map measurableSet_Ioc hf.aestronglyMeasurable
      (hpartner.comp measurable_snd).aemeasurable,
    Measure.restrict_restrict ((hpartner.comp measurable_snd) measurableSet_Ioc)]
  rw [show ((partner ∘ (Prod.snd : TaggedVisit → ℝ × ℝ)) ⁻¹' Ioc 0 1) ∩
      ({(1 : Fin 3)} ×ˢ (anchor ⁻¹' Ioc a b)) =
      {(1 : Fin 3)} ×ˢ ((anchor ⁻¹' Ioc a b) ∩ (partner ⁻¹' Ioc 0 1)) by
    ext p
    exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩]
  rfl

/-- The empirical partner integral is exactly a sum over retained middle marks. -/
theorem empirical_window_partner_integral {n : ℕ} (z : Fin n → TaggedVisit)
    {anchor partner : ℝ × ℝ → ℝ} (hanchor : Measurable anchor) (hpartner : Measurable partner)
    (a b : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ v in Ioc (0 : ℝ) 1, f v ∂windowPartnerMeasure (countingSample z) anchor partner a b) =
      ∑ i, ({(1 : Fin 3)} ×ˢ ((anchor ⁻¹' Ioc a b) ∩ (partner ⁻¹' Ioc 0 1))).indicator
        (fun p => f (partner p.2)) (z i) := by
  rw [window_partner_integral_eq _ hpartner _ _ hf,
    ← integral_indicator ((measurableSet_singleton _).prod
      ((hanchor measurableSet_Ioc).inter (hpartner measurableSet_Ioc))), countingSample_integral]

private theorem windowPartnerMeasure_prefix (P : Measure TaggedVisit) (anchor partner : ℝ × ℝ → ℝ)
    (hpartner : Measurable partner) (a b t : ℝ) :
    (windowPartnerMeasure P anchor partner a b).real (Ioc 0 t) =
      P.real ({(1 : Fin 3)} ×ˢ ((anchor ⁻¹' Ioc a b) ∩ (partner ⁻¹' Ioc 0 t))) := by
  unfold windowPartnerMeasure
  have hm : Measurable (partner ∘ (Prod.snd : TaggedVisit → ℝ × ℝ)) :=
    hpartner.comp measurable_snd
  rw [Measure.real, Measure.map_apply hm measurableSet_Ioc, ← Measure.real,
    measureReal_restrict_apply (hm measurableSet_Ioc)]
  congr 1
  ext p
  exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩

/-- Prefix discrepancies in a window control the empirical integral of
the absolute fitting error in its partner coordinate. -/
theorem partner_integral_of_rectangle_prefixes {n : ℕ}
    (z : Fin n → TaggedVisit) (P : Measure TaggedVisit) [IsFiniteMeasure P]
    {anchor partner : ℝ × ℝ → ℝ} (hanchor : Measurable anchor) (hpartner : Measurable partner)
    {a b A : ℝ} {F : ℝ → ℝ} (hF : Monotone F) (hunit : MapsTo F (Ioc 0 1) (Icc 0 1))
    (hcount : ∀ t ∈ Icc (0 : ℝ) 1,
      let R := {(1 : Fin 3)} ×ˢ ((anchor ⁻¹' Ioc a b) ∩ (partner ⁻¹' Ioc 0 t))
      |(∑ i, R.indicator (fun _ => (1 : ℝ)) (z i)) - n * P.real R| ≤ A) :
    |(∫ v in Ioc (0 : ℝ) 1, |F v-v| ∂windowPartnerMeasure (countingSample z) anchor partner a b) -
      ∫ v in Ioc (0 : ℝ) 1, |F v-v| ∂windowPartnerMeasure ((n : ℝ≥0∞) • P) anchor partner a b| ≤ 8*A := by
  letI : IsFiniteMeasure (countingSample z) := by unfold countingSample; infer_instance
  letI : IsFiniteMeasure ((n : ℝ≥0∞) • P) := P.smul_finite (by simp)
  apply fitted_absolute_error_prefix_bound _ _ zero_le_one le_rfl le_rfl hF hunit
  intro t ht
  let R := {(1 : Fin 3)} ×ˢ ((anchor ⁻¹' Ioc a b) ∩ (partner ⁻¹' Ioc 0 t))
  have hR : MeasurableSet R := (measurableSet_singleton _).prod
    ((hanchor measurableSet_Ioc).inter (hpartner measurableSet_Ioc))
  rw [windowPartnerMeasure_prefix _ _ _ hpartner, windowPartnerMeasure_prefix _ _ _ hpartner,
    countingSample_real z hR]
  have hscale : (((n : ℝ≥0∞) • P) : Measure TaggedVisit).real R = n * P.real R := by
    simp [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  rw [hscale]
  exact hcount t ht

/-- A common mixed rectangle event controls the integrated partner
error at each orientation of an interior window. -/
theorem mixed_partner_integrals {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    [IsProbabilityMeasure (cellLaw μ)]
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hm₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ M)
    (hm₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ M) (hmJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} {row : Rows Cell n} (hrect : RectangleCounts μ row)
    {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a ≤ b)
    {F : ℝ → ℝ} (hF : Monotone F) (hunit : MapsTo F (Ioc 0 1) (Icc 0 1)) :
    let P := (cellLaw μ).map taggedCell
    let u := 20 * Real.log ((n : ℝ) + 1)
    let E := 8 * (2 * Real.sqrt (n * ((3*M)*(b-a)) * u) + 5*u)
    let discrepancy (anchor partner : ℝ × ℝ → ℝ) :=
      |(∫ v in Ioc (0 : ℝ) 1, |F v-v| ∂windowPartnerMeasure
        (countingSample (taggedCell ∘ row)) anchor partner a b) -
        ∫ v in Ioc (0 : ℝ) 1, |F v-v| ∂windowPartnerMeasure ((n : ℝ≥0∞) • P) anchor partner a b|
    discrepancy Prod.fst Prod.snd ≤ E ∧ discrepancy Prod.snd Prod.fst ≤ E := by
  dsimp only
  letI : IsProbabilityMeasure ((cellLaw μ).map taggedCell) :=
    isProbabilityMeasure_map LEANFULLA.measurable_taggedCell.aemeasurable
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨partner_integral_of_rectangle_prefixes _ _ measurable_fst measurable_snd hF hunit ?_,
    partner_integral_of_rectangle_prefixes _ _ measurable_snd measurable_fst hF hunit ?_⟩
  · intro t ht
    exact (mixed_partner_prefix_counts hbase hM hm₀ hm₁ hmJ hrect ha hb hab hzero ht).1
  · intro t ht
    have heq : (Prod.snd ⁻¹' Ioc a b ∩ Prod.fst ⁻¹' Ioc 0 t : Set (ℝ × ℝ)) =
        Ioc 0 t ×ˢ Ioc a b := by
      ext p
      exact and_comm
    rw [heq]
    exact (mixed_partner_prefix_counts hbase hM hm₀ hm₁ hmJ hrect ha hb hab hzero ht).2

#print axioms partner_integral_of_rectangle_prefixes
#print axioms mixed_partner_integrals
#print axioms window_partner_integral_eq
#print axioms empirical_window_partner_integral

end GW.LEANFULLB
