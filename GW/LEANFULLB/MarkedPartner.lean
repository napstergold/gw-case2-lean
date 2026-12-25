import GW.LEANFULLB.MarkedLaw
import GW.LEANFULLB.PartnerIntegral
import GW.LEANFULLB.PartnerPopulation

/-! The partner population integrals use the middle density including its gap. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX LEANG1
open LEANFULLA (cellLaw taggedCell measurable_taggedCell)
open LEANQR (symmetricRow)
open LEANFBALL (weightedError)
open private symmetricRow_comm from GW.LEANFULLA.AnchorGeometry
open private countingSample from GW.LEANANN.Localized
open private validCDF_of_isCDF from GW.LEANFULLB.ScoreCentering

private theorem middle_integral_of_tagged_law {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) (n : ℕ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    (∫ p in {(1 : Fin 3)} ×ˢ A, f p.2 ∂((n : ℝ≥0∞) • (cellLaw μ).map taggedCell)) =
      (n : ℝ) * ∫ p in A ∩ orderedTriangle 0 1, J p * (p.2-p.1) * f p := by
  let T := orderedTriangle (0 : ℝ) 1
  let B := {(1 : Fin 3)} ×ˢ A
  let Q := (volume.restrict T).withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (J p * (p.2-p.1)))
  let p₀ := densityOn (Ioo 0 1) (fun x => s₀ x * x)
  let p₁ := densityOn (Ioo 0 1) (fun x => s₁ x * (1-x))
  let left : ℝ → Cell := Sum.inl
  let mid : ℝ × ℝ → Cell := fun p => .inr (.inl p)
  let right : ℝ → Cell := fun t => .inr (.inr t)
  have hleft : Measurable left := measurable_inl
  have hmid : Measurable mid := measurable_inr.comp measurable_inl
  have hright : Measurable right := measurable_inr.comp measurable_inr
  have hB : MeasurableSet B := (measurableSet_singleton _).prod hA
  have hlaw : cellLaw μ = p₀.map left + Q.map mid + p₁.map right := by
    rw [cellLaw, LEANFULLA.withDensity_eq_occupied, mixed_marked_law hμ]
  have h0 : (taggedCell ∘ left) ⁻¹' B = ∅ := by ext x; simp [B, taggedCell, left]
  have h1 : (taggedCell ∘ mid) ⁻¹' B = A := by ext p; simp [B, taggedCell, mid]
  have h2 : (taggedCell ∘ right) ⁻¹' B = ∅ := by ext x; simp [B, taggedCell, right]
  have hrestrict : ((cellLaw μ).map taggedCell).restrict B =
      (Q.restrict A).map (taggedCell ∘ mid) := by
    rw [hlaw, Measure.map_add _ _ measurable_taggedCell, Measure.map_add _ _ measurable_taggedCell,
      Measure.map_map measurable_taggedCell hleft, Measure.map_map measurable_taggedCell hmid,
      Measure.map_map measurable_taggedCell hright, Measure.restrict_add, Measure.restrict_add,
      Measure.restrict_map (measurable_taggedCell.comp hleft) hB,
      Measure.restrict_map (measurable_taggedCell.comp hmid) hB,
      Measure.restrict_map (measurable_taggedCell.comp hright) hB, h0, h1, h2]
    simp
  change (∫ p, f p.2 ∂(((n : ℝ≥0∞) • (cellLaw μ).map taggedCell).restrict B)) = _
  rw [Measure.restrict_smul, integral_smul_measure, hrestrict, ENNReal.toReal_natCast, smul_eq_mul]
  change (n : ℝ) * (∫ y, (f ∘ Prod.snd) y ∂(Q.restrict A).map (taggedCell ∘ mid)) = _
  rw [integral_map (measurable_taggedCell.comp hmid).aemeasurable
    (hf.comp measurable_snd).aestronglyMeasurable]
  change (n : ℝ) * (∫ p in A, f p ∂Q) = _
  congr 1
  have hT : MeasurableSet T :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hsub : T ⊆ closedTriangle 0 1 := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  have hJ : AEMeasurable J (volume.restrict T) :=
    (hμ.2.2.2.2.2.1.continuousOn.mono hsub).aemeasurable hT
  have hdensity : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (J p * (p.2-p.1)))
      ((volume.restrict T).restrict A) :=
    (hJ.mul (measurable_snd.sub measurable_fst).aemeasurable).ennreal_ofReal.mono_measure
      Measure.restrict_le_self
  unfold Q
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hdensity
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f hA, Measure.restrict_restrict hA]
  apply setIntegral_congr_fun (hA.inter hT)
  intro p hp
  change (ENNReal.ofReal (J p * (p.2-p.1))).toReal * f p = _
  rw [ENNReal.toReal_ofReal (mul_nonneg (hμ.2.2.2.2.2.2.1 p (hsub hp.2))
    (sub_nonneg.mpr hp.2.2.2.le))]

/-- Both population partner integrals are bounded by the visit-weighted
fitting error times the width of the window and the sample size. -/
theorem mixed_marked_partner_population {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) :
    ∃ C > 0, ∀ {a h : ℝ}, 0 < h → 0 ≤ a-2*h → a+2*h ≤ 1 →
      ∀ (n : ℕ) {F : ℝ → ℝ}, IsCDF F →
      let P := (n : ℝ≥0∞) • (cellLaw μ).map taggedCell
      let cost (anchor partner : ℝ × ℝ → ℝ) := ∫ v in Ioc (0 : ℝ) 1, |F v-v|
        ∂windowPartnerMeasure P anchor partner (a-2*h) (a+2*h)
      cost Prod.fst Prod.snd ≤ n*(C*h*weightedError μ F) ∧
      cost Prod.snd Prod.fst ≤ n*(C*h*weightedError μ F) := by
  obtain ⟨C, hC, hpop⟩ := mixed_partner_population_bound hμ
  refine ⟨C, hC, ?_⟩
  intro a h hh hlo hhi n F hF
  dsimp only
  have hmono : Monotone F := by
    obtain ⟨ν, _, rfl⟩ := hF
    exact monotone_cdf ν
  let W := Ioc (a-2*h) (a+2*h)
  let I := Icc (0 : ℝ) 1
  let V := (volume : Measure ℝ).restrict I
  let A := (volume : Measure ℝ).restrict W
  let T := orderedTriangle (0 : ℝ) 1
  let q (swap : Bool) (p : ℝ × ℝ) :=
    T.indicator (fun p => p.2-p.1) (if swap then p.swap else p)
  have hq (swap : Bool) (p : ℝ × ℝ) : |q swap p| ≤ 1 := by
    let r := if swap then p.swap else p
    change |T.indicator (fun p => p.2-p.1) r| ≤ 1
    by_cases hr : r ∈ T
    · rw [indicator_of_mem hr, abs_of_pos (sub_pos.mpr hr.2.2)]
      linarith [hr.1.1, hr.2.1.2]
    · simp [indicator_of_not_mem hr]
  have hT : MeasurableSet T :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hFmeas : Measurable (fun v => |F v-v|) := (hmono.measurable.sub measurable_id).abs
  have horder (p : ℝ × ℝ) (hp : p ∈ T) : symmetricRow J p.1 p.2 = J p := by
    simp only [symmetricRow, min_eq_left hp.2.2.le, max_eq_right hp.2.2.le, Prod.eta]
  have hleft : (∫ p, symmetricRow J p.1 p.2 * |F p.2-p.2| * q false p ∂A.prod V) =
      ∫ p in (W ×ˢ Ioc 0 1) ∩ T, J p * (p.2-p.1) * |F p.2-p.2| := by
    rw [show A.prod V = volume.restrict (W ×ˢ I) by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]]
    rw [show (fun p : ℝ × ℝ => symmetricRow J p.1 p.2 * |F p.2-p.2| * q false p) =
      T.indicator (fun p => symmetricRow J p.1 p.2 * |F p.2-p.2| * (p.2-p.1)) by
        funext p
        by_cases hp : p ∈ T <;> simp [q, indicator_of_mem, indicator_of_not_mem, hp]]
    rw [integral_indicator hT, Measure.restrict_restrict hT,
      show T ∩ (W ×ˢ I) = (W ×ˢ Ioc 0 1) ∩ T by
        ext p
        exact ⟨fun hp => ⟨⟨hp.2.1, ⟨hp.1.2.1.1, hp.1.2.1.2.le⟩⟩, hp.1⟩,
          fun hp => ⟨hp.2, hp.1.1, Ioc_subset_Icc_self hp.1.2⟩⟩]
    apply setIntegral_congr_fun ((measurableSet_Ioc.prod measurableSet_Ioc).inter hT)
    intro p hp
    change symmetricRow J p.1 p.2 * |F p.2-p.2| * (p.2-p.1) = J p * (p.2-p.1) * |F p.2-p.2|
    rw [horder p hp.2, mul_right_comm]
  have hright : (∫ p, symmetricRow J p.1 p.2 * |F p.2-p.2| * q true p ∂A.prod V) =
      ∫ p in (Ioc 0 1 ×ˢ W) ∩ T, J p * (p.2-p.1) * |F p.1-p.1| := by
    rw [← integral_prod_swap (μ := A) (ν := V)
      (fun p : ℝ × ℝ => symmetricRow J p.1 p.2 * |F p.2-p.2| * q true p)]
    rw [show V.prod A = volume.restrict (I ×ˢ W) by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]]
    change (∫ p, symmetricRow J p.2 p.1 * |F p.1-p.1| * q true p.swap
      ∂volume.restrict (I ×ˢ W)) = _
    rw [show (fun p : ℝ × ℝ => symmetricRow J p.2 p.1 * |F p.1-p.1| * q true p.swap) =
      T.indicator (fun p => symmetricRow J p.2 p.1 * |F p.1-p.1| * (p.2-p.1)) by
        funext p
        by_cases hp : p ∈ T <;> simp [q, indicator_of_mem, indicator_of_not_mem, hp]]
    rw [integral_indicator hT, Measure.restrict_restrict hT,
      show T ∩ (I ×ˢ W) = (Ioc 0 1 ×ˢ W) ∩ T by
        ext p
        exact ⟨fun hp => ⟨⟨⟨hp.1.1.1, hp.1.1.2.le⟩, hp.2.2⟩, hp.1⟩,
          fun hp => ⟨hp.2, Ioc_subset_Icc_self hp.1.1, hp.1.2⟩⟩]
    apply setIntegral_congr_fun ((measurableSet_Ioc.prod measurableSet_Ioc).inter hT)
    intro p hp
    change symmetricRow J p.2 p.1 * |F p.1-p.1| * (p.2-p.1) = J p * (p.2-p.1) * |F p.1-p.1|
    rw [symmetricRow_comm J p.2 p.1, horder p hp.2, mul_right_comm]
  rw [window_partner_integral_eq _ measurable_snd _ _ hFmeas,
    window_partner_integral_eq _ measurable_fst _ _ hFmeas]
  change (∫ p in {(1 : Fin 3)} ×ˢ (W ×ˢ Ioc 0 1), |F p.2.2-p.2.2|
      ∂((n : ℝ≥0∞) • (cellLaw μ).map taggedCell)) ≤ _ ∧
    (∫ p in {(1 : Fin 3)} ×ˢ (Prod.snd ⁻¹' W ∩ Prod.fst ⁻¹' Ioc 0 1), |F p.2.1-p.2.1|
      ∂((n : ℝ≥0∞) • (cellLaw μ).map taggedCell)) ≤ _
  rw [show (Prod.snd ⁻¹' W ∩ Prod.fst ⁻¹' Ioc 0 1 : Set (ℝ × ℝ)) = Ioc 0 1 ×ˢ W by
    ext p; exact and_comm]
  rw [middle_integral_of_tagged_law hμ n (A := W ×ˢ Ioc 0 1)
    (measurableSet_Ioc.prod measurableSet_Ioc)
    (f := fun p => |F p.2-p.2|) (hFmeas.comp measurable_snd),
    middle_integral_of_tagged_law hμ n (A := Ioc 0 1 ×ˢ W)
    (measurableSet_Ioc.prod measurableSet_Ioc)
    (f := fun p => |F p.1-p.1|) (hFmeas.comp measurable_fst), ← hleft, ← hright]
  exact ⟨mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hpop hh hlo hhi hF _ (hq false)))
      (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hpop hh hlo hhi hF _ (hq true)))
      (Nat.cast_nonneg n)⟩

#print axioms mixed_marked_partner_population

/-- On the rectangle event, the partner cost is the population energy
bound plus the same prefix discrepancy in either orientation. -/
theorem mixed_empirical_partner_energy {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) [IsProbabilityMeasure (cellLaw μ)]
    (hbase : cellBase μ = (LEANFULLA.tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (LEANFULLA.tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hm₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ M)
    (hm₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ M) (hmJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) :
    ∃ C > 0, ∀ {a h : ℝ}, 0 < h → 0 ≤ a-2*h → a+2*h ≤ 1 →
      ∀ {n : ℕ} {row : Rows Cell n}, LEANFULLA.RectangleCounts μ row →
        ∀ {F : ℝ → ℝ}, IsCDF F →
      let z := countingSample (taggedCell ∘ row)
      let u := 20*Real.log ((n : ℝ)+1)
      let cost (anchor partner : ℝ × ℝ → ℝ) := ∫ v in Ioc (0 : ℝ) 1, |F v-v|
        ∂windowPartnerMeasure z anchor partner (a-2*h) (a+2*h)
      let B := n*(C*h*weightedError μ F) + 8*(2*Real.sqrt (n*((3*M)*((a+2*h)-(a-2*h)))*u) + 5*u)
      cost Prod.fst Prod.snd ≤ B ∧ cost Prod.snd Prod.fst ≤ B := by
  obtain ⟨C, hC, hpop⟩ := mixed_marked_partner_population hμ
  refine ⟨C, hC, ?_⟩
  intro a h hh hlo hhi n row hrect F hF
  have hvalid := validCDF_of_isCDF hF
  have hmaps : MapsTo F (Ioc 0 1) (Icc 0 1) := by
    obtain ⟨ν, _, rfl⟩ := hF
    exact fun x _ => ⟨cdf_nonneg ν x, cdf_le_one ν x⟩
  have hab : a-2*h ≤ a+2*h := by linarith
  have hr := mixed_partner_integrals hbase hM hm₀ hm₁ hmJ hrect
    ⟨hlo, hab.trans hhi⟩ ⟨hlo.trans hab, hhi⟩ hab hvalid.1 hmaps
  have hb := hpop hh hlo hhi n hF
  dsimp only at hr hb ⊢
  exact ⟨(sub_le_iff_le_add.mp ((le_abs_self _).trans hr.1)).trans
      ((add_le_add_left hb.1 _).trans_eq (add_comm _ _)),
    (sub_le_iff_le_add.mp ((le_abs_self _).trans hr.2)).trans
      ((add_le_add_left hb.2 _).trans_eq (add_comm _ _))⟩

#print axioms mixed_empirical_partner_energy

end GW.LEANFULLB
