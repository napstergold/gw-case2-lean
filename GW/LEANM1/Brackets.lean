import GW.LEANG1.Design

/-! The nonnegative marked-law estimates needed by the exterior brackets. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANM1

open LEANG1 LEANMIX

/-- A nonnegative test on middle-mark rows has density `(v-u)J(u,v)`
on the ordered quantile triangle. -/
theorem middle_lintegral (μ : Measure (Schedule 1))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ o : Observation, (if o.2 = 1 then g (visitPair o.1) else 0)
      ∂observationLaw μ id) =
      ∫⁻ p in orderedTriangle 0 1, ENNReal.ofReal (J p) *
        (ENNReal.ofReal (p.2 - p.1) * g p) := by
  classical
  let G (o : Observation) := if o.2 = 1 then g (visitPair o.1) else 0
  change (∫⁻ o, G o ∂observationLaw μ id) = _
  have hG : Measurable G :=
    (hg.comp (visitPair_embedding.measurable.comp measurable_fst)).ite
      (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
  let m (o : Observation) := ENNReal.ofReal (cellMass id (reduce o))
  have hm : Measurable m :=
    ((measurable_cellMass measurable_id).comp measurable_reduce).ennreal_ofReal
  change (∫⁻ o, G o ∂(observationBase μ).withDensity m) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hG]
  simp only [observationBase, lintegral_finset_sum_measure]
  have hmap (i : Fin 3) :
      (∫⁻ o, m o * G o ∂(μ.map fun v => (v, i))) =
        ∫⁻ v, m (v, i) * G (v, i) ∂μ :=
    lintegral_map (hm.mul hG) (measurable_id.prodMk measurable_const)
  simp_rw [Pi.mul_apply, hmap]
  rw [Fin.sum_univ_three]
  simp only [G, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
    if_false, if_true, mul_zero, lintegral_zero, zero_add, add_zero]
  let f (p : ℝ × ℝ) := ENNReal.ofReal (p.2 - p.1) * g p
  have hf : Measurable f := (measurable_snd.sub measurable_fst).ennreal_ofReal.mul hg
  have hmid (v : Schedule 1) : m (v, 1) * g (visitPair v) = f (visitPair v) := by
    change ENNReal.ofReal (cellMass id (occupied v (0 : Fin 1).castSucc.succ)) * _ = _
    rw [occupied_middle]
    rfl
  simp_rw [hmid]
  rw [← lintegral_map hf visitPair_embedding.measurable, hμ, originalDesign]
  exact lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (ENNReal.ofReal ∘ J) from hJ.ennreal_ofReal) hf

/-- On a product band, the marked partner integral is dominated by Lebesgue
measure on the partner interval times the local length and the density cap. -/
theorem middle_partner_le (μ : Measure (Schedule 1))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {C : ℝ≥0∞} (hcap : ∀ p ∈ A ×ˢ B, p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ C)
    {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ o : Observation, (if o.2 = 1 then
      (A ×ˢ B).indicator (fun p : ℝ × ℝ => q p.2) (visitPair o.1) else 0)
      ∂observationLaw μ id) ≤
      C * ((volume : Measure ℝ) A) * ∫⁻ v in B, q v := by
  have hAB : MeasurableSet (A ×ˢ B) := hA.prod hB
  rw [middle_lintegral μ hJ hμ (g := (A ×ˢ B).indicator (fun p : ℝ × ℝ => q p.2))
    ((hq.comp measurable_snd).indicator hAB)]
  calc
    _ ≤ ∫⁻ p : ℝ × ℝ, C * (A ×ˢ B).indicator (fun p : ℝ × ℝ => q p.2) p := by
      have hT : MeasurableSet (orderedTriangle 0 1) :=
        (measurable_fst measurableSet_Ioo).inter
          ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
      refine (lintegral_mono_ae ((ae_restrict_mem hT).mono ?_)).trans
        (lintegral_mono' Measure.restrict_le_self le_rfl)
      intro p htri
      by_cases hp : p ∈ A ×ˢ B
      · simp only [indicator_of_mem hp, ← mul_assoc]
        exact mul_le_mul_right' (hcap p hp htri) _
      · simp [indicator_of_not_mem hp]
    _ = _ := by
      change (∫⁻ p : ℝ × ℝ, C * (A ×ˢ B).indicator (q ∘ Prod.snd) p) = _
      rw [lintegral_const_mul _ ((hq.comp measurable_snd).indicator hAB),
        lintegral_indicator hAB, Measure.volume_eq_prod, ← Measure.prod_restrict A B,
        lintegral_prod _ (show Measurable (q ∘ Prod.snd) from
          hq.comp measurable_snd).aemeasurable]
      simp only [Function.comp_apply, lintegral_const, Measure.restrict_apply_univ]
      ac_rfl

/-- The local-coordinate marginal of the middle marks on a partner band
is dominated by the density cap times the partner length. -/
theorem middle_band_local_domination (μ : Measure (Schedule 1))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {D B : Set ℝ} (hD : MeasurableSet D) (hB : MeasurableSet B)
    {C : ℝ≥0∞} (hcap : ∀ p ∈ D ×ˢ B, p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ C) :
    let localVisit := fun o : Observation => (visitPair o.1).1
    let E : Set Observation := {o | o.2 = 1 ∧ localVisit o ∈ D ∧ (visitPair o.1).2 ∈ B}
    ((observationLaw μ id).restrict E).map localVisit ≤ (C * volume B) • volume := by
  intro localVisit E
  have hp := visitPair_embedding.measurable.comp (measurable_fst : Measurable (Prod.fst : Observation → _))
  have hl : Measurable localVisit := measurable_fst.comp hp
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun measurable_snd measurable_const).inter ((hl hD).inter (hp (measurable_snd hB)))
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply hl hA, Measure.restrict_apply (hl hA), Measure.smul_apply, smul_eq_mul]
  rw [← Measure.restrict_apply_univ (s := localVisit ⁻¹' A ∩ E)]
  have hmass : (∫⁻ _ : Observation, (1 : ℝ≥0∞)
      ∂(observationLaw μ id).restrict (localVisit ⁻¹' A ∩ E)) =
      ((observationLaw μ id).restrict (localVisit ⁻¹' A ∩ E)) univ := by
    rw [lintegral_const, one_mul]
  rw [← hmass, ← lintegral_indicator ((hl hA).inter hE)]
  have heq (o : Observation) :
      (localVisit ⁻¹' A ∩ E).indicator (fun _ => (1 : ℝ≥0∞)) o =
        if o.2 = 1 then ((A ∩ D) ×ˢ B).indicator
          (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) (visitPair o.1) else 0 := by
    have he : o ∈ localVisit ⁻¹' A ∩ E ↔ o.2 = 1 ∧ visitPair o.1 ∈ (A ∩ D) ×ˢ B := by
      change (localVisit o ∈ A ∧ o.2 = 1 ∧ localVisit o ∈ D ∧ (visitPair o.1).2 ∈ B) ↔
        o.2 = 1 ∧ (localVisit o ∈ A ∧ localVisit o ∈ D) ∧ (visitPair o.1).2 ∈ B
      tauto
    by_cases hi : o.2 = 1
    · by_cases hb : visitPair o.1 ∈ (A ∩ D) ×ˢ B
      · rw [indicator_of_mem (he.mpr ⟨hi, hb⟩), if_pos hi, indicator_of_mem hb]
      · rw [indicator_of_not_mem (fun ho => hb (he.mp ho).2), if_pos hi, indicator_of_not_mem hb]
    · rw [indicator_of_not_mem (fun ho => hi (he.mp ho).1), if_neg hi]
  simp_rw [heq]
  have hb := middle_partner_le μ hJ hμ (hA.inter hD) hB
    (fun p hp ht => hcap p ⟨hp.1.2, hp.2⟩ ht) (q := fun _ => 1) measurable_const
  rw [lintegral_const, Measure.restrict_apply_univ, one_mul] at hb
  refine hb.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_left' (measure_mono Set.inter_subset_left) _

#print axioms middle_lintegral
#print axioms middle_partner_le
#print axioms middle_band_local_domination

end GW.LEANM1
