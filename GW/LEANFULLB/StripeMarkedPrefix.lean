import GW.LEANFULLB.StripeBaseMoments
import GW.LEANH4.StripeSampling

/-! Recover the pair integrals from the actual labeled observations. -/

open Classical MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX (Schedule occupied occupied_last occupied_middle cellMass measurable_cellMass)
open LEANG1 (visitPair visitPair_embedding Observation observationLaw observationBase reduce measurable_reduce)
open LEANH4 (LabeledObservation labeledLaw labeledObservationLaw)
open LEANCEX (explicitStripe)
open LEANCEX2 (triangle triangleMeasure mixture_supported)
open private triangle_measurable from GW.LEANCEX2.Design
open private stripeBaseScores_measurable from GW.LEANFULLB.StripeBaseOracle
open private baseComponent stripeComponent tag measurable_tag visitPair_range_triangle from GW.LEANH4.StripeSampling

noncomputable section

/-- The three possible occupied-cell probabilities at the uniform truth. -/
def stripeTrueMarkMass (p : ℝ × ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then p.1 else if i = 1 then p.2-p.1 else 1-p.2

private theorem stripeTrueMarkMass_measurable (i : Fin 3) :
    Measurable (fun p => stripeTrueMarkMass p i) := by
  fin_cases i
  · simpa [stripeTrueMarkMass] using (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
  · simpa [stripeTrueMarkMass] using
      (measurable_snd.sub measurable_fst : Measurable (fun p : ℝ × ℝ => p.2-p.1))
  · simpa [stripeTrueMarkMass] using
      (measurable_const.sub measurable_snd : Measurable (fun p : ℝ × ℝ => 1-p.2))

private theorem stripeTrueMarkMass_eq (v : Schedule 1) (i : Fin 3) :
    cellMass id (occupied v i) = stripeTrueMarkMass (visitPair v) i := by
  fin_cases i
  · rfl
  · change cellMass id (occupied v (0 : Fin 1).castSucc.succ) = _
    rw [occupied_middle]
    rfl
  · change cellMass id (occupied v (Fin.last 1).succ) = _
    rw [occupied_last]
    rfl

private theorem stripe_marked_component_lintegral (μ : Measure (Schedule 1)) (b : Bool)
    {g : LabeledObservation → ℝ≥0∞} (hg : Measurable g)
    {q : (ℝ × ℝ) → Fin 3 → ℝ≥0∞} (hq : ∀ i, Measurable (fun p => q p i))
    (he : ∀ v i, g (b, v, i) = q (visitPair v) i) :
    (∫⁻ o, g o ∂(observationLaw μ id).map (tag b)) =
      ∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i) * q p i ∂μ.map visitPair := by
  let d : Observation → ℝ≥0∞ := fun o => ENNReal.ofReal (cellMass id (reduce o))
  have hd : Measurable d := ((measurable_cellMass measurable_id).comp measurable_reduce).ennreal_ofReal
  have htag : Measurable (g ∘ tag b) := hg.comp (measurable_tag b)
  have hstat (i : Fin 3) : Measurable
      (fun p => ENNReal.ofReal (stripeTrueMarkMass p i) * q p i) :=
    (stripeTrueMarkMass_measurable i).ennreal_ofReal.mul (hq i)
  rw [lintegral_map hg (measurable_tag b)]
  change (∫⁻ o, (g ∘ tag b) o ∂(observationBase μ).withDensity d) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hd htag, observationBase, lintegral_finset_sum_measure,
    lintegral_map (Finset.measurable_sum _ fun i _ => hstat i) visitPair_embedding.measurable]
  have hv (i : Fin 3) : Measurable (fun v : Schedule 1 =>
      ENNReal.ofReal (stripeTrueMarkMass (visitPair v) i) * q (visitPair v) i) :=
    (hstat i).comp visitPair_embedding.measurable
  rw [lintegral_finset_sum _ (fun i _ => hv i)]
  apply Finset.sum_congr rfl
  intro i _
  have hi : Measurable (fun v : Schedule 1 => (v, i)) := measurable_id.prodMk measurable_const
  have hdg : Measurable (d * (g ∘ tag b)) := hd.mul htag
  rw [lintegral_map hdg hi]
  apply lintegral_congr
  intro v
  change ENNReal.ofReal (cellMass id (occupied v i)) * g (b, v, i) = _
  rw [stripeTrueMarkMass_eq, he]

private theorem stripe_baseline_pair_map :
    baseComponent.map visitPair = ENNReal.ofReal (2/3 : ℝ) • triangleMeasure := by
  rw [baseComponent, visitPair_embedding.map_comap, visitPair_range_triangle,
    Measure.restrict_smul, triangleMeasure, Measure.restrict_restrict triangle_measurable, inter_self]

private theorem stripe_singular_pair_map :
    stripeComponent.map visitPair = ENNReal.ofReal (2/3 : ℝ) • explicitStripe := by
  rw [stripeComponent, visitPair_embedding.map_comap, visitPair_range_triangle, Measure.restrict_smul]
  congr 1
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  have h := mixture_supported
  rw [LEANCEX2.mixture, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, add_eq_zero, mul_eq_zero] at h
  exact (mul_eq_zero.mp h.2).resolve_left (by norm_num)

/-- Integrating a nonnegative observable under the labeled law is
exactly the sum of the two mark averages against their pair laws. -/
theorem stripe_labeled_pair_lintegral {g : LabeledObservation → ℝ≥0∞} (hg : Measurable g)
    {q : Bool → (ℝ × ℝ) → Fin 3 → ℝ≥0∞} (hq : ∀ b i, Measurable (fun p => q b p i))
    (he : ∀ b v i, g (b, v, i) = q b (visitPair v) i) :
    (∫⁻ o, g o ∂labeledObservationLaw) =
      ENNReal.ofReal (2/3 : ℝ) * (
        (∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i) * q false p i ∂triangleMeasure) +
        (∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i) * q true p i ∂explicitStripe)) := by
  unfold labeledObservationLaw
  rw [labeledLaw, lintegral_add_measure, stripe_marked_component_lintegral _ false hg (hq false) (he false),
    stripe_marked_component_lintegral _ true hg (hq true) (he true),
    stripe_baseline_pair_map, stripe_singular_pair_map, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul, mul_add]

/-- A discarded baseline middle mark is observable on the labeled experiment. -/
def stripeDiscardedRows (W : Set ℝ) (b : ℝ) : Set LabeledObservation :=
  {o | o.1 = false ∧ o.2.2 = 1 ∧ visitPair o.2.1 ∈ stripeBaseDiscarded W b}

private theorem measurableSet_stripeDiscardedRows {W : Set ℝ} (hW : MeasurableSet W) (b : ℝ) :
    MeasurableSet (stripeDiscardedRows W b) :=
  (measurable_fst (measurableSet_singleton false)).inter
    (((measurable_snd.comp measurable_snd) (measurableSet_singleton 1)).inter
      ((visitPair_embedding.measurable.comp (measurable_fst.comp measurable_snd))
        (measurableSet_stripeBaseDiscarded hW b)))

/-- Discarded-mark probability for the actual labeled experiment. -/
theorem stripe_labeled_discarded_mass {a c b : ℝ} (hac : a ≤ c) (hb : 0 < b)
    (hW : ∀ t ∈ Ioc a c, |t - 1/2| ≤ b/4) :
    labeledObservationLaw (stripeDiscardedRows (Ioc a c) b) ≤ ENNReal.ofReal (8*(c-a)*b^2) := by
  let S := stripeBaseDiscarded (Ioc a c) b
  let q := fun (k : Bool) (p : ℝ × ℝ) (i : Fin 3) =>
    if k = false ∧ i = 1 then S.indicator (fun _ => (1 : ℝ≥0∞)) p else 0
  have hs : MeasurableSet S := measurableSet_stripeBaseDiscarded measurableSet_Ioc b
  have hrows := measurableSet_stripeDiscardedRows (W := Ioc a c) measurableSet_Ioc b
  rw [← lintegral_indicator_one hrows]
  change (∫⁻ o, (stripeDiscardedRows (Ioc a c) b).indicator (fun _ => (1 : ℝ≥0∞)) o
    ∂labeledObservationLaw) ≤ _
  rw [stripe_labeled_pair_lintegral (measurable_const.indicator hrows) (q := q) (by
    intro k i
    by_cases h : k = false ∧ i = 1 <;> simp [q, h, measurable_const.indicator hs]) (by
    intro k v i
    by_cases h : k = false ∧ i = 1 <;>
      by_cases hp : visitPair v ∈ S <;>
      simp [stripeDiscardedRows, q, h, hp, indicator_apply, S] at *)]
  simp only [q, Bool.true_eq_false, false_and, if_false, mul_zero, Finset.sum_const_zero,
    lintegral_zero, add_zero]
  rw [show (∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i) *
      (if True ∧ i = 1 then S.indicator (fun _ => (1 : ℝ≥0∞)) p else 0)
      ∂triangleMeasure) =
      (triangleMeasure.withDensity (fun p => ENNReal.ofReal (p.2-p.1))) S by
    rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    apply lintegral_congr
    intro p
    by_cases hp : p ∈ S <;> simp [Fin.sum_univ_three, stripeTrueMarkMass, hp]]
  refine (mul_le_mul_left' (stripe_base_discarded_mass hac hb hW) _).trans ?_
  exact mul_le_of_le_one_left' (by norm_num : ENNReal.ofReal (2/3 : ℝ) ≤ 1)

private def stripeBaseMarkScore (W : Set ℝ) (b : ℝ) (w : ℝ → ℝ) (p : ℝ × ℝ)
    (i : Fin 3) : ℝ :=
  let s := stripeBaseScores W b w p
  if i = 0 then s.1 else if i = 1 then s.2.2.1 + s.2.2.2 else s.2.1

private theorem measurable_stripeBaseMarkScore {W : Set ℝ} (hW : MeasurableSet W)
    (b : ℝ) {w : ℝ → ℝ} (hw : Measurable w) (i : Fin 3) :
    Measurable (fun p => stripeBaseMarkScore W b w p i) := by
  have hs := stripeBaseScores_measurable hW b hw
  fin_cases i
  · exact measurable_fst.comp hs
  · have h := measurable_snd.comp (measurable_snd.comp hs)
    exact (measurable_fst.comp h).add (measurable_snd.comp h)
  · exact measurable_fst.comp (measurable_snd.comp hs)

/-- The oracle score paid by the baseline label, with zero weight on the stripe label. -/
def stripeLabeledBaseScore (W : Set ℝ) (b : ℝ) (w : ℝ → ℝ) (o : LabeledObservation) : ℝ :=
  if o.1 = false then stripeBaseMarkScore W b w (visitPair o.2.1) o.2.2 else 0

/-- The baseline second moment under the actual labeled observation law. -/
theorem stripe_labeled_base_second_moment {a c b : ℝ} (hac : a ≤ c) (hb : 0 < b) (hb₁ : b ≤ 1)
    {w : ℝ → ℝ} (hwm : Measurable w)
    (hW : ∀ t ∈ Ioc a c, |t - 1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc a c, w t ∈ Icc (1/4) (3/4) ∧ |t-w t| ≤ b/4) :
    (∫⁻ o, ENNReal.ofReal (stripeLabeledBaseScore (Ioc a c) b w o ^ 2) ∂labeledObservationLaw) ≤
      ENNReal.ofReal ((c-a)*(32+8*Real.log (1/(b/2)))) := by
  let W := Ioc a c
  let q := fun (k : Bool) (p : ℝ × ℝ) (i : Fin 3) => ENNReal.ofReal
    ((if k = false then stripeBaseMarkScore W b w p i else 0) ^ 2)
  have hscore (i : Fin 3) : Measurable (fun p => stripeBaseMarkScore W b w p i) :=
    measurable_stripeBaseMarkScore measurableSet_Ioc b hwm i
  have hpair : Measurable (fun o : Observation => stripeBaseMarkScore W b w (visitPair o.1) o.2) :=
    measurable_from_prod_countable (fun i => (hscore i).comp visitPair_embedding.measurable)
  have hm : Measurable (stripeLabeledBaseScore W b w) :=
    (hpair.comp measurable_snd).ite (measurable_fst (measurableSet_singleton false)) measurable_const
  have hq (k : Bool) (i : Fin 3) : Measurable (fun p => q k p i) := by
    cases k
    · exact ((hscore i).pow_const 2).ennreal_ofReal
    · simp [q]
  rw [stripe_labeled_pair_lintegral ((hm.pow_const 2).ennreal_ofReal) hq (fun _ _ _ => rfl)]
  have hz : (∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i) * q true p i
      ∂explicitStripe) = 0 := by simp [q]
  rw [hz, add_zero]
  have he : (∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i) * q false p i ∂triangleMeasure) =
      ∫⁻ p, ENNReal.ofReal (stripeBaseOracleSquare W b w p) ∂triangleMeasure := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod volume) triangle_measurable]
      with p hp
    have ht : 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 := hp
    let s := stripeBaseScores W b w p
    simp only [Fin.sum_univ_three, q, stripeTrueMarkMass, stripeBaseMarkScore, stripeBaseOracleSquare]
    change ENNReal.ofReal p.1 * ENNReal.ofReal (s.1^2) +
      ENNReal.ofReal (p.2-p.1) * ENNReal.ofReal ((s.2.2.1+s.2.2.2)^2) +
      ENNReal.ofReal (1-p.2) * ENNReal.ofReal (s.2.1^2) = _
    have h₁ := ht.1.le
    have h₂ := sub_nonneg.mpr ht.2.1.le
    have h₃ := sub_nonneg.mpr ht.2.2.le
    rw [← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul h₂, ← ENNReal.ofReal_mul h₃,
      ← ENNReal.ofReal_add (mul_nonneg h₁ (sq_nonneg _)) (mul_nonneg h₂ (sq_nonneg _)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg h₁ (sq_nonneg _))
        (mul_nonneg h₂ (sq_nonneg _))) (mul_nonneg h₃ (sq_nonneg _))]
    congr 1
    ring
  rw [he]
  exact (mul_le_mul_left' (stripe_base_oracle_second_moment hac hb hb₁ hW hw) _).trans
    (mul_le_of_le_one_left' (by norm_num : ENNReal.ofReal (2/3 : ℝ) ≤ 1))

#print axioms stripe_labeled_pair_lintegral
#print axioms stripe_labeled_discarded_mass
#print axioms stripe_labeled_base_second_moment

end
end GW.LEANFULLB
