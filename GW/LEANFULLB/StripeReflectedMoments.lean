import GW.LEANFULLB.StripeReflectedFit

/-! Population bounds for the reflected stripe. Reflection leaves the
uniform triangle unchanged and moves the singular local visit to the second coordinate. -/

open Classical MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANG1 (Observation visitPair visitPair_embedding)
open LEANH4 (LabeledObservation labeledObservationLaw)
open LEANCEX (explicitStripe explicitStripe_fst_map stripeWeight localBump)
open LEANCEX2 (triangle triangleMeasure stripe_normalizer_pos)
open private triangle_measurable local_weight_integrable from GW.LEANCEX2.Design
open private stripeWeight_measurable from GW.LEANCEX.StripeLaw
open private stripeBaseMarkScore measurable_stripeBaseMarkScore stripeTrueMarkMass_measurable
  measurableSet_stripeDiscardedRows from GW.LEANFULLB.StripeMarkedPrefix
open private measurable_stripeLabeledBaseScore integrable_stripe_score_of_second_moment
  stripeTrueMarkMass_nonneg from GW.LEANFULLB.StripeOracleMean
open private explicit_stripe_density_ae stripe_oracle_trial_levels from GW.LEANFULLB.StripeOraclePopulation

noncomputable section

theorem measurable_stripeReflectPair : Measurable stripeReflectPair :=
  (measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst)

private theorem stripe_reflect_pair_preimage : stripeReflectPair ⁻¹' triangle = triangle := by
  ext p
  change (0 < 1-p.2 ∧ 1-p.2 < 1-p.1 ∧ 1-p.1 < 1) ↔
    (0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1)
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- The true mark probabilities reverse along with the observations. -/
theorem stripe_reflect_mark_mass (p : ℝ × ℝ) (i : Fin 3) :
    stripeTrueMarkMass (stripeReflectPair p) i.rev = stripeTrueMarkMass p i := by
  fin_cases i <;> simp [stripeTrueMarkMass, stripeReflectPair, Fin.rev]

/-- The pushforward of the singular pair law by the ordered reflection. -/
def stripeReflectedPairs : Measure (ℝ × ℝ) := explicitStripe.map stripeReflectPair

private theorem stripe_reflect_mark_sum {A : Type*} [AddCommMonoid A]
    (f : ℝ → A → A) (q : Fin 3 → A) (p : ℝ × ℝ) :
    (∑ i : Fin 3, f (stripeTrueMarkMass p i) (q i.rev)) =
      ∑ i : Fin 3, f (stripeTrueMarkMass (stripeReflectPair p) i) (q i) := by
  rw [← Equiv.sum_comp Fin.revPerm (fun i => f (stripeTrueMarkMass (stripeReflectPair p) i) (q i))]
  exact Finset.sum_congr rfl fun i _ => by
    change f (stripeTrueMarkMass p i) (q i.rev) =
      f (stripeTrueMarkMass (stripeReflectPair p) i.rev) (q i.rev)
    rw [stripe_reflect_mark_mass]

private theorem stripe_reflect_real_volume :
    MeasurePreserving (fun t : ℝ => 1-t) volume volume := by
  have hneg : MeasurePreserving (fun t : ℝ => -t) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    have he : (fun t : ℝ => -t) = (fun t => (-1 : ℝ)*t) := by funext t; ring
    rw [he, Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
    norm_num
  simpa [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure ℝ) 1).comp hneg

/-- Reflecting two independent Lebesgue coordinates preserves their law. -/
theorem stripe_reflect_volume : MeasurePreserving stripeReflectPair
    ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  exact (stripe_reflect_real_volume.prod stripe_reflect_real_volume).comp
    Measure.measurePreserving_swap

/-- The reflected baseline is exactly the original uniform triangle. -/
theorem stripe_reflect_triangle : MeasurePreserving stripeReflectPair triangleMeasure triangleMeasure := by
  simpa only [stripe_reflect_pair_preimage] using
    stripe_reflect_volume.restrict_preimage triangle_measurable

/-- Reflected scores can be integrated using the usual mark masses at
reflected pairs, with the same baseline as in the forward calculation. -/
theorem stripe_reflected_pair_lintegral {g : LabeledObservation → ℝ≥0∞} (hg : Measurable g)
    {q : Bool → (ℝ × ℝ) → Fin 3 → ℝ≥0∞} (hq : ∀ k i, Measurable (fun p => q k p i))
    (he : ∀ k v i, g (k,v,i) = q k (visitPair v) i) :
    (∫⁻ o, g o ∂stripeReflectedLabeledLaw) = ENNReal.ofReal (2/3 : ℝ) * (
      (∫⁻ p, ∑ i, ENNReal.ofReal (stripeTrueMarkMass p i) * q false p i ∂triangleMeasure) +
      (∫⁻ p, ∑ i, ENNReal.ofReal (stripeTrueMarkMass p i) * q true p i ∂stripeReflectedPairs)) := by
  rw [stripe_reflected_labeled_pair_lintegral hg hq he]
  have hm (k : Bool) : Measurable (fun p => ∑ i,
      ENNReal.ofReal (stripeTrueMarkMass p i) * q k p i) :=
    Finset.measurable_sum _ fun i _ => (stripeTrueMarkMass_measurable i).ennreal_ofReal.mul (hq k i)
  simp_rw [stripe_reflect_mark_sum (fun m v => ENNReal.ofReal m * v)]
  rw [stripeReflectedPairs, lintegral_map (hm true) measurable_stripeReflectPair,
    stripe_reflect_triangle.lintegral_comp (hm false)]

/-- Signed expectations obey the same reflected marked-pair formula. -/
theorem stripe_reflected_pair_integral {g : LabeledObservation → ℝ} (hg : Measurable g)
    (hgi : Integrable g stripeReflectedLabeledLaw)
    {q : Bool → (ℝ × ℝ) → Fin 3 → ℝ} (hq : ∀ k i, Measurable (fun p => q k p i))
    (he : ∀ k v i, g (k,v,i) = q k (visitPair v) i) :
    (∫ o, g o ∂stripeReflectedLabeledLaw) = (2/3 : ℝ) * (
      (∫ p, ∑ i, stripeTrueMarkMass p i * q false p i ∂triangleMeasure) +
      (∫ p, ∑ i, stripeTrueMarkMass p i * q true p i ∂stripeReflectedPairs)) := by
  have hgi' : Integrable (g ∘ stripeReflectLabeled) labeledObservationLaw :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_stripeReflectLabeled.aemeasurable).mp hgi
  rw [stripeReflectedLabeledLaw,
    integral_map measurable_stripeReflectLabeled.aemeasurable hg.aestronglyMeasurable]
  change (∫ o, (g ∘ stripeReflectLabeled) o ∂labeledObservationLaw) = _
  rw [stripe_labeled_pair_integral (hg.comp measurable_stripeReflectLabeled) hgi'
      (q := fun k p i => q k (stripeReflectPair p) i.rev)
      (fun k i => (hq k i.rev).comp measurable_stripeReflectPair) (fun k v i => he k _ i.rev)]
  have hm (k : Bool) : Measurable (fun p => ∑ i, stripeTrueMarkMass p i * q k p i) :=
    Finset.measurable_sum _ fun i _ => (stripeTrueMarkMass_measurable i).mul (hq k i)
  simp_rw [stripe_reflect_mark_sum (fun m v => m * v)]
  have hbase := (integral_map (μ := triangleMeasure) measurable_stripeReflectPair.aemeasurable
    (hm false).aestronglyMeasurable).symm
  rw [stripe_reflect_triangle.map_eq] at hbase
  rw [hbase, stripeReflectedPairs,
    integral_map measurable_stripeReflectPair.aemeasurable (hm true).aestronglyMeasurable]

/-- Integrals of baseline observables agree in the two experiments. -/
theorem stripe_reflected_base_lintegral {g : LabeledObservation → ℝ≥0∞} (hg : Measurable g)
    {q : (ℝ × ℝ) → Fin 3 → ℝ≥0∞} (hq : ∀ i, Measurable (fun p => q p i))
    (he : ∀ k v i, g (k,v,i) = if k = false then q (visitPair v) i else 0) :
    (∫⁻ o, g o ∂stripeReflectedLabeledLaw) = ∫⁻ o, g o ∂labeledObservationLaw := by
  let Q := fun (k : Bool) p i => if k = false then q p i else 0
  have hQ (k : Bool) (i : Fin 3) : Measurable (fun p => Q k p i) := by
    cases k
    · exact hq i
    · exact measurable_const
  rw [stripe_reflected_pair_lintegral hg hQ he, stripe_labeled_pair_lintegral hg hQ he]
  simp [Q]

/-- The discarded-middle probability is unchanged by reflection. -/
theorem stripe_reflected_discarded_mass {a c b : ℝ} (hac : a ≤ c) (hb : 0 < b)
    (hW : ∀ t ∈ Ioc a c, |t-1/2| ≤ b/4) :
    stripeReflectedLabeledLaw (stripeDiscardedRows (Ioc a c) b) ≤
      ENNReal.ofReal (8*(c-a)*b^2) := by
  let W := Ioc a c
  let S := stripeBaseDiscarded W b
  let q := fun (p : ℝ × ℝ) (i : Fin 3) =>
    if i = 1 then S.indicator (fun _ => (1 : ℝ≥0∞)) p else 0
  have hs := measurableSet_stripeBaseDiscarded (W := W) measurableSet_Ioc b
  have hrows := measurableSet_stripeDiscardedRows (W := W) measurableSet_Ioc b
  rw [← lintegral_indicator_one hrows]
  change (∫⁻ o, (stripeDiscardedRows W b).indicator (fun _ => (1 : ℝ≥0∞)) o
    ∂stripeReflectedLabeledLaw) ≤ _
  rw [stripe_reflected_base_lintegral (measurable_const.indicator hrows) (q := q) (by
      intro i
      by_cases hi : i = 1
      · simpa only [q, hi, if_true] using (measurable_const.indicator hs :
          Measurable (S.indicator (fun _ => (1 : ℝ≥0∞))))
      · simp [q, hi]) (by
      intro k v i
      by_cases hk : k = false <;> by_cases hi : i = 1 <;>
        by_cases hp : visitPair v ∈ S <;> simp [stripeDiscardedRows, q, hk, hi, hp, S] at *),
    lintegral_indicator hrows, setLIntegral_const, one_mul]
  exact stripe_labeled_discarded_mass hac hb hW

/-- The reflected baseline has the same second moment for any score
that ignores the singular rows. -/
theorem stripe_reflected_base_second_moment {a c b : ℝ} (hac : a ≤ c) (hb : 0 < b) (hb₁ : b ≤ 1)
    {w : ℝ → ℝ} (hwm : Measurable w)
    (hW : ∀ t ∈ Ioc a c, |t-1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc a c, w t ∈ Icc (1/4) (3/4) ∧ |t-w t| ≤ b/4) :
    (∫⁻ o, ENNReal.ofReal (stripeLabeledBaseScore (Ioc a c) b w o ^ 2) ∂stripeReflectedLabeledLaw) ≤
      ENNReal.ofReal ((c-a)*(32+8*Real.log (1/(b/2)))) := by
  let W := Ioc a c
  have hg := measurable_stripeLabeledBaseScore (W := W) measurableSet_Ioc b hwm
  rw [stripe_reflected_base_lintegral (hg.pow_const 2).ennreal_ofReal
    (q := fun p i => ENNReal.ofReal (stripeBaseMarkScore W b w p i ^ 2))
    (fun i => ((measurable_stripeBaseMarkScore measurableSet_Ioc b hwm i).pow_const 2).ennreal_ofReal)
    (by intro k v i; cases k <;> simp [stripeLabeledBaseScore])]
  exact stripe_labeled_base_second_moment hac hb hb₁ hwm hW hw

/-- The reflected singular score uses only the second visit. -/
def stripeReflectedLocalScore (W : Set ℝ) (x : ℝ) (o : LabeledObservation) : ℝ :=
  let p := visitPair o.2.1
  if o.1 = true ∧ p.2 ∈ W then stripeReflectedOracleMark ((p.2+x)/2) p o.2.2 else 0

private theorem measurable_stripeReflectedOracleMark (x : ℝ) (i : Fin 3) :
    Measurable (fun p : ℝ × ℝ => stripeReflectedOracleMark ((p.2+x)/2) p i) := by
  have hw : Measurable (fun p : ℝ × ℝ => (p.2+x)/2) :=
    (measurable_snd.add_const x).div_const 2
  fin_cases i
  · exact measurable_const
  · exact measurable_const.div (hw.sub measurable_fst)
  · exact (measurable_const.div (measurable_const.sub hw)).neg

theorem measurable_stripeReflectedLocalScore {W : Set ℝ} (hW : MeasurableSet W)
    (x : ℝ) : Measurable (stripeReflectedLocalScore W x) := by
  let p := fun o : LabeledObservation => visitPair o.2.1
  have hp : Measurable p := visitPair_embedding.measurable.comp (measurable_fst.comp measurable_snd)
  have hf : Measurable (fun z : (ℝ × ℝ) × Fin 3 =>
      stripeReflectedOracleMark ((z.1.2+x)/2) z.1 z.2) :=
    measurable_from_prod_countable (measurable_stripeReflectedOracleMark x)
  have hi : Measurable (fun o : LabeledObservation => o.2.2) := measurable_snd.comp measurable_snd
  exact (hf.comp (hp.prodMk hi)).ite
    ((measurable_fst (measurableSet_singleton true)).inter ((measurable_snd.comp hp) hW)) measurable_const

/-- The local marginal agrees with the original first-visit marginal on
prefixes inside the flat part of the cutoff. -/
theorem stripe_reflected_prefix_lintegral {W : Set ℝ} (hW : MeasurableSet W)
    (hplateau : ∀ t ∈ W, |t-1/2| ≤ 1/16) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in Prod.snd ⁻¹' W, f p.2 ∂stripeReflectedPairs) =
      ∫⁻ p in Prod.fst ⁻¹' W, f p.1 ∂explicitStripe := by
  let d : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (stripeWeight localBump t /
    (∫ x, stripeWeight localBump x))
  let R : ℝ → ℝ := fun t => 1-t
  have hR : Measurable R := stripe_reflect_real_volume.measurable
  have hd : Measurable d :=
    ((stripeWeight_measurable localBump.continuous.measurable).div_const _).ennreal_ofReal
  have hsym (t : ℝ) (ht : R t ∈ W) : d t = d (R t) := by
    have heq : |R t-1/2| = |t-1/2| := by
      rw [show R t-1/2 = -(t-1/2) by dsimp [R]; ring, abs_neg]
    have h₁ : |t-1/2| ≤ 1/16 := heq ▸ hplateau (R t) ht
    have h₂ := hplateau (R t) ht
    unfold d
    rw [LEANCEX2.stripe_first_density_on_plateau h₁,
      LEANCEX2.stripe_first_density_on_plateau h₂, heq]
  have hm : stripeReflectedPairs.map Prod.snd = (volume.withDensity d).map R := by
    rw [stripeReflectedPairs, Measure.map_map measurable_snd measurable_stripeReflectPair,
      ← explicitStripe_fst_map, Measure.map_map hR measurable_fst]
    rfl
  rw [← setLIntegral_map hW hf measurable_snd, hm,
    setLIntegral_map hW hf hR, ← setLIntegral_map hW hf measurable_fst, explicitStripe_fst_map]
  change (∫⁻ t in R ⁻¹' W, (f ∘ R) t ∂volume.withDensity d) =
    ∫⁻ t in W, f t ∂volume.withDensity d
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hd (hf.comp hR) (hR hW),
    setLIntegral_withDensity_eq_setLIntegral_mul _ hd hf hW]
  have he : (∫⁻ t in R ⁻¹' W, d (R t) * f (R t)) = ∫⁻ t in W, d t * f t :=
    (stripe_reflect_real_volume.restrict_preimage hW).lintegral_comp (hd.mul hf)
  refine Eq.trans ?_ he
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (hR hW)] with t ht
  change d t * f (R t) = d (R t) * f (R t)
  rw [hsym t ht]

private theorem stripe_reflected_pairs_geometry :
    ∀ᵐ p ∂stripeReflectedPairs, p ∈ triangle ∧ p.1 ≤ 1/4 := by
  have hset : MeasurableSet {p : ℝ × ℝ | p ∈ triangle ∧ p.1 ≤ 1/4} :=
    triangle_measurable.inter (measurableSet_le measurable_fst measurable_const)
  apply (ae_map_iff measurable_stripeReflectPair.aemeasurable hset).mpr
  filter_upwards [explicit_stripe_density_ae] with p hp
  obtain ⟨ht, hgap, hu, hf⟩ := LEANCEX2.stripe_support hp
  exact ⟨⟨by dsimp [stripeReflectPair]; linarith,
    by dsimp [stripeReflectPair]; linarith,
    by dsimp [stripeReflectPair]; linarith⟩, by dsimp [stripeReflectPair]; linarith⟩

private theorem stripe_reflected_prefix_plateau {a l : ℝ} (ha₀ : a ≤ 1/16) (hl₀ : l-a ≤ 1/16) :
    ∀ t ∈ Ioc (1/2-a) (1/2-a+l), |t-1/2| ≤ 1/16 := by
  intro t ht
  exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem stripe_reflected_local_levels {a l : ℝ} (ha : 0 ≤ a) (ha₀ : a ≤ 1/16)
    (hl₀ : l-a ≤ 1/16) {p : ℝ × ℝ} (hp : p.1 ≤ 1/4)
    (ht : p.2 ∈ Ioc (1/2-a) (1/2-a+l)) :
    let w := (p.2+(1/2-2*a))/2
    1/8 ≤ w-p.1 ∧ 1/8 ≤ 1-w ∧ 0 ≤ p.2-w := by
  dsimp only
  exact ⟨by linarith [ht.1], by linarith [ht.2], by linarith [ht.1]⟩

/-- The reflected local term has a bounded second moment per stripe visit. -/
theorem stripe_reflected_local_second_moment {a l : ℝ} (ha : 0 ≤ a) (hal : a ≤ l)
    (ha₀ : a ≤ 1/16) (hl₀ : l-a ≤ 1/16) :
    let W := Ioc (1/2-a) (1/2-a+l)
    (∫⁻ o, ENNReal.ofReal (stripeReflectedLocalScore W (1/2-2*a) o ^ 2)
      ∂stripeReflectedLabeledLaw) ≤
      64 * ENNReal.ofReal (20*l^(1/10 : ℝ)/(∫ t, stripeWeight localBump t)) := by
  dsimp only
  let W := Ioc (1/2-a) (1/2-a+l)
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' W
  let x : ℝ := 1/2-2*a
  let w (p : ℝ × ℝ) := (p.2+x)/2
  let q (k : Bool) (p : ℝ × ℝ) (i : Fin 3) :=
    if k = true then S.indicator (fun p => ENNReal.ofReal (stripeReflectedOracleMark (w p) p i ^ 2)) p else 0
  have hS : MeasurableSet S := measurable_snd measurableSet_Ioc
  have hq (k : Bool) (i : Fin 3) : Measurable (fun p => q k p i) := by
    cases k
    · exact measurable_const
    · exact ((measurable_stripeReflectedOracleMark x i).pow_const 2).ennreal_ofReal.indicator hS
  rw [stripe_reflected_pair_lintegral
    ((measurable_stripeReflectedLocalScore (W := W) measurableSet_Ioc x).pow_const 2).ennreal_ofReal hq
    (by
      intro k v i
      by_cases hk : k = true <;> by_cases hv : (visitPair v).2 ∈ W <;>
        simp [stripeReflectedLocalScore, q, hk, hv, S, w])]
  have hz : (∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i)*q false p i
      ∂triangleMeasure) = 0 := by simp [q]
  rw [hz, zero_add]
  have hbound : (∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i)*q true p i
      ∂stripeReflectedPairs) ≤ ∫⁻ p in S, (64 : ℝ≥0∞) ∂stripeReflectedPairs := by
    rw [← lintegral_indicator hS]
    apply lintegral_mono_ae
    filter_upwards [stripe_reflected_pairs_geometry] with p hp
    by_cases hs : p ∈ S
    · have hmass (i : Fin 3) := stripeTrueMarkMass_nonneg hp.1 i
      have he : (∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i)*q true p i) =
          ENNReal.ofReal (∑ i : Fin 3, stripeTrueMarkMass p i*stripeReflectedOracleMark (w p) p i^2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hmass i) (sq_nonneg _))]
        exact Finset.sum_congr rfl fun i _ => by
          simp [q, hs, ENNReal.ofReal_mul (hmass i)]
      have hh := stripe_reflected_local_levels ha ha₀ hl₀ hp.2 hs
      rw [he, indicator_of_mem hs, ← ENNReal.ofReal_ofNat 64]
      exact ENNReal.ofReal_le_ofReal (stripe_reflected_oracle_mark_second_moment p hp.1.1.le
        hp.1.2.1.le hp.1.2.2.le hh.1 hh.2.1)
    · simp [q, hs]
  rw [show S = Prod.snd ⁻¹' W from rfl,
    stripe_reflected_prefix_lintegral measurableSet_Ioc (stripe_reflected_prefix_plateau ha₀ hl₀)
      measurable_const, setLIntegral_const] at hbound
  exact (mul_le_of_le_one_left' (by norm_num : ENNReal.ofReal (2/3 : ℝ) ≤ 1)).trans
    (hbound.trans (mul_le_mul_left' (stripe_prefix_mass_le ha hal ha₀ hl₀) _))

private theorem stripe_reflected_integrable_of_square {g : LabeledObservation → ℝ}
    (hg : Measurable g) (h : (∫⁻ o, ENNReal.ofReal (g o^2) ∂stripeReflectedLabeledLaw) < ∞) :
    Integrable g stripeReflectedLabeledLaw := by
  apply (integrable_map_measure hg.aestronglyMeasurable measurable_stripeReflectLabeled.aemeasurable).mpr
  apply integrable_stripe_score_of_second_moment (hg.comp measurable_stripeReflectLabeled)
  simpa only [stripeReflectedLabeledLaw, lintegral_map (hg.pow_const 2).ennreal_ofReal
    measurable_stripeReflectLabeled] using h

/-- The baseline scores retain their previous signed mean in the reflected law. -/
theorem stripe_reflected_base_mean_lower {a c b : ℝ} (hac : a ≤ c) (hb : 0 < b) (hb₁ : b ≤ 1)
    {w : ℝ → ℝ} (hwm : Measurable w)
    (hW : ∀ t ∈ Ioc a c, |t-1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc a c, w t ∈ Icc (1/4) (3/4) ∧ w t ≤ t ∧ t-w t ≤ b/4) :
    -(2*b*(c-a)) ≤ ∫ o, stripeLabeledBaseScore (Ioc a c) b w o ∂stripeReflectedLabeledLaw := by
  let W := Ioc a c
  let q := fun (k : Bool) p i => if k = false then stripeBaseMarkScore W b w p i else 0
  have hg := measurable_stripeLabeledBaseScore (W := W) measurableSet_Ioc b hwm
  have hlevel (t : ℝ) (ht : t ∈ W) : w t ∈ Icc (1/4) (3/4) ∧ |t-w t| ≤ b/4 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hw t ht).2.1)]
    exact ⟨(hw t ht).1, (hw t ht).2.2⟩
  have hj := stripe_reflected_integrable_of_square hg
    ((stripe_reflected_base_second_moment hac hb hb₁ hwm hW hlevel).trans_lt ENNReal.ofReal_lt_top)
  have hi := integrable_stripe_score_of_second_moment hg
    ((stripe_labeled_base_second_moment hac hb hb₁ hwm hW hlevel).trans_lt ENNReal.ofReal_lt_top)
  have hq (k : Bool) (i : Fin 3) : Measurable (fun p => q k p i) := by
    cases k
    · exact measurable_stripeBaseMarkScore measurableSet_Ioc b hwm i
    · exact measurable_const
  have h := stripe_labeled_base_mean_lower hac hb hb₁ hwm hW hw
  rw [stripe_labeled_pair_integral hg hi hq (fun _ _ _ => rfl)] at h
  rw [stripe_reflected_pair_integral hg hj hq (fun _ _ _ => rfl)]
  simpa [q] using h

/-- The reflected retained score combines the same baseline with the
singular term on the second visit. -/
def stripeReflectedOracleScore (W : Set ℝ) (b x : ℝ) (o : LabeledObservation) : ℝ :=
  stripeLabeledBaseScore W b (fun t => (t+x)/2) o + stripeReflectedLocalScore W x o

theorem measurable_stripeReflectedOracleScore {W : Set ℝ} (hW : MeasurableSet W) (b x : ℝ) :
    Measurable (stripeReflectedOracleScore W b x) :=
  (measurable_stripeLabeledBaseScore hW b ((measurable_id.add_const x).div_const 2)).add
    (measurable_stripeReflectedLocalScore hW x)

/-- The raw second moment adds the contributions of the two labels. -/
theorem stripe_reflected_labeled_oracle_second_moment {a l b : ℝ}
    (ha : 0 ≤ a) (hal : a ≤ l) (ha₀ : a ≤ 1/16) (hl₀ : l-a ≤ 1/16)
    (hb : 0 < b) (hb₁ : b ≤ 1)
    (hW : ∀ t ∈ Ioc (1/2-a) (1/2-a+l), |t-1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc (1/2-a) (1/2-a+l), (t-(1/2-2*a))/2 ≤ b/4) :
    let W := Ioc (1/2-a) (1/2-a+l)
    (∫⁻ o, ENNReal.ofReal (stripeReflectedOracleScore W b (1/2-2*a) o ^ 2)
      ∂stripeReflectedLabeledLaw) ≤
      ENNReal.ofReal (l*(32+8*Real.log (1/(b/2)))) +
        64*ENNReal.ofReal (20*l^(1/10 : ℝ)/(∫ t, stripeWeight localBump t)) := by
  dsimp only
  let W := Ioc (1/2-a) (1/2-a+l)
  let x : ℝ := 1/2-2*a
  let w : ℝ → ℝ := fun t => (t+x)/2
  have hwm : Measurable w := (measurable_id.add_const x).div_const 2
  have hlevels (t : ℝ) (ht : t ∈ W) : w t ∈ Icc (1/4) (3/4) ∧ |t-w t| ≤ b/4 := by
    obtain ⟨hlevel, hlow, hhigh⟩ := stripe_oracle_trial_levels ha ha₀ hl₀ ht
    rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
    exact ⟨hlevel, hhigh.trans (hw t ht)⟩
  have hbase := stripe_reflected_base_second_moment (show 1/2-a ≤ 1/2-a+l by linarith)
    hb hb₁ hwm hW hlevels
  rw [show 1/2-a+l-(1/2-a) = l by ring] at hbase
  have he (o : LabeledObservation) :
      ENNReal.ofReal (stripeReflectedOracleScore W b x o ^ 2) =
        ENNReal.ofReal (stripeLabeledBaseScore W b w o ^ 2) +
          ENNReal.ofReal (stripeReflectedLocalScore W x o ^ 2) := by
    cases h : o.1 <;> simp [stripeReflectedOracleScore, stripeLabeledBaseScore, stripeReflectedLocalScore, h, w]
  rw [lintegral_congr he, lintegral_add_right _
    ((measurable_stripeReflectedLocalScore measurableSet_Ioc x).pow_const 2).ennreal_ofReal]
  exact add_le_add hbase (stripe_reflected_local_second_moment ha hal ha₀ hl₀)

private theorem stripe_reflected_displacement_integral {a l : ℝ} (ha : 0 < a) (hal : a ≤ l)
    (ha₀ : a ≤ 1/16) (hl₀ : l-a ≤ 1/16) :
    let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioc (1/2-a) (1/2-a+l)
    ENNReal.ofReal (l*l^(1/10 : ℝ)/8/(∫ t, stripeWeight localBump t)) ≤
      ∫⁻ p in S, ENNReal.ofReal ((p.2-(1/2-2*a))/2) ∂stripeReflectedPairs := by
  dsimp only
  let W := Ioc (1/2-a) (1/2-a+l)
  let e : ℝ → ℝ := fun t => (t-(1/2-2*a))/2
  let d : ℝ → ℝ := fun t => stripeWeight localBump t / (∫ u, stripeWeight localBump u)
  have hdm (t : ℝ) : 0 ≤ d t := div_nonneg
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) localBump.nonneg) stripe_normalizer_pos.le
  have hEc : Continuous e := (continuous_id.sub continuous_const).div_const 2
  have hdr := (local_weight_integrable.div_const (∫ u, stripeWeight localBump u))
  have hd : Measurable d := (stripeWeight_measurable localBump.continuous.measurable).div_const _
  have hi : IntegrableOn (fun t => e t*d t) W :=
    IntegrableOn.continuousOn_mul_of_subset hEc.continuousOn hdr.integrableOn isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict W] fun t => e t*d t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => (mul_nonneg
      (by dsimp [e]; linarith [ht.1]) (hdm t))
  have he := (stripe_reflected_prefix_lintegral (W := W) measurableSet_Ioc
    (stripe_reflected_prefix_plateau ha₀ hl₀) hEc.measurable.ennreal_ofReal)
  rw [he, ← setLIntegral_map measurableSet_Ioc hEc.measurable.ennreal_ofReal measurable_fst,
    explicitStripe_fst_map, setLIntegral_withDensity_eq_setLIntegral_mul _ hd.ennreal_ofReal
      hEc.measurable.ennreal_ofReal measurableSet_Ioc]
  have hprod (t : ℝ) : ENNReal.ofReal (d t) * ENNReal.ofReal (e t) = ENNReal.ofReal (e t*d t) := by
    rw [mul_comm, ENNReal.ofReal_mul' (hdm t)]
  change _ ≤ ∫⁻ t in W, ENNReal.ofReal (d t) * ENNReal.ofReal (e t)
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg]
  apply ENNReal.ofReal_le_ofReal
  have h := LEANCEX.normalizedStripe_prefix_drift ha hal ha₀ hl₀
  rw [intervalIntegral.integral_of_le (by linarith : (1/2 : ℝ)-a ≤ 1/2-a+l)] at h
  exact h

/-- The reflected local mean pays at least the same prefix drift as the
original local mean because the reflected marginal agrees on the plateau. -/
theorem stripe_reflected_local_mean_lower {a l : ℝ} (ha : 0 < a) (hal : a ≤ l)
    (ha₀ : a ≤ 1/16) (hl₀ : l-a ≤ 1/16) :
    let W := Ioc (1/2-a) (1/2-a+l)
    (2/3 : ℝ)*(l*l^(1/10 : ℝ)/8/(∫ t, stripeWeight localBump t)) ≤
      ∫ o, stripeReflectedLocalScore W (1/2-2*a) o ∂stripeReflectedLabeledLaw := by
  dsimp only
  let W := Ioc (1/2-a) (1/2-a+l)
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' W
  let x : ℝ := 1/2-2*a
  let w := fun p : ℝ × ℝ => (p.2+x)/2
  let f : ℝ × ℝ → ℝ := fun p => (p.2-w p)*(1/(w p-p.1)+1/(1-w p))
  let q (k : Bool) (p : ℝ × ℝ) (i : Fin 3) :=
    if k = true then S.indicator (fun p => stripeReflectedOracleMark (w p) p i) p else 0
  have hS : MeasurableSet S := measurable_snd measurableSet_Ioc
  have hq (k : Bool) (i : Fin 3) : Measurable (fun p => q k p i) := by
    cases k
    · exact measurable_const
    · exact (measurable_stripeReflectedOracleMark x i).indicator hS
  have hg := measurable_stripeReflectedLocalScore (W := W) measurableSet_Ioc x
  have hgi := stripe_reflected_integrable_of_square hg
    ((stripe_reflected_local_second_moment ha.le hal ha₀ hl₀).trans_lt
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top))
  rw [stripe_reflected_pair_integral hg hgi hq (by
    intro k v i
    by_cases hk : k = true <;> by_cases hv : (visitPair v).2 ∈ W <;>
      simp [stripeReflectedLocalScore, q, hk, hv, S, w])]
  have hz : (∫ p, ∑ i : Fin 3, stripeTrueMarkMass p i*q false p i ∂triangleMeasure) = 0 := by
    simp [q]
  rw [hz, zero_add]
  have he : (∫ p, ∑ i : Fin 3, stripeTrueMarkMass p i*q true p i ∂stripeReflectedPairs) =
      ∫ p in S, f p ∂stripeReflectedPairs := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [stripe_reflected_pairs_geometry] with p hp
    by_cases hs : p ∈ S
    · have ⟨h₁,h₂,_⟩ := stripe_reflected_local_levels ha.le ha₀ hl₀ hp.2 hs
      change 1/8 ≤ w p-p.1 at h₁
      change 1/8 ≤ 1-w p at h₂
      simp only [q, if_true, hs, indicator_of_mem]
      exact stripe_reflected_oracle_mark_mean p (by linarith) (by linarith)
    · simp [q, hs]
  rw [he]
  have hwm : Measurable w := (measurable_snd.add_const x).div_const 2
  have hfm : Measurable f := (measurable_snd.sub hwm).mul
    ((measurable_const.div (hwm.sub measurable_fst)).add
      (measurable_const.div (measurable_const.sub hwm)))
  have hfb : ∀ᵐ p ∂stripeReflectedPairs.restrict S, (p.2-x)/2 ≤ f p ∧ f p ≤ 16 ∧ 0 ≤ f p := by
    filter_upwards [ae_restrict_mem (μ := stripeReflectedPairs) hS,
      ae_restrict_of_ae stripe_reflected_pairs_geometry] with p hs hp
    have htri : 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 := hp.1
    have ⟨h₁,h₂,h₃⟩ := stripe_reflected_local_levels ha.le ha₀ hl₀ hp.2 hs
    change 1/8 ≤ w p-p.1 at h₁
    change 1/8 ≤ 1-w p at h₂
    change 0 ≤ p.2-w p at h₃
    have h₁pos : 0 < w p-p.1 := by linarith
    have h₂pos : 0 < 1-w p := by linarith
    have hl : 1 ≤ 1/(1-w p) := (le_div_iff₀ h₂pos).mpr (by linarith)
    have hsum : 1 ≤ 1/(w p-p.1)+1/(1-w p) := hl.trans (le_add_of_nonneg_left (by positivity))
    have heq : (p.2-x)/2 = p.2-w p := by dsimp [w]; ring
    have hu : 1/(w p-p.1)+1/(1-w p) ≤ 16 :=
      (add_le_add ((div_le_iff₀ h₁pos).mpr (by linarith : 1 ≤ 8*(w p-p.1)))
        ((div_le_iff₀ h₂pos).mpr (by linarith : 1 ≤ 8*(1-w p)))).trans_eq (by norm_num)
    rw [heq]
    exact ⟨le_mul_of_one_le_right h₃ hsum,
      (mul_le_mul (show p.2-w p ≤ 1 by linarith [htri.1, htri.2.2]) hu
        (zero_le_one.trans hsum) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul 16),
      mul_nonneg h₃ (add_nonneg (by positivity) (by positivity))⟩
  letI : IsProbabilityMeasure explicitStripe := LEANCEX.explicitStripe_probability
  letI : IsProbabilityMeasure stripeReflectedPairs :=
    isProbabilityMeasure_map measurable_stripeReflectPair.aemeasurable
  have hfi : IntegrableOn f S stripeReflectedPairs := Integrable.of_mem_Icc 0 16 hfm.aemeasurable
    (hfb.mono fun _ h => ⟨h.2.2,h.2.1⟩)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := (stripe_reflected_displacement_integral ha hal ha₀ hl₀).trans
    (lintegral_mono_ae (hfb.mono fun _ h => ENNReal.ofReal_le_ofReal h.1))
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (hfb.mono fun _ h => h.2.2)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (hfb.mono fun _ h => h.2.2))).mp h

/-- Both labeled components contribute to the signed mean with the same
lower bound used in the original orientation. -/
theorem stripe_reflected_labeled_oracle_mean_lower {a l b : ℝ}
    (ha : 0 < a) (hal : a ≤ l) (ha₀ : a ≤ 1/16) (hl₀ : l-a ≤ 1/16)
    (hb : 0 < b) (hb₁ : b ≤ 1)
    (hW : ∀ t ∈ Ioc (1/2-a) (1/2-a+l), |t-1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc (1/2-a) (1/2-a+l), (t-(1/2-2*a))/2 ≤ b/4) :
    let W := Ioc (1/2-a) (1/2-a+l)
    (2/3 : ℝ)*(l*l^(1/10 : ℝ)/8/(∫ t, stripeWeight localBump t))-2*b*l ≤
      ∫ o, stripeReflectedOracleScore W b (1/2-2*a) o ∂stripeReflectedLabeledLaw := by
  dsimp only
  let W := Ioc (1/2-a) (1/2-a+l)
  let x : ℝ := 1/2-2*a
  let w : ℝ → ℝ := fun t => (t+x)/2
  have hac : 1/2-a ≤ 1/2-a+l := by linarith
  have hwm : Measurable w := (measurable_id.add_const x).div_const 2
  have hlevels (t : ℝ) (ht : t ∈ W) : w t ∈ Icc (1/4) (3/4) ∧ w t ≤ t ∧ t-w t ≤ b/4 := by
    obtain ⟨h₁,h₂,h₃⟩ := stripe_oracle_trial_levels ha.le ha₀ hl₀ ht
    exact ⟨h₁,h₂,h₃.trans (hw t ht)⟩
  have hbase := stripe_reflected_base_mean_lower hac hb hb₁ hwm hW hlevels
  rw [show 1/2-a+l-(1/2-a) = l by ring] at hbase
  have hb₂ := stripe_reflected_base_second_moment hac hb hb₁ hwm hW (fun t ht =>
    ⟨(hlevels t ht).1, by simpa only [abs_of_nonneg (sub_nonneg.mpr (hlevels t ht).2.1)]
      using (hlevels t ht).2.2⟩)
  have hbI := stripe_reflected_integrable_of_square
    (measurable_stripeLabeledBaseScore measurableSet_Ioc b hwm) (hb₂.trans_lt ENNReal.ofReal_lt_top)
  have hlI := stripe_reflected_integrable_of_square (measurable_stripeReflectedLocalScore measurableSet_Ioc x)
    ((stripe_reflected_local_second_moment ha.le hal ha₀ hl₀).trans_lt
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top))
  change _ ≤ ∫ o, stripeLabeledBaseScore W b w o + stripeReflectedLocalScore W x o ∂stripeReflectedLabeledLaw
  rw [integral_add hbI hlI]
  linarith [stripe_reflected_local_mean_lower ha hal ha₀ hl₀]

end
end GW.LEANFULLB
