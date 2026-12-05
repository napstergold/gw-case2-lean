import GW.LEANQR.Population
import GW.LEANQR.Quadratic

/-! From the actual marked-law mean to the signed annular tilt. -/

open MeasureTheory Set Filter
open scoped Interval Topology ENNReal

namespace GW.LEANQR

open LEANMIX LEANG1 LEANBRK LEANBRK2

noncomputable section

private def chart (upper : Bool) (y : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  let tr := (Homeomorph.addLeft y).toMeasurableEquiv
  if upper then
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((Homeomorph.neg ℝ).toMeasurableEquiv.trans tr)).trans MeasurableEquiv.prodComm
  else (MeasurableEquiv.refl ℝ).prodCongr tr

private theorem chart_left (y : ℝ) (p : ℝ × ℝ) : chart true y p = (y - p.2, p.1) := by
  change (y + -p.2, p.1) = _
  rw [sub_eq_add_neg]

private theorem chart_right (y : ℝ) (p : ℝ × ℝ) : chart false y p = (p.1, y + p.2) := rfl

private theorem chart_volume (upper : Bool) (y : ℝ) :
    MeasurePreserving (chart upper y) volume volume := by
  rw [Measure.volume_eq_prod]
  have htr := measurePreserving_add_left (volume : Measure ℝ) y
  cases upper
  · exact (MeasurePreserving.id _).prod htr
  · exact Measure.measurePreserving_swap.comp ((MeasurePreserving.id _).prod
      (htr.comp (Measure.measurePreserving_neg volume)))

private theorem chart_mem (upper : Bool) {y t d b D : ℝ}
    (hL : 0 < y-D) (hR : y+D < 1) (ht : |t-y| < b) (hd : d ∈ Icc b D) :
    chart upper y (t,d) ∈ orderedTriangle 0 1 := by
  have ht' := abs_lt.mp ht
  cases upper
  · change (0 < t ∧ t < 1) ∧ (0 < y+d ∧ y+d < 1) ∧ t < y+d
    exact ⟨⟨by linarith [hd.1, hd.2], by linarith [hd.1, hd.2]⟩,
      ⟨⟨by linarith [hd.1, hd.2], by linarith [hd.2]⟩, by linarith [hd.1]⟩⟩
  · change (0 < y + -d ∧ y + -d < 1) ∧ (0 < t ∧ t < 1) ∧ y + -d < t
    exact ⟨⟨by linarith [hd.2], by linarith [hd.1, hd.2]⟩,
      ⟨⟨by linarith [hd.1, hd.2], by linarith [hd.1, hd.2]⟩, by linarith [hd.1]⟩⟩

/-- The linear score on one oriented half of the annulus, with the same
local half-open cut and closed partner mask as the bracketing scores. -/
def annulusSide (upper : Bool) (y a c b D : ℝ) (F : ℝ → ℝ) (o : Observation) : ℝ :=
  let v := (visits upper o).2
  if o.2 = 1 ∧ (visits upper o).1 ∈ Ioc a c ∧ |v-y| ∈ Icc b D then
    (F v - v) / |v-y|^2
  else 0

private theorem annulusSide_measurable (upper : Bool) (y a c b D : ℝ)
    {F : ℝ → ℝ} (hF : Measurable F) : Measurable (annulusSide upper y a c b D F) := by
  have hu := (measurable_visits upper).fst
  have hv := (measurable_visits upper).snd
  have hd := (hv.sub_const y).abs
  exact ((hF.comp hv).sub hv |>.div (hd.pow_const 2)).ite
    ((measurableSet_eq_fun measurable_snd measurable_const).inter
      ((hu measurableSet_Ioc).inter (hd measurableSet_Icc))) measurable_const

private theorem annulusSide_bound (upper : Bool) {y a c b D m : ℝ}
    {F : ℝ → ℝ} (hb : 0 < b) (hm : 0 ≤ m)
    (hfit : ∀ v, |v-y| ∈ Icc b D → |F v-v| ≤ m) (o : Observation) :
    |annulusSide upper y a c b D F o| ≤ m / b^2 := by
  unfold annulusSide
  dsimp only
  split
  next h =>
    rw [abs_div, abs_of_nonneg (sq_nonneg |(visits upper o).2-y|)]
    exact div_le_div₀ hm (hfit _ h.2.2) (pow_pos hb 2)
      (pow_le_pow_left₀ hb.le h.2.2.1 2)
  next => simpa only [abs_zero] using div_nonneg hm (sq_nonneg b)

/-- The true population mean in each orientation is a radial rectangle
integral. The two changes of variables both preserve Lebesgue measure. -/
theorem annulus_side_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (upper : Bool) {y a c b D m : ℝ} (hb : 0 < b) (hm : 0 ≤ m)
    {F : ℝ → ℝ} (hF : Measurable F)
    (hfit : ∀ v, |v-y| ∈ Icc b D → |F v-v| ≤ m)
    (hlocal : ∀ t ∈ Ioc a c, |t-y| < b)
    (hL : 0 < y-D) (hR : y+D < 1) :
    let partner (d : ℝ) := if upper then y-d else y+d
    (∫ o, annulusSide upper y a c b D F o ∂observationLaw μ id) =
      ∫ p in Ioc a c ×ˢ Icc b D, (J (chart upper y p) *
        ((chart upper y p).2 - (chart upper y p).1)) *
          ((F (partner p.2) - partner p.2) / p.2^2) := by
  classical
  let U := Ioc a c
  let V := Icc b D
  let A := U ×ˢ V
  let T := chart upper y
  let S := T.symm ⁻¹' A
  let g (p : ℝ × ℝ) := S.indicator
    (fun q => (F (orient upper q).2 - (orient upper q).2) / |(orient upper q).2-y|^2) p
  have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Icc
  have hS : MeasurableSet S := T.symm.measurable hA
  have ho : Measurable (fun q : ℝ × ℝ => (orient upper q).2) := by
    cases upper
    · exact measurable_snd
    · exact measurable_fst
  have hg : Measurable g :=
    (((hF.comp ho).sub ho).div ((ho.sub_const y).abs.pow_const 2)).indicator hS
  have hmem (p : ℝ × ℝ) (hp : p ∈ orderedTriangle 0 1) : p ∈ S ↔
      (orient upper p).1 ∈ U ∧ |(orient upper p).2-y| ∈ V := by
    obtain ⟨q, rfl⟩ := T.surjective p
    change T.symm (T q) ∈ A ↔ _
    rw [T.symm_apply_apply]
    have hrad : ∀ q : ℝ × ℝ, q.1 ∈ U →
        q.1 < y+q.2 ∨ y-q.2 < q.1 → |q.2| ∈ V → 0 ≤ q.2 := by
      intro q hq hord hd
      by_contra! h
      rw [abs_of_neg h] at hd
      have ht := abs_lt.mp (hlocal _ hq)
      rcases hord with ho | ho <;> linarith [hd.1]
    cases upper
    · change q ∈ A ↔ q.1 ∈ U ∧ |y+q.2-y| ∈ V
      rw [show y+q.2-y=q.2 by ring]
      exact ⟨fun h => ⟨h.1, by simpa only [abs_of_nonneg (hb.le.trans h.2.1)] using h.2⟩,
        fun ⟨hu, hV⟩ => ⟨hu, by
          rwa [abs_of_nonneg (hrad q hu (Or.inl hp.2.2) hV)] at hV⟩⟩
    · change q ∈ A ↔ q.1 ∈ U ∧ |y+ -q.2-y| ∈ V
      rw [show y+ -q.2-y= -q.2 by ring, abs_neg]
      exact ⟨fun h => ⟨h.1, by simpa only [abs_of_nonneg (hb.le.trans h.2.1)] using h.2⟩,
        fun ⟨hu, hV⟩ => ⟨hu, by
          rwa [abs_of_nonneg (hrad q hu (Or.inr (by
            have h := hp.2.2
            change y + -q.2 < q.1 at h
            linarith)) hV)] at hV⟩⟩
  have htriS : S ⊆ orderedTriangle 0 1 := by
    intro p hp
    obtain ⟨q, rfl⟩ := T.surjective p
    have hq : q ∈ A := by simpa [S] using hp
    exact chart_mem upper hL hR (hlocal _ hq.1) hq.2
  have hag (o : Observation) :
      annulusSide upper y a c b D F o = if o.2 = 1 then g (visitPair o.1) else 0 := by
    have htri : visitPair o.1 ∈ orderedTriangle 0 1 :=
      ⟨o.1.property.2 0, o.1.property.2 1, o.1.property.1 (by decide)⟩
    by_cases hm' : o.2 = 1
    · rw [if_pos hm']
      by_cases hs : visitPair o.1 ∈ S
      · have hp := (hmem _ htri).mp hs
        have hgood : o.2 = 1 ∧ (visits upper o).1 ∈ Ioc a c ∧
            |(visits upper o).2-y| ∈ Icc b D := ⟨hm', hp.1, hp.2⟩
        unfold annulusSide
        rw [if_pos hgood]
        simp only [g, indicator_of_mem hs, visits]
      · have hbad : ¬ (o.2 = 1 ∧ (visits upper o).1 ∈ Ioc a c ∧
            |(visits upper o).2-y| ∈ Icc b D) :=
          fun hp => hs ((hmem _ htri).mpr hp.2)
        unfold annulusSide
        rw [if_neg hbad]
        simp only [g, indicator_of_not_mem hs]
    · simp [annulusSide, hm']
  have hC (v : Schedule 1) : |g (visitPair v)| ≤ m/b^2 := by
    rw [← show annulusSide upper y a c b D F (v, 1) = g (visitPair v) from
      by simpa only [if_pos rfl] using hag (v, 1)]
    exact annulusSide_bound upper hb hm hfit _
  simp_rw [hag]
  rw [middle_integral μ hJ hμ hg (div_nonneg hm (sq_nonneg b)) hC]
  let H (p : ℝ × ℝ) := J p * (p.2-p.1) *
    ((F (orient upper p).2 - (orient upper p).2) / |(orient upper p).2-y|^2)
  have hex : EqOn (fun p => (Real.toNNReal (J p) : ℝ) * ((p.2-p.1)*g p))
      (S.indicator H) (orderedTriangle 0 1) := by
    intro p ht
    change (Real.toNNReal (J p) : ℝ) * ((p.2-p.1)*g p) = S.indicator H p
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, Real.coe_toNNReal _ (hJ₀ _ ht)]
      simp only [g, indicator_of_mem hp, H]
      ring
    · simp [g, hp]
  rw [setIntegral_congr_fun (by
    exact (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd)))
      hex, integral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.mpr htriS]
  rw [← (chart_volume upper y).setIntegral_preimage_emb T.measurableEmbedding H S]
  have hpre : T ⁻¹' S = A := by ext p; simp [S]
  rw [hpre]
  apply setIntegral_congr_fun hA
  intro p hp
  have hd : 0 ≤ p.2 := hb.le.trans hp.2.1
  cases upper
  · simp [H, T, chart_right, orient, show y+p.2-y=p.2 by ring, abs_of_nonneg hd]
  · simp [H, T, chart_left, orient, show y-p.2-y= -p.2 by ring, abs_neg, abs_of_nonneg hd]

#print axioms annulus_side_mean

/-- Extend the ordered design to the two radial sides of a row. -/
def symmetricRow (J : ℝ × ℝ → ℝ) (t v : ℝ) : ℝ :=
  J (min t v, max t v)

/-- The folded signed tilt is the leading term of the actual marked-law
mean. The signed integrals from the two orientations have the same sign
convention and are added before taking absolute values. -/
theorem annulus_population_tilt (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y a c b D δ m K M : ℝ} (hac : a ≤ c) (hb : 0 < b) (hD : b ≤ D)
    (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hL : 0 < y-D) (hR : y+D < 1)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hJreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1,
      |J p-J q| ≤ K * dist p q)
    {F : ℝ → ℝ} (hF : Measurable F)
    (hfit : ∀ v, |v-y| ∈ Icc b D → |F v-v| ≤ m)
    (hlocal : ∀ t ∈ Ioc a c, |t-y| < b ∧ |t-y| ≤ δ) :
    |(∫ o, annulusSide false y a c b D F o + annulusSide true y a c b D F o
        ∂observationLaw μ id) -
      (c-a) * LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D b| ≤
      2 * (c-a) * ((K+M) * δ * m / b) := by
  let part (upper : Bool) (d : ℝ) := if upper then y-d else y+d
  let k (upper : Bool) (p : ℝ × ℝ) :=
    J (chart upper y p) * ((chart upper y p).2 - (chart upper y p).1)
  let row (upper : Bool) (d : ℝ) := symmetricRow J y (part upper d)
  let e (upper : Bool) (d : ℝ) := F (part upper d) - part upper d
  have hpart (upper : Bool) : Measurable (part upper) := by
    cases upper
    · exact measurable_const.add measurable_id
    · exact measurable_const.sub measurable_id
  have hdist (upper : Bool) {d : ℝ} (hd : 0 ≤ d) : |part upper d-y| = d := by
    cases upper
    · change |y+d-y| = d
      rw [show y+d-y=d by ring, abs_of_nonneg hd]
    · change |y-d-y| = d
      rw [show y-d-y= -d by ring, abs_neg, abs_of_nonneg hd]
  have hrow (upper : Bool) : Measurable (row upper) :=
    hJ.comp ((measurable_const.min (hpart upper)).prodMk (measurable_const.max (hpart upper)))
  have he (upper : Bool) : Measurable (e upper) := (hF.comp (hpart upper)).sub (hpart upper)
  have hfit' (upper : Bool) (d : ℝ) (hd : d ∈ Icc b D) : |e upper d| ≤ m := by
    apply hfit
    rwa [hdist upper (hb.le.trans hd.1)]
  have hy : |y-y| < b := by simpa using hb
  have hfreeze (upper : Bool) {d : ℝ} (hd : d ∈ Icc b D) :
      row upper d = J (chart upper y (y,d)) := by
    have hd₀ := hb.le.trans hd.1
    cases upper
    · simp [row, part, symmetricRow, chart_right, min_eq_left (show y ≤ y+d by linarith),
        max_eq_right (show y ≤ y+d by linarith)]
    · simp [row, part, symmetricRow, chart_left, min_eq_right (show y-d ≤ y by linarith),
        max_eq_left (show y-d ≤ y by linarith)]
  have hrowBd (upper : Bool) {d : ℝ} (hd : d ∈ Icc b D) : |row upper d| ≤ M := by
    rw [hfreeze upper hd]
    exact hJM _ (chart_mem upper hL hR hy hd)
  have hFrozen (upper : Bool) :
      IntegrableOn (fun d => row upper d * e upper d / d) (Icc b D) := by
    apply ((integrableOn_const (C := M*m/b)).2 (Or.inr measure_Icc_lt_top)).mono'
      (((hrow upper).mul (he upper)).div measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := b) (b := D))] with d hd
    change |row upper d * e upper d / d| ≤ _
    rw [abs_div, abs_mul, abs_of_pos (hb.trans_le hd.1)]
    exact div_le_div₀ (mul_nonneg hM hm)
      (mul_le_mul (hrowBd upper hd) (hfit' upper d hd) (abs_nonneg _) hM) hb hd.1
  have hdefect (upper : Bool) (p : ℝ × ℝ) (hp : p ∈ Ioc a c ×ˢ Icc b D) :
      |k upper p - row upper p.2 * p.2| ≤ (K+M)*δ := by
    let q := chart upper y p
    let q₀ := chart upper y (y,p.2)
    let gap := q.2-q.1
    have ht := hlocal _ hp.1
    have hq : q ∈ orderedTriangle 0 1 := chart_mem upper hL hR ht.1 hp.2
    have hq₀ : q₀ ∈ orderedTriangle 0 1 := chart_mem upper hL hR hy hp.2
    have h1 : |gap| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hq.2.2.le)]
      linarith [hq.1.1, hq.2.1.2]
    have h2 : |gap-p.2| = |p.1-y| := by
      cases upper
      · change |((y+p.2)-p.1)-p.2| = _
        rw [show ((y+p.2)-p.1)-p.2 = -(p.1-y) by ring, abs_neg]
      · change |(p.1-(y + -p.2))-p.2| = _
        rw [show (p.1-(y + -p.2))-p.2 = p.1-y by ring]
    have h3 : dist q q₀ = |p.1-y| := by
      cases upper
      · change max (dist p.1 y) (dist (y+p.2) (y+p.2)) = _
        rw [dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
      · change max (dist (y + -p.2) (y + -p.2)) (dist p.1 y) = _
        rw [dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
    have hj : |J q - row upper p.2| ≤ K * δ := by
      rw [hfreeze upper hp.2]
      exact (hJreg _ hq _ hq₀).trans (by rw [h3]; exact mul_le_mul_of_nonneg_left ht.2 hK)
    change |J q * gap - row upper p.2 * p.2| ≤ _
    rw [show J q * gap - row upper p.2 * p.2 =
      (J q - row upper p.2)*gap + row upper p.2*(gap-p.2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, h2, add_mul]
    have hp₁ := mul_le_mul hj h1 (abs_nonneg _) (mul_nonneg hK hδ)
    have hp₂ := mul_le_mul (hrowBd upper hp.2) ht.2 (abs_nonneg _) hM
    exact add_le_add (by simpa only [mul_one] using hp₁) hp₂
  have hside (upper : Bool) :
      |(∫ o, annulusSide upper y a c b D F o ∂observationLaw μ id) -
        (c-a) * (∫ d in b..D, row upper d * e upper d / d)| ≤
      (c-a) * ((K+M)*δ*m/b) := by
    rw [annulus_side_mean μ hJ hμ hJ₀ upper hb hm hF hfit (fun t ht => (hlocal t ht).1) hL hR]
    exact radial_density_freeze hac hb hD hδ hm (add_nonneg hK hM)
      ((hJ.comp (chart upper y).measurable).mul
       ((measurable_snd.comp (chart upper y).measurable).sub
        (measurable_fst.comp (chart upper y).measurable)))
      (hrow upper) (he upper) (hFrozen upper) (hdefect upper) (hfit' upper)
  letI := observationLaw_probability μ validCDF_id
  have hI (upper : Bool) : Integrable (annulusSide upper y a c b D F) (observationLaw μ id) :=
    ⟨(annulusSide_measurable upper y a c b D hF).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (ae_of_all _ fun o => by
        rw [Real.norm_eq_abs]
        exact annulusSide_bound upper hb hm hfit o)⟩
  have hInterval (upper : Bool) :
      IntervalIntegrable (fun d => row upper d * e upper d / d) volume b D :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hD).2 (hFrozen upper)
  rw [integral_add (hI false) (hI true), LEANTILT.radialTilt]
  simp only [LEANTILT.foldedRow, add_div]
  change |(∫ o, annulusSide false y a c b D F o ∂observationLaw μ id) +
    (∫ o, annulusSide true y a c b D F o ∂observationLaw μ id) -
    (c-a) * (∫ d in b..D, row false d * e false d / d + row true d * e true d / d)| ≤ _
  rw [intervalIntegral.integral_add (hInterval false) (hInterval true), mul_add, add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hside false) (hside true)).trans_eq (by ring))

#print axioms annulus_population_tilt


private theorem oriented_visits (o : Observation) :
    (visits false o).1 < (visits false o).2 ∧
    (visits true o).2 < (visits true o).1 := by
  have h := o.1.property.1 (by decide : (0 : Fin 2) < 1)
  exact ⟨h,h⟩

private theorem other_local (upper : Bool) (o : Observation) :
    (visits (!upper) o).1 = (visits upper o).2 := by cases upper <;> rfl

/-- If the oriented partner intervals cover exactly the annulus, the
disjointified bracket score is the sum in the signed population theorem.
The equality is pointwise, including shared band endpoints. -/
theorem retainedLinear_eq_annulus {N : ℕ} (B : Fin N → RetainedBand)
    {a ℓ s t y b D : ℝ} (F : ℝ → ℝ)
    (hcut : Ioc s t ⊆ Icc a (a+ℓ))
    (hlocal : ∀ u ∈ Icc a (a+ℓ), |u-y| < b)
    (hbands : ∀ upper v, (∃ j, (B j).upper = upper ∧ v ∈ (B j).interval) ↔
      |v-y| ∈ Icc b D ∧ (if upper then v < y else y < v))
    (o : Observation) :
    retainedLinear B a ℓ s t y F o =
      annulusSide false y s t b D F o + annulusSide true y s t b D F o := by
  classical
  let good (upper : Bool) :=
    o.2 = 1 ∧ (visits upper o).1 ∈ Ioc s t ∧ |(visits upper o).2-y| ∈ Icc b D
  let linear (upper : Bool) :=
    (F (visits upper o).2 - (visits upper o).2)/|(visits upper o).2-y|^2
  have he (upper : Bool) : annulusSide upper y s t b D F o =
      if good upper then linear upper else 0 := rfl
  have hsome (upper : Bool) (h : good upper) : ∃ j, o ∈ retainedCell B a ℓ j := by
    have hu := abs_lt.mp (hlocal _ (hcut h.2.1))
    have hv := h.2.2.1
    have hside : if upper then (visits upper o).2 < y else y < (visits upper o).2 := by
      cases upper
      · change y < (visits false o).2
        by_contra! hh
        rw [abs_of_nonpos (sub_nonpos.mpr hh)] at hv
        linarith [(oriented_visits o).1, hu.1]
      · change (visits true o).2 < y
        by_contra! hh
        rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hv
        linarith [(oriented_visits o).2, hu.2]
    obtain ⟨j, hj, hv⟩ := (hbands upper _).mpr ⟨h.2.2, hside⟩
    have hbrow : o ∈ (B j).rows a ℓ := by
      refine ⟨h.1, ?_⟩
      rw [hj]
      exact ⟨hcut h.2.1, hv⟩
    have : o ∈ ⋃ j, retainedCell B a ℓ j := by
      rw [iUnion_retainedCell]
      exact mem_iUnion.mpr ⟨j, hbrow⟩
    exact mem_iUnion.mp this
  rw [he false, he true]
  by_cases h : ∃ j, o ∈ retainedCell B a ℓ j
  · obtain ⟨j,hj⟩ := h
    have hrow : o ∈ (B j).rows a ℓ := hj.1
    have hv := ((hbands (B j).upper (visits (B j).upper o).2).mp
      ⟨j,rfl,hrow.2.2⟩).1
    have hnogood : ¬ good (!(B j).upper) := by
      intro ho
      have := hlocal _ (hcut ho.2.1)
      rw [other_local] at this
      exact (not_le_of_gt this) hv.1
    unfold retainedLinear
    rw [Finset.sum_eq_single j (fun k _ hkj =>
      indicator_of_not_mem (fun hk => Set.disjoint_left.mp
        (disjoint_retainedCell B a ℓ hkj) hk hj) _)
      (fun h => (h (Finset.mem_univ j)).elim), indicator_of_mem hj]
    have hval : (B j).amplitude * (B j).score a ℓ s t y F o =
        if good (B j).upper then linear (B j).upper else 0 := by
      by_cases hc : (visits (B j).upper o).1 ∈ Ioc s t
      · rw [if_pos ⟨hrow.1,hc,hv⟩]
        exact retained_score_eq (B j) hrow hc
      · have hnone : o ∉ eligible (B j).upper (Icc a (a+ℓ)) (B j).interval ∩
            (fun x => (visits (B j).upper x).1) ⁻¹' Ioc s t := fun hm => hc hm.2
        rw [if_neg (fun h => hc h.2.1), RetainedBand.score, bandScore,
          indicator_of_not_mem hnone, mul_zero]
    rw [hval]
    cases hj' : (B j).upper
    · have hn : ¬good true := by simpa [hj'] using hnogood
      simp [hn]
    · have hn : ¬good false := by simpa [hj'] using hnogood
      simp [hn]
  · rw [if_neg (fun H => h (hsome false H)), if_neg (fun H => h (hsome true H))]
    push_neg at h
    simp [retainedLinear, h]

#print axioms retainedLinear_eq_annulus


/-- Insert the signed population cancellation after centering the bracket
score. A prefix of length at most `q*r` spends at most `q*T` on the
normalized annular tilt and the usual density-replacement rate. -/
theorem scaled_annulus_mean {n r L q len A B K M α mean tilt T : ℝ}
    (hn : 0 ≤ n) (hr : 0 < r) (hL : 0 < L) (hq : 0 ≤ q) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hlen : 0 ≤ len) (hlen' : len ≤ q*r)
    (hscale : n*r^3*L = 1)
    (hmean : let h := r * L^(1/3 : ℝ)
      |mean-len*tilt| ≤ 2*len*((K+M)*(A*h)*(B*h)/(r*L^α)))
    (htilt : |tilt/(r*L)| ≤ T) :
    |r*n*mean| ≤ q*T + 2*(K+M)*A*B*q*L^(-(1/3+α)) := by
  let h := r * L^(1/3 : ℝ)
  let b := r * L^α
  have hb : 0 < b := mul_pos hr (Real.rpow_pos_of_pos hL _)
  have hfactor : r*n*(q*r) = q/(r*L) := by
    apply (eq_div_iff (mul_pos hr hL).ne').2
    calc
      _ = q*(n*r^3*L) := by ring
      _ = q := by rw [hscale, mul_one]
  have hcoef := mul_le_mul_of_nonneg_left hlen' (mul_nonneg hr.le hn)
  have htilt' : r*n*len*|tilt| ≤ q*T := by
    calc
      _ ≤ r*n*(q*r)*|tilt| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
      _ = q*|tilt/(r*L)| := by
        rw [hfactor, abs_div, abs_of_pos (mul_pos hr hL)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htilt hq
  have herr : r*n*|mean-len*tilt| ≤ 2*(K+M)*A*B*q*L^(-(1/3+α)) := by
    have hs := (LEANP13.exterior_rate_scaling hr hL hq hscale (α := α)).1
    calc
      _ ≤ r*n*(2*len*((K+M)*(A*h)*(B*h)/b)) :=
        mul_le_mul_of_nonneg_left hmean (mul_nonneg hr.le hn)
      _ = r*n*len*(2*(K+M)*A*B*h^2/b) := by ring
      _ ≤ r*n*(q*r)*(2*(K+M)*A*B*h^2/b) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (2*(K+M)*A*B)*(n*r*(q*r)*h^2/b) := by ring
      _ = _ := by rw [hs]; ring
  rw [show r*n*mean = r*n*len*tilt + r*n*(mean-len*tilt) by ring]
  exact (abs_add_le _ _).trans (by
    simp only [abs_mul, abs_of_nonneg (mul_nonneg hr.le hn), abs_of_nonneg hr.le,
      abs_of_nonneg hn, abs_of_nonneg hlen]
    exact add_le_add htilt' herr)

#print axioms scaled_annulus_mean


/-- Assemble the error on the retained band family. The centered term is
the exact statistic bounded by LEANBRK2, and the population term is the
mean estimated by the signed annulus theorem. -/
theorem near_exterior_of_budgets {n N : ℕ} (μ : Measure Observation) (row : Sample n)
    (B : Fin N → RetainedBand) (a ℓ s t y r : ℝ) (F w : ℝ → ℝ)
    {Q : ℝ≥0∞} {C P : ℝ} (hr : 0 ≤ r)
    (hQ : ENNReal.ofReal (r * |∑ i, (retainedDifference B a ℓ s t F w (row i) -
      retainedLinear B a ℓ s t y F (row i))|) ≤ Q)
    (hC : |GW.LEANEMP.centeredCount μ row (retainedLinear B a ℓ s t y F)| ≤ C)
    (hP : |r * n * ∫ o, retainedLinear B a ℓ s t y F o ∂μ| ≤ P) :
    ENNReal.ofReal |r * ∑ i, retainedDifference B a ℓ s t F w (row i)| ≤
      Q + ENNReal.ofReal (r*C + P) := by
  let f := retainedLinear B a ℓ s t y F
  let g := retainedDifference B a ℓ s t F w
  let err := r * ∑ i, (g (row i) - f (row i))
  let center := r * GW.LEANEMP.centeredCount μ row f
  let pop := r * n * ∫ o, f o ∂μ
  have hsum : r * ∑ i, g (row i) = err + (center + pop) := by
    dsimp [err, center, pop, GW.LEANEMP.centeredCount]
    rw [Finset.sum_sub_distrib]
    ring
  have hcenter : |center| ≤ r*C := by
    rw [show center = r * GW.LEANEMP.centeredCount μ row f from rfl, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hC hr
  have herr : ENNReal.ofReal |err| ≤ Q := by
    simpa only [err, abs_mul, abs_of_nonneg hr] using hQ
  change ENNReal.ofReal |r * ∑ i, g (row i)| ≤ _
  rw [hsum]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add herr (ENNReal.ofReal_le_ofReal
    ((abs_add_le _ _).trans (add_le_add hcenter (show |pop| ≤ P from hP))))

#print axioms near_exterior_of_budgets

end
end GW.LEANQR
