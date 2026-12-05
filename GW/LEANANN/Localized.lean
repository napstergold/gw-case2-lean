import GW.LEANC3.Score
import GW.LEANL6.Cost
import GW.LEANTILT2.Annular

/-! The localized rectangle event applies to fitted thresholds inside each
parent, even when the monotone fit has jumps or repeats a fitted level. -/

open Set MeasureTheory
open scoped Interval ENNReal

namespace GW.LEANANN

private theorem upper_threshold_edge {f : ℝ → ℝ} (hf : Monotone f) (z : ℝ) :
    ∃ a ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) 1, z ≤ f x → a ≤ x) ∧
      (∀ x ∈ Ioo a 1, z ≤ f x) := by
  let S := {x ∈ Icc (0 : ℝ) 1 | z ≤ f x}
  by_cases hs : S.Nonempty
  · have hb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
    refine ⟨sInf S, ⟨le_csInf hs (fun x hx => hx.1.1), ?_⟩, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hs
      exact (csInf_le hb hx).trans hx.1.2
    · exact fun x hx hzx => csInf_le hb ⟨hx, hzx⟩
    · intro x hx
      obtain ⟨v, hv, hvx⟩ := exists_lt_of_csInf_lt hs hx.1
      exact hv.2.trans (hf hvx.le)
  · exact ⟨1, right_mem_Icc.mpr zero_le_one,
      fun x hx hzx => (hs ⟨x, hx, hzx⟩).elim,
      fun x hx => (lt_asymm hx.1 hx.2).elim⟩

/-- The intersection with two fitted upper thresholds is a marked
subrectangle of the same parent. It retains the exact boundary convention. -/
theorem fitted_threshold_subrectangle {marks : ℕ}
    (P : LEANEMP2.TaggedRectangle marks) {f g : ℝ → ℝ}
    (hf : Monotone f) (hg : Monotone g) (u v : ℝ) :
    ∃ R : LEANEMP2.TaggedRectangle marks,
      R.event = P.event ∩ {p | u ≤ f p.2.1 ∧ v ≤ g p.2.2} := by
  obtain ⟨a, ha, haOut, haIn⟩ := upper_threshold_edge hf u
  obtain ⟨c, hc, hcOut, hcIn⟩ := upper_threshold_edge hg v
  let region := P.region ∩ {p : ℝ × ℝ | u ≤ f p.1 ∧ v ≤ g p.2}
  have hregion : MeasurableSet region := P.measurable_region.inter
    ((measurableSet_le measurable_const (hf.measurable.comp measurable_fst)).inter
      (measurableSet_le measurable_const (hg.measurable.comp measurable_snd)))
  refine ⟨⟨P.tag, max P.a a, P.b, max P.c c, P.d,
    ⟨P.ha.1.trans (le_max_left _ _), max_le P.ha.2 ha.2⟩, P.hb,
    ⟨P.hc.1.trans (le_max_left _ _), max_le P.hc.2 hc.2⟩, P.hd, region, hregion,
    ?_, ?_⟩, ?_⟩
  · intro p hp
    have hx := (max_lt_iff.mp hp.1.1)
    have hy := (max_lt_iff.mp hp.2.1)
    exact ⟨P.inner ⟨⟨hx.1, hp.1.2⟩, ⟨hy.1, hp.2.2⟩⟩,
      haIn _ ⟨hx.2, hp.1.2.trans_le P.hb.2⟩,
      hcIn _ ⟨hy.2, hp.2.2.trans_le P.hd.2⟩⟩
  · intro p hp
    have h := P.outer hp.1
    exact ⟨⟨max_le h.1.1 (haOut _ ⟨P.ha.1.trans h.1.1, h.1.2.trans P.hb.2⟩ hp.2.1), h.1.2⟩,
      ⟨max_le h.2.1 (hcOut _ ⟨P.hc.1.trans h.2.1, h.2.2.trans P.hd.2⟩ hp.2.2), h.2.2⟩⟩
  · ext p
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    exact and_assoc.symm

/-- Localize the four-term variation bound to one marked parent. The event
need only compare subrectangles of this parent, so its Bernstein radius
can use the parent's own probability mass. -/
theorem localized_fitted_rectangle {marks : ℕ}
    (P : LEANEMP2.TaggedRectangle marks)
    (μ ν : Measure (Fin marks × (ℝ × ℝ))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    {a b c e k B : ℝ} (hab : a ≤ b) (hce : c ≤ e)
    (hr : ∀ p ∈ P.event, f p.2.1 ∈ Icc a b ∧ g p.2.2 ∈ Icc c e)
    {w : ℝ → ℝ → ℝ} {wx wy : ℝ → ℝ} {wxy : ℝ × ℝ → ℝ}
    (hwx : Measurable wx) (hwy : Measurable wy) (hwxy : Measurable wxy)
    (hix : IntegrableOn wx (Ioc a b)) (hiy : IntegrableOn wy (Ioc c e))
    (hixy : Integrable wxy ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c e))))
    (hW : ∀ x ∈ Icc a b, ∀ y ∈ Icc c e,
      w x y = k + (∫ u in a..x, wx u) + (∫ v in c..y, wy v) +
        (∫ u in a..x, ∫ v in c..y, wxy (u,v)))
    (hrect : ∀ R : LEANEMP2.TaggedRectangle marks, R.event ⊆ P.event →
      |μ.real R.event - ν.real R.event| ≤ B) :
    |(∫ p in P.event, w (f p.2.1) (g p.2.2) ∂μ) -
      ∫ p in P.event, w (f p.2.1) (g p.2.2) ∂ν| ≤
      B * (|k| + (∫ u in Ioc a b, |wx u|) + (∫ v in Ioc c e, |wy v|) +
        ∫ t, |wxy t| ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c e)))) := by
  let F := fun x => max a (min b (f x))
  let G := fun y => max c (min e (g y))
  have hF : Monotone F := fun _ _ h => max_le_max_left _ (min_le_min_left _ (hf h))
  have hG : Monotone G := fun _ _ h => max_le_max_left _ (min_le_min_left _ (hg h))
  have hFmem (x : ℝ) : F x ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hGmem (y : ℝ) : G y ∈ Icc c e :=
    ⟨le_max_left _ _, max_le hce (min_le_left _ _)⟩
  let X := fun p : Fin marks × (ℝ × ℝ) => F p.2.1
  let Y := fun p : Fin marks × (ℝ × ℝ) => G p.2.2
  have hX : Measurable X := hF.measurable.comp (measurable_fst.comp measurable_snd)
  have hY : Measurable Y := hG.measurable.comp (measurable_snd.comp measurable_snd)
  have hP : MeasurableSet P.event := (measurableSet_singleton _).prod P.measurable_region
  have hjoint (t : ℝ × ℝ) :
      |(μ.restrict P.event).real {p | t.1 ≤ X p ∧ t.2 ≤ Y p} -
        (ν.restrict P.event).real {p | t.1 ≤ X p ∧ t.2 ≤ Y p}| ≤ B := by
    obtain ⟨R, heq⟩ := fitted_threshold_subrectangle P hF hG t.1 t.2
    have hS : MeasurableSet {p | t.1 ≤ X p ∧ t.2 ≤ Y p} :=
      (measurableSet_le measurable_const hX).inter (measurableSet_le measurable_const hY)
    rw [measureReal_restrict_apply hS, measureReal_restrict_apply hS,
      inter_comm, ← heq]
    exact hrect R (heq ▸ inter_subset_left)
  have hx (t : ℝ) :
      |(μ.restrict P.event).real {p | t ≤ X p} -
        (ν.restrict P.event).real {p | t ≤ X p}| ≤ B := by
    simpa only [show {p | t ≤ X p ∧ c ≤ Y p} = {p | t ≤ X p} by
      ext p; exact and_iff_left (hGmem p.2.2).1] using hjoint (t,c)
  have hy (t : ℝ) :
      |(μ.restrict P.event).real {p | t ≤ Y p} -
        (ν.restrict P.event).real {p | t ≤ Y p}| ≤ B := by
    simpa only [show {p | a ≤ X p ∧ t ≤ Y p} = {p | t ≤ Y p} by
      ext p; exact and_iff_right (hFmem p.2.1).1] using hjoint (a,t)
  have hzero : |(μ.restrict P.event).real univ - (ν.restrict P.event).real univ| ≤ B := by
    rw [measureReal_restrict_apply MeasurableSet.univ, measureReal_restrict_apply MeasurableSet.univ,
      univ_inter]
    exact hrect P Subset.rfl
  have htransfer := LEANL6.fitted_weight_event (μ.restrict P.event) (ν.restrict P.event)
    hX hY (fun p => hFmem p.2.1) (fun p => hGmem p.2.2)
    hwx hwy hwxy hix hiy hixy
    (fun p => hW (X p) (hFmem p.2.1) (Y p) (hGmem p.2.2)) hzero hx hy hjoint
  have hfit (p) (hp : p ∈ P.event) : w (f p.2.1) (g p.2.2) = w (X p) (Y p) := by
    obtain ⟨h₁, h₂⟩ := hr p hp
    simp [X, Y, F, G, min_eq_right h₁.2, min_eq_right h₂.2,
      max_eq_right h₁.1, max_eq_right h₂.1]
  rw [setIntegral_congr_fun hP hfit, setIntegral_congr_fun hP hfit]
  exact htransfer

#print axioms fitted_threshold_subrectangle
#print axioms localized_fitted_rectangle


/-- A corner expansion on the fitted range of a single marked parent. -/
structure FittedParent {marks : ℕ} (P : LEANEMP2.TaggedRectangle marks)
    (f g : ℝ → ℝ) (V : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  e : ℝ
  orderedX : a ≤ b
  orderedY : c ≤ e
  range : ∀ p ∈ P.event, f p.2.1 ∈ Icc a b ∧ g p.2.2 ∈ Icc c e
  weight : ℝ → ℝ → ℝ
  corner : ℝ
  dx : ℝ → ℝ
  dy : ℝ → ℝ
  dxy : ℝ × ℝ → ℝ
  measurableX : Measurable dx
  measurableY : Measurable dy
  measurableXY : Measurable dxy
  integrableX : IntegrableOn dx (Ioc a b)
  integrableY : IntegrableOn dy (Ioc c e)
  integrableXY : Integrable dxy ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c e)))
  expansion : ∀ x ∈ Icc a b, ∀ y ∈ Icc c e, weight x y =
    corner + (∫ u in a..x, dx u) + (∫ v in c..y, dy v) + (∫ u in a..x, ∫ v in c..y, dxy (u,v))
  variation : |corner| + (∫ u in Ioc a b, |dx u|) + (∫ v in Ioc c e, |dy v|) +
    (∫ t, |dxy t| ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c e)))) ≤ V

private noncomputable def countingSample {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (z : Fin n → Ω) : Measure Ω :=
  ∑ i, Measure.dirac (z i)

private instance {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (z : Fin n → Ω) :
    IsFiniteMeasure (countingSample z) := by
  unfold countingSample
  infer_instance

private theorem countingSample_integral {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {n : ℕ} (z : Fin n → Ω) (w : Ω → ℝ) :
    (∫ p, w p ∂countingSample z) = ∑ i, w (z i) := by
  rw [countingSample, integral_finset_sum_measure]
  · simp
  · intro i _
    exact integrable_dirac

private theorem countingSample_real {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {n : ℕ} (z : Fin n → Ω) {A : Set Ω}
    (hA : MeasurableSet A) :
    (countingSample z).real A = ∑ i, A.indicator (fun _ => (1 : ℝ)) (z i) := by
  rw [← countingSample_integral, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

/-- The centered fitted weight of a concrete marked sample, with the
Bernstein radius evaluated at its parent mass and no fit-specific event. -/
theorem localized_parent_count {marks n : ℕ} (z : Fin n → Fin marks × (ℝ × ℝ))
    (ν : Measure (Fin marks × (ℝ × ℝ))) [IsFiniteMeasure ν]
    (P : LEANEMP2.TaggedRectangle marks)
    {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    {L V : ℝ} (hL : 0 ≤ L) (A : FittedParent P f g V)
    (hcount : ∀ R : LEANEMP2.TaggedRectangle marks,
      |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (z i)) - n * ν.real R.event| ≤
        2 * Real.sqrt (n * ν.real R.event * L) + 5 * L) :
    |(∑ i, P.event.indicator (fun p => A.weight (f p.2.1) (g p.2.2)) (z i)) -
      n * ∫ p in P.event, A.weight (f p.2.1) (g p.2.2) ∂ν| ≤
      (2 * Real.sqrt (n * ν.real P.event * L) + 5 * L) * V := by
  let B := 2 * Real.sqrt (n * ν.real P.event * L) + 5 * L
  let κ := (n : ℝ≥0∞) • ν
  letI : IsFiniteMeasure κ := ⟨by simp [κ, Measure.smul_apply, ENNReal.mul_lt_top]⟩
  let W := fun p : Fin marks × ℝ × ℝ => A.weight (f p.2.1) (g p.2.2)
  have hκ (R : Set (Fin marks × ℝ × ℝ)) : κ.real R = n * ν.real R := by
    simp [κ, Measure.real, Measure.smul_apply, ENNReal.toReal_mul]
  have hevent (R : LEANEMP2.TaggedRectangle marks) (hR : R.event ⊆ P.event) :
      |(countingSample z).real R.event - κ.real R.event| ≤ B := by
    have hRmeas : MeasurableSet R.event := (measurableSet_singleton _).prod R.measurable_region
    rw [countingSample_real z hRmeas, hκ]
    refine (hcount R).trans ?_
    dsimp [B]
    have hm := measureReal_mono (μ := ν) hR
    gcongr
  have h := localized_fitted_rectangle P (countingSample z) κ hf hg
    A.orderedX A.orderedY A.range A.measurableX A.measurableY A.measurableXY
    A.integrableX A.integrableY A.integrableXY A.expansion hevent
  have hP : MeasurableSet P.event := (measurableSet_singleton _).prod P.measurable_region
  change |(∫ p in P.event, W p ∂countingSample z) - ∫ p in P.event, W p ∂κ| ≤ _ at h
  rw [← integral_indicator hP, countingSample_integral] at h
  have hscale : (∫ p in P.event, W p ∂κ) = n * ∫ p in P.event, W p ∂ν := by
    simp [κ, Measure.restrict_smul, integral_smul_measure, smul_eq_mul]
  rw [hscale] at h
  exact h.trans (mul_le_mul_of_nonneg_left A.variation (by dsimp [B]; positivity))

#print axioms localized_parent_count


open LEANMIX LEANG1 LEANK1B

/-- The simultaneous rectangle event controls the actual maximizing-fit
score once its parent expansion and the geometric budgets are supplied.
The same parent expansion identifies the population score with the sum of
the localized marked-law integrals. -/
theorem localized_annular_score
    {ι : Type*} (parents : Finset ι) {n : ℕ} (row : Sample n)
    (design : Measure (Schedule 1)) [IsProbabilityMeasure design]
    (P : ι → LEANEMP2.TaggedRectangle 3)
    {F φ : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {K : ℝ} (hFit : F ∈ fits row)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, φ v - φ u = (v - u) * D u v)
    (hD : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u v| ≤ K)
    {d : ι → ℝ} {s L Δ M V N H : ℝ}
    (hn : 0 < n) (hΔ : 0 < Δ) (hL : 1 ≤ L) (hs : Δ * L^6 ≤ s)
    (hnΔ : 1 ≤ (n : ℝ) * Δ^3) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hN : 0 ≤ N) (hH : 0 ≤ H)
    (hcard : (parents.card : ℝ) ≤ N * L) (hinv : (∑ i ∈ parents, 1 / d i) ≤ H / s)
    (hgap : ∀ i ∈ parents, 0 < d i)
    (A : ∀ i, FittedParent (P i) F F (V / d i))
    (hmass : ∀ i ∈ parents,
      ((observationLaw design id).map LEANC3.taggedObservation).real (P i).event ≤ M * s * (d i)^2)
    (hInt : ∀ i ∈ parents,
      IntegrableOn (fun p => (A i).weight (F p.2.1) (F p.2.2)) (P i).event
        ((observationLaw design id).map LEANC3.taggedObservation))
    (hparts : ∀ o : Observation, weakScore D F (reduce o) =
      ∑ i ∈ parents, (P i).event.indicator (fun p => (A i).weight (F p.2.1) (F p.2.2))
        (LEANC3.taggedObservation o))
    (hcount : ∀ R : LEANEMP2.TaggedRectangle 3,
      |(∑ j, R.event.indicator (fun _ => (1 : ℝ)) (LEANC3.taggedObservation (row j))) -
        n * ((observationLaw design id).map LEANC3.taggedObservation).real R.event| ≤
        2 * Real.sqrt (n * ((observationLaw design id).map LEANC3.taggedObservation).real R.event * L) + 5 * L) :
    |(∫ o, weakScore D F (reduce o) ∂observationLaw design id) / s| ≤
        (5 * V * (Real.sqrt M + 1)) * (N + H) * Δ := by
  let ν := (observationLaw design id).map LEANC3.taggedObservation
  letI := observationLaw_probability design validCDF_id
  letI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  let z := fun j => LEANC3.taggedObservation (row j)
  let W (i : ι) := fun p : Fin 3 × ℝ × ℝ => (A i).weight (F p.2.1) (F p.2.2)
  let sample (i : ι) := ∑ j, (P i).event.indicator (W i) (z j)
  let pop (i : ι) := ∫ p in (P i).event, W i p ∂ν
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs' : 0 < s := lt_of_lt_of_le (mul_pos hΔ (pow_pos (zero_lt_one.trans_le hL) _)) hs
  have hscore : (∑ i ∈ parents, sample i) = 0 := by
    have hzero := sample_weak_score_zero hFit hφ0 hφ1 hsec hD
    simp_rw [hparts] at hzero
    rw [Finset.sum_comm] at hzero
    exact hzero
  have hcost : |∑ i ∈ parents, (sample i - n * pop i) / (n * s)| ≤
      (5 * V * (Real.sqrt M + 1)) * (N * (Δ / (L * Real.sqrt L)) + H * (Δ / L^11)) := by
    apply LEANL6.annular_centred_cost parents hn' hΔ hL hs hnΔ hM hV
      (by norm_num : (0 : ℝ) ≤ 5) hN hH hcard hinv hgap hmass
    intro i hi
    refine (localized_parent_count z ν (P i) hFit.1.1 hFit.1.1 hL₀ (A i) hcount).trans ?_
    have hr := Real.sqrt_nonneg ((n : ℝ) * ν.real (P i).event * L)
    have hv := div_nonneg hV (hgap i hi).le
    nlinarith only [mul_nonneg hv hr]
  have hdivide :
      (∑ i ∈ parents, (sample i - n * pop i) / (n * s)) = -(∑ i ∈ parents, pop i) / s := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hscore, zero_sub]
    field_simp
    ring
  rw [hdivide, neg_div, abs_neg] at hcost
  have hLsqrt : 1 ≤ L * Real.sqrt L := by
    have hroot : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
    exact one_le_mul_of_one_le_of_one_le hL hroot
  have hpow : 1 ≤ L^11 := one_le_pow₀ hL
  have hSum :
      (∫ o, weakScore D F (reduce o) ∂observationLaw design id) = ∑ i ∈ parents, pop i := by
    have hP (i : ι) : MeasurableSet (P i).event :=
      (measurableSet_singleton _).prod (P i).measurable_region
    have hI (i : ι) (hi : i ∈ parents) : Integrable ((P i).event.indicator (W i)) ν :=
      (integrable_indicator_iff (hP i)).mpr (hInt i hi)
    have ht := LEANC3.measurable_taggedObservation.aemeasurable (μ := observationLaw design id)
    simp_rw [hparts]
    change (∫ o, ∑ i ∈ parents, ((P i).event.indicator (W i) ∘ LEANC3.taggedObservation) o
      ∂observationLaw design id) = _
    rw [integral_finset_sum parents (fun i hi => (hI i hi).comp_aemeasurable ht)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    exact (integral_map ht (hI i hi).aestronglyMeasurable).symm.trans (integral_indicator (hP i))
  rw [hSum]
  calc
    _ ≤ _ := hcost
    _ ≤ (5 * V * (Real.sqrt M + 1)) * (N * Δ + H * Δ) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (div_le_self hΔ.le hLsqrt) hN)
          (mul_le_mul_of_nonneg_left (div_le_self hΔ.le hpow) hH)) (by positivity)
    _ = _ := by ring

#print axioms localized_annular_score


/-- Monotonicity transports the support of the bump back to the true
local window using only the two boundary fits. -/
theorem fitted_annular_support {F : ℝ → ℝ} (hF : Monotone F)
    {y s Δ : ℝ} (hΔs : Δ < s)
    (hleft : |F (y - 3 * s) - (y - 3 * s)| ≤ Δ)
    (hright : |F (y + 3 * s) - (y + 3 * s)| ≤ Δ) :
    ∀ t, 3 * s ≤ |t - y| → 2 * s < |F t - y| := by
  intro t ht
  rcases le_abs.mp ht with ht | ht
  · have hm := hF (show y + 3 * s ≤ t by linarith)
    have h := (abs_le.mp hright).1
    exact (show 2 * s < F t - y by linarith).trans_le (le_abs_self _)
  · have hm := hF (show t ≤ y - 3 * s by linarith)
    have h := (abs_le.mp hleft).2
    exact (show 2 * s < -(F t - y) by linarith).trans_le (neg_le_abs _)

/-- Localization holds for the diagonal divided difference as well. This
covers fitted flat stretches, where quotients with a positive fitted gap
cannot be used for the support calculation. -/
theorem annular_score_zero_off_window {F φ ψ : ℝ → ℝ} (hF : Monotone F)
    {y s Δ : ℝ} (hΔs : Δ < s)
    (hleft : |F (y - 3 * s) - (y - 3 * s)| ≤ Δ)
    (hright : |F (y + 3 * s) - (y + 3 * s)| ≤ Δ)
    (hderiv : ∀ x, HasDerivAt φ (ψ x) x) (hcontinuous : Continuous ψ)
    (hφ : ∀ x, 2 * s < |x - y| → φ x = 0)
    (hψ : ∀ x, 2 * s < |x - y| → ψ x = 0)
    {t v : ℝ} (ht : 3 * s ≤ |t - y|) (hv : 3 * s ≤ |v - y|) :
    LEANTILT2.score ψ (F t) (F v) = 0 := by
  have h₁ := fitted_annular_support hF hΔs hleft hright t ht
  have h₂ := fitted_annular_support hF hΔs hleft hright v hv
  by_cases h : F t = F v
  · rw [← h]
    simp [LEANTILT2.score, show ∀ u : ℝ, (1 - u) * F t + u * F t = F t by intro u; ring,
      hψ (F t) h₁]
  · have hp := LEANTILT2.gap_mul_score hderiv hcontinuous (F t) (F v)
    rw [hφ (F t) h₁, hφ (F v) h₂, sub_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr (Ne.symm h))

#print axioms fitted_annular_support
#print axioms annular_score_zero_off_window


/-- Turn the pointwise derivative bounds of the near or separated score
into a fitted parent certificate. Only the derivatives on the fitted box
enter the integrals. -/
noncomputable def fittedParentOfPartials {marks : ℕ}
    {P : LEANEMP2.TaggedRectangle marks} {f g : ℝ → ℝ}
    {a b c e s d A B K : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hab : a ≤ b) (hce : c ≤ e) (hx : b-a ≤ A*s) (hy : e-c ≤ B*d)
    (hr : ∀ p ∈ P.event, f p.2.1 ∈ Icc a b ∧ g p.2.2 ∈ Icc c e)
    {w wx wy : ℝ → ℝ → ℝ} {wxy : ℝ × ℝ → ℝ}
    (hcx : ContinuousOn (fun p : ℝ × ℝ => wx p.1 p.2) (Icc a b ×ˢ Icc c e))
    (hcy : ContinuousOn (fun p : ℝ × ℝ => wy p.1 p.2) (Icc a b ×ˢ Icc c e))
    (hcxy : ContinuousOn wxy (Icc a b ×ˢ Icc c e))
    (hmx : Measurable (fun u => wx u c)) (hmy : Measurable (wy a))
    (hmxy : Measurable wxy)
    (hdx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c e,
      HasDerivAt (fun u => w u y) (wx x y) x)
    (hdy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c e,
      HasDerivAt (w x) (wy x y) y)
    (hdxy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c e,
      HasDerivAt (wx x) (wxy (x,y)) y)
    (h₀ : |w a c| ≤ K/d)
    (h₁ : ∀ x ∈ Icc a b, |wx x c| ≤ K/(s*d))
    (h₂ : ∀ y ∈ Icc c e, |wy a y| ≤ K/d^2)
    (h₁₂ : ∀ x ∈ Icc a b, ∀ y ∈ Icc c e, |wxy (x,y)| ≤ K/(s*d^2)) :
    FittedParent P f g ((1+A+B+A*B)*K/d) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hc : c ∈ Icc c e := ⟨le_rfl, hce⟩
  have cx (y) (hy' : y ∈ Icc c e) : ContinuousOn (fun u => wx u y) (Icc a b) :=
    hcx.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hu => ⟨hu, hy'⟩)
  have cy : ContinuousOn (wy a) (Icc c e) :=
    hcy.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => ⟨ha, hu⟩)
  have cxy (x) (hx' : x ∈ Icc a b) : ContinuousOn (fun y => wxy (x,y)) (Icc c e) :=
    hcxy.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => ⟨hx', hu⟩)
  have ix : IntegrableOn (fun u => wx u c) (Ioc a b) :=
    (cx c hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have iy : IntegrableOn (wy a) (Ioc c e) := cy.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ixy : Integrable wxy ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c e))) := by
    rw [Measure.prod_restrict]
    exact (hcxy.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine ⟨a,b,c,e,hab,hce,hr,w,w a c,fun u => wx u c,wy a,wxy,
    hmx,hmy,hmxy,ix,iy,ixy,?_,?_⟩
  · intro x hax y hcy'
    have hX : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hax.2
    have hY : Icc c y ⊆ Icc c e := Icc_subset_Icc_right hcy'.2
    refine LEANL6.fitted_corner_expansion (wx := wx) (wy := wy)
      (wxy := fun u v => wxy (u,v)) hax.1 hcy'.1
      (fun u hu => hdx u (hX hu) c hc) (fun v hv => hdy a ha v (hY hv))
      (fun u hu => hdx u (hX hu) y hcy') (fun u hu v hv => hdxy u (hX hu) v (hY hv))
      ?_ ?_ ?_ ?_
    · rw [← uIcc_of_le hax.1] at hX
      exact ((cx c hc).mono hX).intervalIntegrable
    · rw [← uIcc_of_le hcy'.1] at hY
      exact (cy.mono hY).intervalIntegrable
    · rw [← uIcc_of_le hax.1] at hX
      exact ((cx y hcy').mono hX).intervalIntegrable
    · intro u hu
      rw [← uIcc_of_le hcy'.1] at hY
      exact ((cxy u (hX hu)).mono hY).intervalIntegrable
  · rw [integral_prod _ ixy.abs, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le hce]
    simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hce]
    have h := LEANL6.fitted_range_multiplier (w := w) (wx := wx) (wy := wy)
      (wxy := fun u v => wxy (u,v)) hs hd hA hK hab hce hx hy h₀ h₁ h₂ h₁₂
    simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hce] at h
    exact h

#print axioms fittedParentOfPartials


/-- The true cell probability evaluated at a pair of inspection times. -/
def markedGap (i : Fin 3) (p : ℝ × ℝ) : ℝ :=
  if i = 0 then p.1 else if i = 1 then p.2 - p.1 else 1 - p.2

/-- Density of a single mark of the true compact-design observation law. -/
noncomputable def markedDensity (J : ℝ × ℝ → ℝ) (i : Fin 3) (p : ℝ × ℝ) : ℝ≥0∞ :=
  (orderedTriangle 0 1).indicator (fun x => ENNReal.ofReal (J x) *
    ENNReal.ofReal (markedGap i x)) p

private theorem markedGap_measurable (i : Fin 3) : Measurable (markedGap i) := by
  unfold markedGap
  split_ifs
  · exact measurable_fst
  · exact measurable_snd.sub measurable_fst
  · exact measurable_const.sub measurable_snd

theorem markedGap_cell (v : Schedule 1) (i : Fin 3) :
    cellMass id (reduce (v,i)) = markedGap i (visitPair v) := by
  fin_cases i
  · change cellMass id (occupied v 0) = markedGap 0 (visitPair v)
    rw [occupied_zero]
    rfl
  · change cellMass id (occupied v 1) = markedGap 1 (visitPair v)
    rw [show occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) from occupied_middle v 0]
    rfl
  · change cellMass id (occupied v 2) = markedGap 2 (visitPair v)
    rw [show occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) from occupied_last v]
    rfl

/-- Identify the mass used by the parent Bernstein bound under the actual
compact marked law, with the true mark factors on all three cells. -/
theorem marked_parent_mass_eq (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ}
    (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (P : LEANEMP2.TaggedRectangle 3) :
    ((observationLaw μ id).map LEANC3.taggedObservation) P.event =
      (volume.withDensity (markedDensity J P.tag)) P.region := by
  classical
  have hP : MeasurableSet P.event := (measurableSet_singleton _).prod P.measurable_region
  let S := LEANC3.taggedObservation ⁻¹' P.event
  have hS : MeasurableSet S := LEANC3.measurable_taggedObservation hP
  let w : Observation → ℝ≥0∞ := fun o => ENNReal.ofReal (cellMass id (reduce o))
  have hw : Measurable w := ((measurable_cellMass measurable_id).comp measurable_reduce).ennreal_ofReal
  rw [Measure.map_apply LEANC3.measurable_taggedObservation hP]
  change (observationBase μ).withDensity w S = _
  rw [withDensity_apply w hS, ← lintegral_indicator hS]
  simp only [observationBase, lintegral_finset_sum_measure]
  have hmap (i : Fin 3) : (∫⁻ o, S.indicator w o ∂μ.map (fun v => (v,i))) =
      ∫⁻ v, S.indicator w (v,i) ∂μ :=
    lintegral_map (hw.indicator hS) (measurable_id.prodMk measurable_const)
  simp_rw [hmap]
  rw [Finset.sum_eq_single P.tag]
  · let f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (markedGap P.tag p)
    have hf : Measurable f := (markedGap_measurable P.tag).ennreal_ofReal
    have hind (v : Schedule 1) : S.indicator w (v,P.tag) = P.region.indicator f (visitPair v) := by
      have hmem : (v,P.tag) ∈ S ↔ visitPair v ∈ P.region := by
        change (P.tag ∈ ({P.tag} : Set (Fin 3)) ∧ visitPair v ∈ P.region) ↔ _
        simp
      by_cases h : visitPair v ∈ P.region
      · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
        simp [w, f, markedGap_cell]
      · rw [indicator_of_not_mem (h ∘ hmem.mp), indicator_of_not_mem h]
    simp_rw [hind]
    rw [← lintegral_map (hf.indicator P.measurable_region) visitPair_embedding.measurable,
      hμ, originalDesign, lintegral_withDensity_eq_lintegral_mul _
        (show Measurable (ENNReal.ofReal ∘ J) from hJ.ennreal_ofReal)
        (hf.indicator P.measurable_region), withDensity_apply _ P.measurable_region]
    have hT : MeasurableSet (orderedTriangle 0 1) :=
      (measurable_fst measurableSet_Ioo).inter
        ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
    rw [← lintegral_indicator hT,
      ← lintegral_indicator P.measurable_region]
    apply lintegral_congr
    intro p
    by_cases htri : p ∈ orderedTriangle 0 1 <;> by_cases hreg : p ∈ P.region <;>
      simp [markedDensity, f, htri, hreg]
  · intro i _ hi
    have hnot (v : Schedule 1) : (v,i) ∉ S := fun hv =>
      hi (Set.mem_singleton_iff.mp (show i ∈ ({P.tag} : Set (Fin 3)) from hv.1))
    simp [indicator_of_not_mem (hnot _)]
  · simp

#print axioms markedGap_cell
#print axioms marked_parent_mass_eq


/-- Use a containing box to bound the actual probability of any convention
for its boundary. For middle marks, the gap cap supplies an extra factor
of the near or remote radius. The two tail marks have gap cap one. -/
theorem marked_parent_mass_bound (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ}
    (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (P : LEANEMP2.TaggedRectangle 3)
    {a b c e C G : ℝ} (hab : a ≤ b) (hce : c ≤ e)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hR : P.region ⊆ Icc a b ×ˢ Icc c e)
    (hcap : ∀ p ∈ Icc a b ×ˢ Icc c e, p ∈ orderedTriangle 0 1 →
      J p ≤ C ∧ markedGap P.tag p ≤ G) :
    ((observationLaw μ id).map LEANC3.taggedObservation).real P.event ≤
      C * G * (b-a) * (e-c) := by
  have hbox : MeasurableSet (Icc a b ×ˢ Icc c e) := measurableSet_Icc.prod measurableSet_Icc
  have hbase : 0 ≤ C * G * (b-a) := mul_nonneg (mul_nonneg hC hG) (sub_nonneg.mpr hab)
  have hnonneg : 0 ≤ C * G * (b-a) * (e-c) := mul_nonneg hbase (sub_nonneg.mpr hce)
  have hmass : ((observationLaw μ id).map LEANC3.taggedObservation) P.event ≤
      ENNReal.ofReal (C * G * (b-a) * (e-c)) := by
    rw [marked_parent_mass_eq μ hJ hμ P]
    calc
      _ ≤ (volume.withDensity (markedDensity J P.tag)) (Icc a b ×ˢ Icc c e) := measure_mono hR
      _ ≤ ∫⁻ _ in Icc a b ×ˢ Icc c e, ENNReal.ofReal (C * G) := by
        rw [withDensity_apply _ hbox]
        apply setLIntegral_mono measurable_const
        intro p hp
        by_cases ht : p ∈ orderedTriangle 0 1
        · rw [markedDensity, indicator_of_mem ht, ENNReal.ofReal_mul hC]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hcap p hp ht).1)
            (ENNReal.ofReal_le_ofReal (hcap p hp ht).2)
        · simp [markedDensity, ht]
      _ = _ := by
        rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Icc, Real.volume_Icc, ENNReal.ofReal_mul hbase,
          ENNReal.ofReal_mul (mul_nonneg hC hG), mul_assoc]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq
    (ENNReal.toReal_ofReal hnonneg)

#print axioms marked_parent_mass_bound

end GW.LEANANN
