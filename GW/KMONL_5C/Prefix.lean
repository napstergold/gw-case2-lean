import GW.KMONL_5B.Moments
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Countable reduction for full-window compensated prefix events. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.KMONL_5C
open GW.KMONL_5B

private theorem prefix_right (μ : Measure ℝ) [IsFiniteMeasure μ] (a t : ℝ) :
    Tendsto (fun u => μ.real (Icc a u)) (𝓝[>] t) (𝓝 (μ.real (Icc a t))) := by
  have hinter : (⋂ u > t, Icc a u) = Icc a t := by
    ext x
    simp only [mem_iInter, mem_Icc]
    refine ⟨fun h => ⟨(h (t + 1) (by linarith)).1, ?_⟩,
      fun h u hu => ⟨h.1, h.2.trans hu.le⟩⟩
    by_contra! htx
    exact (not_le_of_gt (show (t + x) / 2 < x by linarith))
      (h ((t + x) / 2) (by linarith)).2
  have h := tendsto_measure_biInter_gt (μ := μ) (a := t)
    (s := fun u => Icc a u) (fun _ _ => nullMeasurableSet_Icc)
    (fun _ _ _ huv => Icc_subset_Icc le_rfl huv)
    ⟨t + 1, by linarith, measure_ne_top μ _⟩
  rw [hinter] at h
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h

/-- Compensated count of the closed prefix of a window. -/
def compensatedPrefix (μ : Measure ℝ) (a t : ℝ) (w : Configuration ℝ) : ℝ :=
  markSum ((Icc a t).indicator (fun _ => (1 : ℝ))) w - μ.real (Icc a t)

theorem measurable_compensatedPrefix (μ : Measure ℝ) (a t : ℝ) :
    Measurable (compensatedPrefix μ a t) :=
  (measurable_markSum (measurable_const.indicator measurableSet_Icc)).sub_const _

theorem compensatedPrefix_right (μ : Measure ℝ) [IsFiniteMeasure μ] (a t : ℝ)
    (w : Configuration ℝ) :
    Tendsto (fun u => compensatedPrefix μ a u w) (𝓝[>] t)
      (𝓝 (compensatedPrefix μ a t w)) := by
  unfold compensatedPrefix markSum
  apply Tendsto.sub _ (prefix_right μ a t)
  refine tendsto_finset_sum _ fun i _ => ?_
  let z := w.2 i
  change Tendsto (fun u => (Icc a u).indicator (fun _ => (1 : ℝ)) z) _
    (𝓝 ((Icc a t).indicator (fun _ => (1 : ℝ)) z))
  refine tendsto_const_nhds.congr' ?_
  by_cases hzt : z ≤ t
  · filter_upwards [self_mem_nhdsWithin (a := t) (s := Ioi t)] with u hu
    simp [indicator, hzt, hzt.trans hu.le]
  · filter_upwards [Ioo_mem_nhdsGT (lt_of_not_ge hzt)] with u hu
    simp [indicator, hzt, not_le_of_gt hu.2]

/-- Rational times determine failure, with the right endpoint included explicitly. -/
def prefixGrid (a b : ℝ) : Set ℝ :=
  insert b (range ((↑) : ℚ → ℝ) ∩ Icc a b)

theorem prefixGrid_countable (a b : ℝ) : (prefixGrid a b).Countable :=
  ((countable_range ((↑) : ℚ → ℝ)).mono inter_subset_left).insert b

theorem full_prefix_failure_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (ε : ℝ) :
    {w : Configuration ℝ | ∃ t ∈ Icc a b, ε < |compensatedPrefix μ a t w|} =
      ⋃ t : prefixGrid a b, {w : Configuration ℝ | ε < |compensatedPrefix μ a t w|} := by
  ext w
  simp only [mem_setOf_eq, mem_iUnion]
  constructor
  · rintro ⟨t, ht, hfail⟩
    rcases ht.2.eq_or_lt with heq | htb
    · subst t
      exact ⟨⟨b, mem_insert b _⟩, hfail⟩
    have hnear := ((compensatedPrefix_right μ a t w).abs.eventually
      (lt_mem_nhds hfail))
    rw [eventually_nhdsWithin_iff] at hnear
    obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.mp hnear
    obtain ⟨q, htq, hq⟩ := exists_rat_btwn (show t < min b (t + δ) by
      exact lt_min htb (by linarith))
    have hqb := hq.trans_le (min_le_left _ _)
    have hdist : dist (q : ℝ) t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htq)]
      linarith [hq.trans_le (min_le_right b (t + δ))]
    exact ⟨⟨q, mem_insert_of_mem _ ⟨⟨q, rfl⟩, ht.1.trans htq.le, hqb.le⟩⟩,
      hδU hdist htq⟩
  · rintro ⟨⟨t, ht⟩, hfail⟩
    rcases mem_insert_iff.mp ht with heq | ht
    · subst t
      exact ⟨b, ⟨hab, le_rfl⟩, hfail⟩
    · exact ⟨t, ht.2, hfail⟩

theorem measurableSet_full_prefix_failure (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (ε : ℝ) :
    MeasurableSet {w : Configuration ℝ | ∃ t ∈ Icc a b, ε < |compensatedPrefix μ a t w|} := by
  haveI : Countable (prefixGrid a b) := (prefixGrid_countable a b).to_subtype
  rw [full_prefix_failure_eq μ hab]
  exact MeasurableSet.iUnion fun t => measurableSet_lt measurable_const
    (measurable_compensatedPrefix μ a t).abs

/-- A uniform bound on finite grids extends to all prefixes with no constant loss. -/
theorem full_prefix_failure_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (ε : ℝ) (P : Measure (Configuration ℝ)) {B : ℝ≥0∞}
    (hgrid : ∀ T : Finset (prefixGrid a b),
      P (⋃ t ∈ T, {w : Configuration ℝ | ε < |compensatedPrefix μ a t w|}) ≤ B) :
    P {w : Configuration ℝ | ∃ t ∈ Icc a b, ε < |compensatedPrefix μ a t w|} ≤ B := by
  haveI : Countable (prefixGrid a b) := (prefixGrid_countable a b).to_subtype
  classical
  let A (t : prefixGrid a b) :=
    {w : Configuration ℝ | ε < |compensatedPrefix μ a t w|}
  let U (T : Finset (prefixGrid a b)) := ⋃ t ∈ T, A t
  have he : (⋃ t, A t) = ⋃ T, U T := by
    ext w
    simp only [U, mem_iUnion]
    exact ⟨fun ⟨t, ht⟩ => ⟨{t}, t, Finset.mem_singleton_self t, ht⟩,
      fun ⟨_, t, _, ht⟩ => ⟨t, ht⟩⟩
  have hd : Monotone U := fun T₁ T₂ h => by
    intro w hw
    obtain ⟨t, ht, hw⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨t, h ht, hw⟩
  rw [full_prefix_failure_eq μ hab, show (⋃ t : prefixGrid a b, _) = ⋃ t, A t from rfl,
    he, hd.measure_iUnion]
  exact iSup_le hgrid

/-- Doob's finite-grid estimate extends with the exact terminal intensity.
The hypothesis isolates the square-submartingale step for the sorted grids. -/
theorem full_poisson_prefix_failure_of_submartingale
    (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b)
    {ε : ℝ≥0} (hε : ε ≠ 0)
    (hsub : ∀ t : ℕ → ℝ, Monotone t → (∀ i, t i ∈ Icc a b) →
      ∃ 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Configuration ℝ)),
        Submartingale (fun i w => compensatedPrefix μ a (t i) w ^ 2) 𝒢
          (intensityPoisson μ)) :
    intensityPoisson μ {w : Configuration ℝ | ∃ t ∈ Icc a b,
      (ε : ℝ) < |compensatedPrefix μ a t w|} ≤ μ (Icc a b) / (ε : ℝ≥0∞) ^ 2 := by
  classical
  apply full_prefix_failure_le μ hab
  intro T
  let e := T.orderEmbOfFin (k := T.card) rfl
  have hmem (u : prefixGrid a b) : (u : ℝ) ∈ Icc a b := by
    have hu := u.property
    rcases mem_insert_iff.mp hu with he | he
    · exact ⟨hab.trans he.ge, he.le⟩
    · exact he.2
  let t (i : ℕ) : ℝ := if hi : i < T.card then (e ⟨i, hi⟩ : ℝ) else b
  have ht (i : ℕ) : t i ∈ Icc a b := by
    by_cases hi : i < T.card
    · simpa only [t, dif_pos hi] using hmem (e ⟨i, hi⟩)
    · simpa only [t, dif_neg hi] using (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  have htmono : Monotone t := by
    intro i j hij
    by_cases hj : j < T.card
    · have hi := hij.trans_lt hj
      simpa only [t, dif_pos hi, dif_pos hj] using
        (e.monotone (show (⟨i, hi⟩ : Fin T.card) ≤ ⟨j, hj⟩ from hij))
    · simpa only [t, dif_neg hj] using (ht i).2
  obtain ⟨𝒢, h𝒢⟩ := hsub t htmono ht
  have htb : t T.card = b := by simp [t]
  have hsecond : (∫ w, compensatedPrefix μ a b w ^ 2 ∂intensityPoisson μ) =
      μ.real (Icc a b) := intensityPoisson_compensated_count_second μ measurableSet_Icc
  have hmax := GW.KMONL_5.poisson_prefix_grid_maximal (ε := ε) T.card h𝒢
    (by rw [htb, hsecond])
  have hcover :
      (⋃ u ∈ T, {w : Configuration ℝ | (ε : ℝ) < |compensatedPrefix μ a u w|}) ⊆
        {w | ∃ i ≤ T.card, (ε : ℝ) ≤ |compensatedPrefix μ a (t i) w|} := by
    intro w hw
    obtain ⟨u, hu, hbad⟩ := mem_iUnion₂.mp hw
    have hu' : u ∈ range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hu
    obtain ⟨i, rfl⟩ := hu'
    exact ⟨i, i.isLt.le, by simpa only [t, dif_pos i.isLt] using hbad.le⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ (by exact_mod_cast hε)))
    (Or.inl (by simp))]
  rw [mul_comm]
  have h := (mul_le_mul_left' (measure_mono hcover) ((ε : ℝ≥0∞) ^ 2)).trans hmax
  rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] at h

/-- A successful window controls all prefixes recentered at any point in
that window, including points to the left of the center. -/
theorem recentered_compensatedPrefix_le (μ : Measure ℝ) {a b c ε : ℝ}
    (w : Configuration ℝ) (hc : c ∈ Icc a b)
    (hs : ¬ ∃ t ∈ Icc a b, ε < |compensatedPrefix μ a t w|) :
    ∀ t ∈ Icc a b, |compensatedPrefix μ a t w - compensatedPrefix μ a c w| ≤ 2 * ε := by
  intro t ht
  have hprefix (u : ℝ) (hu : u ∈ Icc a b) : |compensatedPrefix μ a u w| ≤ ε :=
    le_of_not_gt fun h => hs ⟨u, hu, h⟩
  calc
    _ ≤ |compensatedPrefix μ a t w| + |compensatedPrefix μ a c w| := abs_sub _ _
    _ ≤ 2 * ε := by linarith [hprefix t ht, hprefix c hc]

/-- Read a successful alternate window under the original centering.
The deterministic difference is the oriented prefix of the change in intensity. -/
theorem centered_prefix_approximation (μ ν : Measure ℝ) {a b c ε A : ℝ}
    (hA : 0 < A) (w : Configuration ℝ) (hc : c ∈ Icc a b)
    (hs : ¬ ∃ t ∈ Icc a b, ε < |compensatedPrefix ν a t w|) :
    ∀ t ∈ Icc a b,
      |((compensatedPrefix μ a t w - compensatedPrefix μ a c w) -
        ((ν.real (Icc a t) - μ.real (Icc a t)) -
          (ν.real (Icc a c) - μ.real (Icc a c)))) / A| ≤ 2 * ε / A := by
  intro t ht
  have he :
      (compensatedPrefix μ a t w - compensatedPrefix μ a c w) -
        ((ν.real (Icc a t) - μ.real (Icc a t)) -
          (ν.real (Icc a c) - μ.real (Icc a c))) =
      compensatedPrefix ν a t w - compensatedPrefix ν a c w := by
    unfold compensatedPrefix
    ring
  rw [he, abs_div, abs_of_pos hA]
  exact div_le_div_of_nonneg_right (recentered_compensatedPrefix_le ν w hc hs t ht) hA.le

#print axioms measurable_compensatedPrefix
#print axioms compensatedPrefix_right
#print axioms prefixGrid_countable
#print axioms full_prefix_failure_eq
#print axioms measurableSet_full_prefix_failure
#print axioms full_prefix_failure_le
#print axioms full_poisson_prefix_failure_of_submartingale
#print axioms recentered_compensatedPrefix_le
#print axioms centered_prefix_approximation

end GW.KMONL_5C
