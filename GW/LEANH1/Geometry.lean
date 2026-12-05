import GW.LEANH1.Sampling

/-! The compact experiment's marked-pair probabilities and finite-row bounds. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANH1

open LEANG1 LEANMIX

/-- An observation event specified by its mark and a set of visit pairs. -/
def marked (i : Fin 3) (A : Set (ℝ × ℝ)) : Set Observation :=
  {o | o.2 = i ∧ visitPair o.1 ∈ A}

theorem measurableSet_marked {i : Fin 3} {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    MeasurableSet (marked i A) :=
  (measurable_snd (measurableSet_singleton i)).inter
    ((visitPair_embedding.measurable.comp measurable_fst) hA)

/-- Restricting the marked observation law to one mark gives its own
likelihood factor integrated against the unmarked pair law. -/
theorem marked_probability (μ : Measure (Schedule 1)) (i : Fin 3)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    observationLaw μ id (marked i A) =
      ∫⁻ p in A, ENNReal.ofReal
        (if i = 0 then p.1 else if i = 1 then p.2 - p.1 else 1 - p.2)
        ∂(μ.map visitPair) := by
  classical
  let g (p : ℝ × ℝ) := ENNReal.ofReal
    (if i = 0 then p.1 else if i = 1 then p.2 - p.1 else 1 - p.2)
  have hg : Measurable g := by
    dsimp [g]
    split_ifs <;> fun_prop
  rw [setLIntegral_map hA hg visitPair_embedding.measurable,
    observationLaw, withDensity_apply _ (measurableSet_marked hA),
    ← lintegral_indicator (measurableSet_marked hA), observationBase, lintegral_finset_sum_measure,
    ← lintegral_indicator (visitPair_embedding.measurable hA)]
  have hmeas : Measurable ((marked i A).indicator
      (fun o => ENNReal.ofReal (cellMass id (occupied o.1 o.2)))) :=
    (((measurable_cellMass measurable_id).comp measurable_reduce).ennreal_ofReal).indicator
      (measurableSet_marked hA)
  have hmap (j : Fin 3) := lintegral_map (μ := μ) hmeas
    (show Measurable (fun v : Schedule 1 => (v, j)) from measurable_id.prodMk measurable_const)
  simp_rw [hmap]
  rw [Finset.sum_eq_single i]
  · apply lintegral_congr
    intro v
    by_cases hv : visitPair v ∈ A
    · have hmem : (v, i) ∈ marked i A := ⟨rfl, hv⟩
      rw [indicator_of_mem hmem, indicator_of_mem (show v ∈ visitPair ⁻¹' A from hv)]
      fin_cases i
      · rfl
      · change ENNReal.ofReal (cellMass id (occupied v (1 : Fin 3))) =
          ENNReal.ofReal (v.val 1 - v.val 0)
        rw [show occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1))
            from occupied_middle v (0 : Fin 1)]
        rfl
      · change ENNReal.ofReal (cellMass id (occupied v (2 : Fin 3))) =
          ENNReal.ofReal (1 - v.val 1)
        rw [show occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) from occupied_last v]
        rfl
    · rw [indicator_of_not_mem (show (v, i) ∉ marked i A from fun h => hv h.2),
        indicator_of_not_mem (show v ∉ visitPair ⁻¹' A from hv)]
  · intro j _ hji
    rw [show (fun v : Schedule 1 =>
        (marked i A).indicator (fun o => ENNReal.ofReal (cellMass id (occupied o.1 o.2)))
          (v, j)) = 0 from funext fun v =>
        indicator_of_not_mem (show (v, j) ∉ marked i A from fun h => hji h.1) _]
    exact lintegral_zero
  · simp

/-- Union over the actual row length, using the marginal law at every index. -/
theorem marked_avoidance (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (n : ℕ) {A : Set Observation} (hA : MeasurableSet A) :
    LEANG3.Except (sampleLaw μ id n) ((n : ℝ≥0∞) * observationLaw μ id A)
      (fun w => ∀ i, w i ∉ A) := by
  refine LEANG3.Except.of_outer ?_
  have he : {w : Sample n | ¬ ∀ i, w i ∉ A} = ⋃ i : Fin n, (fun w : Sample n => w i) ⁻¹' A := by
    ext w
    simp
  rw [he]
  refine (measure_iUnion_le _).trans_eq ?_
  have hm (i : Fin n) :
      sampleLaw μ id n ((fun w : Sample n => w i) ⁻¹' A) = observationLaw μ id A :=
    (Measure.map_apply (μ := sampleLaw μ id n)
      (measurable_pi_apply i : Measurable (fun w : Sample n => w i)) hA).symm.trans
      (congrArg (fun m : Measure Observation => m A) ((sample_iid μ n).2 i))
  simp [hm]

/-- A positive marked-set mass yields an exponential occupancy bound. -/
theorem marked_occupancy (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (n : ℕ) {A : Set Observation} (hA : MeasurableSet A) {p : ℝ}
    (hp : p ≤ (observationLaw μ id).real A) :
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (Real.exp (-(n : ℝ) * p)))
      (fun w => ∃ i, w i ∈ A) := by
  letI := observationLaw_probability μ validCDF_id
  let a := observationLaw μ id A
  have ha : a ≤ 1 := prob_le_one
  refine LEANG3.Except.of_outer ?_
  have he : {w : Sample n | ¬ ∃ i, w i ∈ A} = {w | ∀ i, w i ∉ A} := by ext w; simp
  rw [he, empty_marked_set μ n A hA]
  change (1 - a) ^ n ≤ _
  have hb : 1 - a ≤ 1 := tsub_le_self
  have hp' : p ≤ a.toReal := hp
  have hb' : 1 - a.toReal ≤ Real.exp (-p) := by
    linarith [Real.add_one_le_exp (-p)]
  have hc : 1 - a ≤ ENNReal.ofReal (Real.exp (-p)) := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hb),
      ENNReal.toReal_sub_of_le ha ENNReal.one_ne_top, ENNReal.toReal_one]
    exact ENNReal.ofReal_le_ofReal hb'
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-p)) ^ n := pow_le_pow_left' hc n
    _ = _ := by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2
      ring

/-- Combine a mark's likelihood with the quantile-design density. -/
theorem compact_marked_probability (μ : Measure (Schedule 1))
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j) (i : Fin 3)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    observationLaw μ id (marked i A) =
      ∫⁻ p in A ∩ orderedTriangle 0 1, ENNReal.ofReal (j p) *
        ENNReal.ofReal (if i = 0 then p.1 else if i = 1 then p.2 - p.1 else 1 - p.2) := by
  have hg : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal
      (if i = 0 then p.1 else if i = 1 then p.2 - p.1 else 1 - p.2)) := by
    split_ifs <;> fun_prop
  rw [marked_probability μ i hA, hμ, originalDesign, restrict_withDensity hA,
    Measure.restrict_restrict hA]
  exact lintegral_withDensity_eq_lintegral_mul _ hj.ennreal_ofReal hg

/-- A double-local middle mark has a cubic probability bound. The design
mass of the window square is quadratic and the mark likelihood adds one
factor of window length. -/
theorem double_local_middle (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hlocal : ∀ p ∈ Ioo a b ×ˢ Ioo a b, j p ≤ M) (n : ℕ) :
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ((n : ℝ) * M * (b - a)^3))
      (fun w => ∀ i, w i ∉ marked 1 (Ioo a b ×ˢ Ioo a b)) := by
  let A := Ioo a b ×ˢ Ioo a b
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hvol : volume A = ENNReal.ofReal (b - a)^2 := by
    rw [show A = Ioo a b ×ˢ Ioo a b from rfl, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, pow_two]
  refine (marked_avoidance μ n (measurableSet_marked hA)).mono ?_ (fun _ h => h)
  have he : observationLaw μ id (marked 1 A) ≤ ENNReal.ofReal M * ENNReal.ofReal (b-a)^3 := by
    rw [compact_marked_probability μ hj hμ 1 hA]
    simp only [one_ne_zero, if_false, if_true]
    calc
      _ ≤ ∫⁻ _ in A ∩ orderedTriangle 0 1, ENNReal.ofReal M * ENNReal.ofReal (b-a) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hA.inter (show MeasurableSet (orderedTriangle 0 1) from
          (measurable_fst measurableSet_Ioo).inter
            ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))))] with p hp
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hlocal p hp.1))
          (ENNReal.ofReal_le_ofReal (by
            obtain ⟨hpa, hpb⟩ := hp.1
            linarith [hpa.1, hpb.2]))
      _ ≤ _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        calc
          _ ≤ (ENNReal.ofReal M * ENNReal.ofReal (b-a)) * volume A :=
            mul_le_mul_left' (measure_mono inter_subset_left) _
          _ = _ := by rw [hvol, mul_assoc, show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]
  calc
    _ ≤ (n : ℝ≥0∞) * (ENNReal.ofReal M * ENNReal.ofReal (b-a)^3) := mul_le_mul_left' he _
    _ = _ := by
      rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hab), ← ENNReal.ofReal_mul hM,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_assoc]

/-- The sampling law depends on the open-triangle density only. In
particular, pointwise positivity at a diagonal point needs a regularity
hypothesis before it can imply a local positive mass bound. -/
theorem design_eq_of_eqOn_triangle {a b : ℝ} {j k : ℝ × ℝ → ℝ}
    (h : EqOn j k (orderedTriangle a b)) :
    originalDesign a b j = originalDesign a b k := by
  unfold originalDesign
  apply withDensity_congr_ae
  have ht : MeasurableSet (orderedTriangle a b) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  filter_upwards [ae_restrict_mem ht] with p hp
  exact congrArg ENNReal.ofReal (h hp)

/-- A left-tail mark in an ordered rectangle provides a concrete
occupancy witness. The lower bound includes both the design density
and the left-tail likelihood. -/
theorem left_tail_rectangle_mass (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {a b c d m : ℝ} (ha : 0 ≤ a) (hb : b ≤ c) (hd : d ≤ 1)
    (hab : a ≤ b) (hcd : c ≤ d) (hm : 0 ≤ m)
    (hlower : ∀ p ∈ Ioo a b ×ˢ Ioo c d, m ≤ j p) :
    m * a * (b - a) * (d - c) ≤
      (observationLaw μ id).real (marked 0 (Ioo a b ×ˢ Ioo c d)) := by
  let A := Ioo a b ×ˢ Ioo c d
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : A ⊆ orderedTriangle 0 1 := by
    rintro p ⟨hp, hq⟩
    have hlt := hp.2.trans_le hb |>.trans hq.1
    exact ⟨⟨ha.trans_lt hp.1, hlt.trans (hq.2.trans_le hd)⟩,
      ⟨(ha.trans_lt hp.1).trans hlt, hq.2.trans_le hd⟩, hlt⟩
  letI := observationLaw_probability μ validCDF_id
  have hvol : volume A = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
    rw [show A = Ioo a b ×ˢ Ioo c d from rfl, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo]
  have hle : ENNReal.ofReal (m*a*(b-a)*(d-c)) ≤ observationLaw μ id (marked 0 A) := by
    rw [compact_marked_probability μ hj hμ 0 hA, inter_eq_left.mpr hsub,
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hm ha) (sub_nonneg.mpr hab)),
      ENNReal.ofReal_mul (mul_nonneg hm ha), ENNReal.ofReal_mul hm]
    simp only [if_pos rfl]
    calc
      _ = ∫⁻ _ in A, ENNReal.ofReal m * ENNReal.ofReal a := by
        rw [lintegral_const, Measure.restrict_apply_univ, hvol, mul_assoc]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hA] with p hp
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hlower p hp))
          (ENNReal.ofReal_le_ofReal hp.1.1.le)
  have hn : 0 ≤ m * a * (b-a) * (d-c) :=
    mul_nonneg (mul_nonneg (mul_nonneg hm ha) (sub_nonneg.mpr hab)) (sub_nonneg.mpr hcd)
  simpa only [ENNReal.toReal_ofReal hn] using ENNReal.toReal_mono (measure_ne_top _ _) hle

/-- Positivity of a diagonal representative alone is independent of the
schedule law. Any specified positive value can be imposed on an arbitrary
density by changing that representative at one point. -/
theorem diagonal_value_independent (a b t : ℝ) (j : ℝ × ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    ∃ k : ℝ × ℝ → ℝ, k (t,t) = v ∧ 0 < k (t,t) ∧ originalDesign a b k = originalDesign a b j := by
  classical
  let k : ℝ × ℝ → ℝ := fun p => if p = (t,t) then v else j p
  refine ⟨k, by simp [k], by simpa [k] using hv, design_eq_of_eqOn_triangle ?_⟩
  intro p hp
  have hne : p ≠ (t,t) := by
    rintro rfl
    exact (lt_irrefl t) hp.2.2
  simp [k, hne]

/-- Fixed remote partners witness occupancy on both sides with the same
marked rectangle lower bound. The two failures share one measurable
exception, with no independence required between the sides. -/
theorem two_sided_tail_occupancy (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {a y b c d m : ℝ} (ha : 0 ≤ a) (hay : a ≤ y) (hyb : y ≤ b)
    (hb : b ≤ c) (hd : d ≤ 1) (hcd : c ≤ d) (hm : 0 ≤ m)
    (hlower : ∀ p ∈ Ioo a b ×ˢ Ioo c d, m ≤ j p) (n : ℕ) :
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal (Real.exp (-(n : ℝ) * (m*a*(y-a)*(d-c)))) +
        ENNReal.ofReal (Real.exp (-(n : ℝ) * (m*y*(b-y)*(d-c)))))
      (fun w =>
        (∃ i, w i ∈ marked 0 (Ioo a y ×ˢ Ioo c d)) ∧
        (∃ i, w i ∈ marked 0 (Ioo y b ×ˢ Ioo c d))) := by
  have hleft := left_tail_rectangle_mass μ hj hμ ha (hyb.trans hb) hd hay hcd hm
    (fun p hp => hlower p ⟨⟨hp.1.1, hp.1.2.trans_le hyb⟩, hp.2⟩)
  have hright := left_tail_rectangle_mass μ hj hμ (ha.trans hay) hb hd hyb hcd hm
    (fun p hp => hlower p ⟨⟨hay.trans_lt hp.1.1, hp.1.2⟩, hp.2⟩)
  exact (marked_occupancy μ n (measurableSet_marked (measurableSet_Ioo.prod measurableSet_Ioo))
    hleft).union (marked_occupancy μ n
      (measurableSet_marked (measurableSet_Ioo.prod measurableSet_Ioo)) hright)

/-- A lawful design can have positive specified diagonal value at the
target while placing no visits in a whole neighborhood of that target. -/
theorem positive_diagonal_without_local_visits :
    ∃ k : ℝ × ℝ → ℝ, 0 < k (1/2, 1/2) ∧
      IsProbabilityMeasure (originalDesign 0 1 k) ∧
      originalDesign 0 1 k {p | (1/4 : ℝ) ≤ p.1 ∨ (1/4 : ℝ) ≤ p.2} = 0 := by
  classical
  let A := Ioo (0 : ℝ) (1/8) ×ˢ Ioo (1/8 : ℝ) (1/4)
  let j := A.indicator (fun _ => (64 : ℝ))
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : A ⊆ orderedTriangle 0 1 := by
    rintro p ⟨hp, hq⟩
    refine ⟨⟨hp.1, hp.2.trans (by norm_num)⟩,
      ⟨(by norm_num : (0 : ℝ) < 1/8).trans hq.1, hq.2.trans (by norm_num)⟩,
      hp.2.trans hq.1⟩
  obtain ⟨k, _, hpos, heq⟩ := diagonal_value_independent 0 1 (1/2) j zero_lt_one
  have hd : originalDesign 0 1 j = (64 : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict A := by
    rw [originalDesign, show (ENNReal.ofReal ∘ j) = A.indicator (fun _ => (64 : ℝ≥0∞)) from by
      funext p
      by_cases hp : p ∈ A <;> simp [j, hp, Function.comp_apply]]
    rw [withDensity_indicator hA, withDensity_const, Measure.restrict_restrict hA,
      inter_eq_left.mpr hsub]
  refine ⟨k, hpos, ?_, ?_⟩
  · rw [heq, hd]
    constructor
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      show A = Ioo (0 : ℝ) (1/8) ×ˢ Ioo (1/8 : ℝ) (1/4) from rfl,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    norm_num
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/8),
      ← ENNReal.ofReal_ofNat (n := 64), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64)]
    norm_num
  · have hB : MeasurableSet {p : ℝ × ℝ | (1/4 : ℝ) ≤ p.1 ∨ (1/4 : ℝ) ≤ p.2} :=
      (measurableSet_le measurable_const measurable_fst).union
        (measurableSet_le measurable_const measurable_snd)
    rw [heq, hd, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB]
    rw [show {p : ℝ × ℝ | (1/4 : ℝ) ≤ p.1 ∨ (1/4 : ℝ) ≤ p.2} ∩ A = ∅ from by
      apply eq_empty_iff_forall_not_mem.mpr
      rintro p ⟨hp, hp₁, hp₂⟩
      exact hp.elim (fun h => (not_le_of_gt (hp₁.2.trans (by norm_num))) h)
        (fun h => (not_le_of_gt hp₂.2) h)]
    simp

#print axioms positive_diagonal_without_local_visits
#print axioms diagonal_value_independent
#print axioms two_sided_tail_occupancy
#print axioms design_eq_of_eqOn_triangle
#print axioms left_tail_rectangle_mass
#print axioms compact_marked_probability
#print axioms double_local_middle
#print axioms marked_probability
#print axioms marked_avoidance
#print axioms marked_occupancy
#print axioms measurableSet_marked

end GW.LEANH1
