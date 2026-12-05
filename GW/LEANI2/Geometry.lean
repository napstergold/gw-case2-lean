import GW.LEANH1.Geometry
import GW.LEANG2.Model

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace GW.LEANI2

open LEANMIX LEANG1

private theorem measurable_ne {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | f ω ≠ g ω} := (measurableSet_eq_fun hf hg).compl

private theorem ae_volume_ne (t : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ t := by
  rw [ae_iff]
  simp

private theorem observation_visit_ne (μ : Measure (Schedule 1))
    {j : ℝ × ℝ → ℝ} (hμ : μ.map visitPair = originalDesign 0 1 j)
    (q : Fin 2) (t : ℝ) :
    ∀ᵐ o ∂observationLaw μ id, o.1.val q ≠ t := by
  have he (p : ℝ × ℝ → ℝ) (hp : Measurable p)
      (ht : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), p z ≠ t) :
      ∀ᵐ v ∂μ, p (visitPair v) ≠ t := by
    refine (ae_map_iff visitPair_embedding.measurable.aemeasurable
      (measurable_ne hp measurable_const)).mp ?_
    rw [hμ, originalDesign]
    exact ((withDensity_absolutelyContinuous _ _).trans
      (Measure.restrict_le_self.absolutelyContinuous)).ae_le ht
  have hfst : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ t := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (measurable_ne measurable_fst measurable_const)]
    exact (ae_volume_ne t).mono (fun _ hx => Eventually.of_forall fun _ => hx)
  have hsnd : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ t := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (measurable_ne measurable_snd measurable_const)]
    exact Eventually.of_forall fun _ => ae_volume_ne t
  have hq : ∀ᵐ v ∂μ, v.val q ≠ t := by
    fin_cases q
    · exact he Prod.fst measurable_fst hfst
    · exact he Prod.snd measurable_snd hsnd
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ o : LEANG1.Observation ∂observationBase μ, o.1.val q ≠ t
  rw [observationBase, ← Measure.sum_fintype, Measure.ae_sum_iff]
  intro i
  exact (ae_map_iff ((measurable_id.prodMk measurable_const :
    Measurable (fun v : Schedule 1 => (v, i))).aemeasurable)
    (measurable_ne ((measurable_pi_apply q).comp
      (measurable_subtype_coe.comp measurable_fst)) measurable_const)).mpr hq

/-- Visits belonging to different subjects never coincide, up to a null event. -/
theorem ae_distinct_visits (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hμ : μ.map visitPair = originalDesign 0 1 j) (n : ℕ) :
    ∀ᵐ w ∂sampleLaw μ id n, ∀ i k : Fin n, i ≠ k → ∀ q q' : Fin 2,
      (w i).1.val q ≠ (w k).1.val q' := by
  letI := sampleLaw_probability μ validCDF_id n
  letI := observationLaw_probability μ validCDF_id
  obtain ⟨hind, hmap⟩ := LEANH1.sample_iid μ n
  simp only [ae_all_iff]
  intro i k hik q q'
  have hm : Measurable (fun w : Sample n => (w i, w k)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply k)
  have he := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply k).aemeasurable).mp
    (hind.indepFun hik)
  have hs : MeasurableSet {p : LEANG1.Observation × LEANG1.Observation |
      p.1.1.val q ≠ p.2.1.val q'} := measurable_ne
    ((measurable_pi_apply q).comp (measurable_subtype_coe.comp
      (measurable_fst.comp measurable_fst)))
    ((measurable_pi_apply q').comp (measurable_subtype_coe.comp
      (measurable_fst.comp measurable_snd)))
  apply (ae_map_iff hm.aemeasurable hs).mp
  rw [he, hmap, hmap, Measure.ae_prod_iff_ae_ae hs]
  exact Eventually.of_forall fun o =>
    (observation_visit_ne μ hμ q' (o.1.val q)).mono fun _ h => Ne.symm h

open LEANG2

private def informative (o : LEANG1.Observation) : LEANSW.Observation :=
  if o.2 = 0 then .left (o.1.val 0)
  else if o.2 = 1 then .middle (o.1.val 0) (o.1.val 1)
  else .right (o.1.val 1)

private theorem observations_eq {n : ℕ} (w : Sample n) :
    observations w = (List.ofFn w).map informative := by
  rw [List.map_ofFn, observations]
  congr 1
  funext i
  rcases hi : w i with ⟨v, mark⟩
  -- Identify the occupied cell on each of the three possible marks.
  change _ = informative (w i)
  rw [hi]
  fin_cases mark
  · rfl
  · have hm := occupied_middle v (0 : Fin 1)
    change occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) at hm
    simp only [Prod.fst, Prod.snd]
    erw [hm]
    rfl
  · have hm := occupied_last v
    change occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) at hm
    simp only [Prod.fst, Prod.snd]
    erw [hm]
    rfl

private theorem localized_is_visit (W : Set ℝ) (o : LEANG1.Observation) {t : ℝ}
    (ht : t ∈ (informative o |>.localize W id).map Prod.fst) :
    ∃ q : Fin 2, t = o.1.val q := by
  classical
  by_cases hu : o.1.val 0 ∈ W <;> by_cases hv : o.1.val 1 ∈ W <;>
    by_cases h0 : o.2 = 0 <;> by_cases h1 : o.2 = 1 <;>
    simp [informative, LEANSW.Observation.localize, hu, hv, h0, h1] at ht <;>
    first | exact ⟨0, ht.symm⟩ | exact ⟨1, ht.symm⟩

private theorem retained_nodup {n : ℕ} {w : Sample n}
    (h : ∀ i k : Fin n, i ≠ k → ∀ q q' : Fin 2, (w i).1.val q ≠ (w k).1.val q')
    (W : Set ℝ) :
    ((observations w |>.filterMap (LEANSW.Observation.localize W id)).map Prod.fst).Nodup := by
  rw [observations_eq, List.map_filterMap, List.filterMap_map]
  apply List.Pairwise.filterMap _ (R := fun o o' =>
    ∀ q q' : Fin 2, o.1.val q ≠ o'.1.val q') ?_
  · rw [List.pairwise_ofFn]
    exact fun i k hik => h i k hik.ne
  · intro o o' hne t ht t' ht' he
    obtain ⟨q, rfl⟩ := localized_is_visit W o ht
    obtain ⟨q', rfl⟩ := localized_is_visit W o' ht'
    exact hne q q' he

private theorem tail_is_retained {n : ℕ} {w : Sample n} {i : Fin n}
    {A : Set (ℝ × ℝ)} (hi : w i ∈ LEANH1.marked 0 A)
    {W : Set ℝ} (hu : (w i).1.val 0 ∈ W) :
    (w i).1.val 0 ∈ ((observations w |>.filterMap
      (LEANSW.Observation.localize W id)).map Prod.fst) := by
  classical
  rw [observations_eq, List.map_filterMap, List.filterMap_map]
  exact List.mem_filterMap.mpr ⟨w i, List.mem_ofFn.mpr ⟨i, rfl⟩,
    by simp [informative, hi.1, LEANSW.Observation.localize, hu]⟩

/-- The marked row supplies separation, distinctness and both occupied sides in
one data-only exception. The left-tail witness uses a fixed remote interval. -/
theorem geometry_exception (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    (n : ℕ) {x y r R δ c d m M : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδR : δ < R)
    (hx : x ∈ Ioo (0 : ℝ) 1) (ha : y - r * R ∈ Ioo (0 : ℝ) 1)
    (hb : y + r * R ∈ Ioo (0 : ℝ) 1)
    (hc : y + r * δ ≤ c) (hd : d ≤ 1) (hcd : c ≤ d) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hlower : ∀ p ∈ Ioo (y - r * δ) (y + r * δ) ×ˢ Ioo c d, m ≤ j p)
    (hupper : ∀ p ∈ Ioo (y - r * R) (y + r * R) ×ˢ
      Ioo (y - r * R) (y + r * R), j p ≤ M) :
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal ((n : ℝ) * M * ((y + r * R) - (y - r * R))^3) +
        (ENNReal.ofReal (Real.exp (-(n : ℝ) * (m * (y - r * δ) * (y - (y - r * δ)) * (d-c)))) +
         ENNReal.ofReal (Real.exp (-(n : ℝ) * (m * y * ((y + r * δ) - y) * (d-c))))))
      (fun w => y - r * R ∈ Ioo (0 : ℝ) 1 ∧ y + r * R ∈ Ioo (0 : ℝ) 1 ∧
        GoodWindow (observations w) ∅ x y r R δ) := by
  let W := Ioo (y - r * R) (y + r * R)
  have hsep := LEANH1.double_local_middle μ hj hμ
    (show y - r * R ≤ y + r * R by nlinarith [mul_pos hr (hδ.trans hδR)]) hM hupper n
  have hinnerL : y - r * R < y - r * δ := by nlinarith [mul_lt_mul_of_pos_left hδR hr]
  have hinnerR : y + r * δ < y + r * R := by nlinarith [mul_lt_mul_of_pos_left hδR hr]
  have hdelt : 0 < r * δ := mul_pos hr hδ
  have hoc := LEANH1.two_sided_tail_occupancy μ hj hμ
    (ha.1.trans hinnerL).le (by linarith : y - r * δ ≤ y)
    (by linarith : y ≤ y + r * δ) hc hd hcd hm hlower n
  have hdistinct := ae_distinct_visits μ hμ n
  obtain ⟨bad, _, hgood, hprob⟩ := hsep.union hoc
  refine LEANG3.Except.of_outer (le_trans (measure_mono (t := bad ∪
    {w | ¬ ∀ i k : Fin n, i ≠ k → ∀ q q' : Fin 2, (w i).1.val q ≠ (w k).1.val q'}) ?_) ?_)
  · intro w hw
    by_contra hb'
    have hg := hgood w (fun h => hb' (Or.inl h))
    have ht : ∀ i k : Fin n, i ≠ k → ∀ q q' : Fin 2, (w i).1.val q ≠ (w k).1.val q' :=
      not_not.mp (fun h => hb' (Or.inr h))
    apply hw
    refine ⟨ha, hb, hr, hδ, hδR, hx, ?_, retained_nodup ht W, ?_, ?_, by simp⟩
    · rw [observations_eq]
      intro o ho
      obtain ⟨o, ho', rfl⟩ := List.mem_map.mp ho
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ho'
      by_cases h0 : (w i).2 = 0
      · simp [informative, h0, LEANSW.Observation.separated]
      by_cases h1 : (w i).2 = 1
      · simpa [informative, h0, h1, LEANSW.Observation.separated, LEANH1.marked, W, visitPair]
          using hg.1 i
      · simp [informative, h0, h1, LEANSW.Observation.separated]
    · obtain ⟨i, hi⟩ := hg.2.1
      exact ⟨_, tail_is_retained hi ⟨hinnerL.trans hi.2.1.1,
        hi.2.1.2.trans (by linarith [hinnerR])⟩, ⟨hi.2.1.1.le, hi.2.1.2.le⟩⟩
    · obtain ⟨i, hi⟩ := hg.2.2
      exact ⟨_, tail_is_retained hi ⟨(by linarith [hinnerL] : y - r * R < y).trans hi.2.1.1,
        hi.2.1.2.trans hinnerR⟩, ⟨hi.2.1.1.le, hi.2.1.2.le⟩⟩
  · exact (measure_union_le _ _).trans (by rw [ae_iff.mp hdistinct, add_zero]; exact hprob)

/-- A local middle mark whose partner lies inside the wider cutoff band has
probability of order window width times squared cutoff width. This bound uses
the middle-cell likelihood, which controls the gap on each rectangle. -/
theorem cutoff_exception (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    (n : ℕ) {y a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hM : 0 ≤ M)
    (hupper : ∀ p ∈ Ioo (y-b) (y+b) ×ˢ Ioo (y-b) (y+b), j p ≤ M) :
    let W := Ioo (y-a) (y+a)
    let B := Ioo (y-b) (y+b)
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (16 * (n : ℝ) * M * a * b^2))
      (fun w => ∀ u v, LEANSW.Observation.middle u v ∈ observations w →
        (u ∈ W → v ∉ B) ∧ (v ∈ W → u ∉ B)) := by
  intro W B
  have hb := ha.trans hab
  have hW : MeasurableSet W := measurableSet_Ioo
  have hB : MeasurableSet B := measurableSet_Ioo
  have hWB : W ⊆ B := Ioo_subset_Ioo (by linarith) (by linarith)
  have hvolW : volume W = ENNReal.ofReal (2*a) := by
    dsimp [W]
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hvolB : volume B = ENNReal.ofReal (2*b) := by
    dsimp [B]
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hrect (A : Set (ℝ × ℝ)) (hA : MeasurableSet A)
      (hsub : A ⊆ B ×ˢ B) (hv : volume A = ENNReal.ofReal (2*a) * ENNReal.ofReal (2*b)) :
      LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (8 * (n : ℝ) * M * a * b^2))
        (fun w => ∀ i, w i ∉ LEANH1.marked 1 A) := by
    have htri : MeasurableSet (orderedTriangle 0 1) :=
      (measurable_fst measurableSet_Ioo).inter
        ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
    have hmass : observationLaw μ id (LEANH1.marked 1 A) ≤
        ENNReal.ofReal M * ENNReal.ofReal (2*b) *
          (ENNReal.ofReal (2*a) * ENNReal.ofReal (2*b)) := by
      rw [LEANH1.compact_marked_probability μ hj hμ 1 hA]
      simp only [one_ne_zero, if_false, if_true]
      calc
        _ ≤ ∫⁻ _ in A ∩ orderedTriangle 0 1, ENNReal.ofReal M * ENNReal.ofReal (2*b) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (hA.inter htri)] with p hp
          obtain ⟨hu, hv⟩ := hsub hp.1
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hupper p ⟨hu, hv⟩))
            (ENNReal.ofReal_le_ofReal (by linarith [hu.1, hv.2]))
        _ ≤ _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, ← hv]
          exact mul_le_mul_left' (measure_mono inter_subset_left) _
    refine (LEANH1.marked_avoidance μ n (LEANH1.measurableSet_marked hA)).mono ?_ (fun _ h => h)
    calc
      _ ≤ (n : ℝ≥0∞) * (ENNReal.ofReal M * ENNReal.ofReal (2*b) *
          (ENNReal.ofReal (2*a) * ENNReal.ofReal (2*b))) := mul_le_mul_left' hmass _
      _ = _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*a),
          ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (mul_nonneg hM (by positivity)),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1
        ring
  have h1 := hrect (W ×ˢ B) (hW.prod hB) (fun _ hp => ⟨hWB hp.1, hp.2⟩) (by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact congrArg₂ (· * ·) hvolW hvolB)
  have h2 := hrect (B ×ˢ W) (hB.prod hW) (fun _ hp => ⟨hp.1, hWB hp.2⟩) (by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    rw [mul_comm]
    exact congrArg₂ (· * ·) hvolW hvolB)
  refine (h1.union h2).mono ?_ ?_
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · intro w hw u v huv
    rw [observations_eq] at huv
    obtain ⟨o, ho, he⟩ := List.mem_map.mp huv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ho
    by_cases h0 : (w i).2 = 0
    · simp [informative, h0] at he
    by_cases h1' : (w i).2 = 1
    · simp only [informative, if_neg h0, if_pos h1', LEANSW.Observation.middle.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨fun hu hv => hw.1 i ⟨h1', hu, hv⟩, fun hv hu => hw.2 i ⟨h1', hu, hv⟩⟩
    · simp [informative, h0, h1'] at he

#print axioms ae_distinct_visits
#print axioms geometry_exception
#print axioms cutoff_exception

end GW.LEANI2
