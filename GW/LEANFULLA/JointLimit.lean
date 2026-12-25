import GW.LEANFULLA.JointMixed
import GW.LEANFULLA.JointCompactSample

/-! Theorem 4 for the compact and mixed experiments. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open private sigmaMk_embedding from GW.LEANFULLA.Experiment

private def compactCell (o : CompactObservation) : LEANMIX.Cell :=
  if o.2 = 0 then .inl o.1.1 else if o.2 = 1 then .inr (.inl o.1) else .inr (.inr o.1.2)

private theorem measurable_compactCell : Measurable compactCell :=
  (measurable_inl.comp (measurable_fst.comp measurable_fst)).ite
    (measurableSet_eq_fun measurable_snd measurable_const)
    ((measurable_inr.comp (measurable_inl.comp measurable_fst)).ite
      (measurableSet_eq_fun measurable_snd measurable_const)
      (measurable_inr.comp (measurable_inr.comp (measurable_snd.comp measurable_fst))))

private theorem compactLikelihood_eq_reduced {n : ℕ} (w : Fin n → CompactObservation) (F : ℝ → ℝ) :
    compactLikelihood w F = LEANMIX.reducedLikelihood (compactCell ∘ w) F := by
  apply Finset.prod_congr rfl
  intro i _
  simp only [compactCell, comp_apply]
  split_ifs <;> rfl

private theorem measurableSet_compact_thresholds {n d : ℕ} (t x : Fin d → ℝ) :
    MeasurableSet {w : Fin n → CompactObservation |
      ∀ F ∈ maximizingFits compactLikelihood w, ∀ j, F (t j) ≤ x j} ∧
    MeasurableSet {w : Fin n → CompactObservation |
      ∃ F ∈ maximizingFits compactLikelihood w, ∀ j, F (t j) ≤ x j} := by
  have hrow : Measurable (fun w : Fin n → CompactObservation => compactCell ∘ w) :=
    measurable_pi_lambda _ fun i => measurable_compactCell.comp (measurable_pi_apply i)
  obtain ⟨ha,hb⟩ := measurableSet_joint_cell_fitting_events (n := n) t x
  simpa only [preimage_setOf_eq, maximizingFits, mem_setOf_eq, compactLikelihood_eq_reduced] using
    And.intro (hrow ha) (hrow hb)

private theorem event_support_ordered {a b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hν : SmoothEventLaw a b ν f) : a < b := by
  by_contra! h
  have hzero : (volume : Measure ℝ).restrict (Icc a b) = 0 := by
    rw [Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]
    linarith
  exact IsProbabilityMeasure.ne_zero ν (by rw [hν.2.2,hzero,withDensity_zero_left])

set_option maxHeartbeats 800000 in
/-- The compact branch uses the same fit and threshold events after the
two-visit schedule is read as its original pair and cell mark. -/
theorem compact_joint_limit : CompactJointLimit := by
  intro a b ν f k hν hprob hk hk₀ d t htinj ht hdiag
  let D := LEANG1.originalDesign a b k
  letI : IsProbabilityMeasure D := hprob
  let H : ℝ → ℝ := cdf ν.toMeasure
  let Pc := compactSampleLaw ν.toMeasure D
  have hab := event_support_ordered hν
  obtain ⟨ρ,s₀,s₁,J,hρ,hd,hJ⟩ := compact_joint_design hab ν.toMeasure hν hk hk₀
  have hη : Measurable (Sigma.mk 1 : OriginalSchedule a b 1 → ScheduleDraw a b) :=
    (sigmaMk_embedding (X := OriginalSchedule a b) 1).measurable
  let η : ProbabilityMeasure (ScheduleDraw a b) := ProbabilityMeasure.map ρ hη.aemeasurable
  let P := sampleLaw η.toMeasure ν.toMeasure
  have hJpos (j : Fin d) : 0 < J (H (t j), H (t j)) := by
    rw [hJ _ (ht j)]
    exact div_pos (hdiag j) (pow_pos (hν.2.1 _ (Ioo_subset_Icc_self (ht j))) _)
  have hfactor (j : Fin d) : mixedFactor J (H (t j)) =
      (6 * f (t j) ^ 2 / k (t j,t j)) ^ (1 / 3 : ℝ) := by
    unfold mixedFactor
    rw [hJ _ (ht j)]
    congr 1
    rw [div_div_eq_mul_div]
  have h := mixed_joint_limit ν f η s₀ s₁ J hν hd t htinj ht hJpos
  let v (n : ℕ) (F : ℝ → ℝ) (j : Fin d) := scale n * (F (t j) - H (t j))
  have hmap (n : ℕ) : (P n).map compactRowOfSchedules = Pc n := by
    change (sampleLaw (ρ.toMeasure.map (Sigma.mk 1)) ν.toMeasure n).map _ = _
    rw [compactSampleLaw_of_twoVisit,hρ]
  have hrow (n : ℕ) : ∀ᵐ w ∂P n,
      maximizingFits compactLikelihood (compactRowOfSchedules w) = maximizingFits likelihood w :=
    (ae_twoVisit_sample ρ ν n).mono fun _ hw => compact_maximizingFits_of_row hw
  refine ⟨?_,?_⟩
  · intro fit hmeas hfit
    let lift (n : ℕ) (w : Sample a b n) := fit n (compactRowOfSchedules w)
    have hl (n : ℕ) (j : Fin d) : Measurable (fun w => lift n w (t j)) :=
      (hmeas n j).comp measurable_compactRowOfSchedules
    have hf (n : ℕ) : ∀ᵐ w ∂P n, lift n w ∈ maximizingFits likelihood w := by
      have hm := hfit n
      change ∀ᵐ w ∂Pc n, fit n w ∈ maximizingFits compactLikelihood w at hm
      rw [← hmap n] at hm
      filter_upwards [hrow n, ae_of_ae_map measurable_compactRowOfSchedules.aemeasurable hm] with w he hw
      exact he ▸ hw
    have hlift := h.1 lift hl hf
    intro g
    have hg (n : ℕ) : Measurable (fun w => v n (fit n w)) :=
      measurable_pi_lambda _ fun j => measurable_const.mul ((hmeas n j).sub measurable_const)
    have hcomp (n : ℕ) : (∫ w, g (v n (fit n w)) ∂Pc n) =
        ∫ w, g (v n (lift n w)) ∂P n := by
      rw [← hmap n]
      exact integral_map measurable_compactRowOfSchedules.aemeasurable
        (g.continuous.measurable.comp (hg n)).aestronglyMeasurable
    have htest : Tendsto (fun n => ∫ w, g (v n (lift n w)) ∂P n) atTop
        (𝓝 (∫ u, g (fun j => mixedFactor J (H (t j)) * u j) ∂ChernoffProduct d)) := hlift g
    change Tendsto (fun n => ∫ w, g (v n (fit n w)) ∂Pc n) atTop
      (𝓝 (∫ u, g (fun j => (6 * f (t j) ^ 2 / k (t j,t j)) ^ (1 / 3 : ℝ) * u j) ∂ChernoffProduct d))
    simp_rw [← hfactor]
    exact htest.congr' (Eventually.of_forall fun n => (hcomp n).symm)
  · intro z
    let A (n : ℕ) := {w : Fin n → CompactObservation |
      ∀ F ∈ maximizingFits compactLikelihood w, ∀ j, v n F j ≤ z j}
    let S (n : ℕ) := {w : Fin n → CompactObservation |
      ∃ F ∈ maximizingFits compactLikelihood w, ∀ j, v n F j ≤ z j}
    let A' (n : ℕ) := {w : Sample a b n |
      ∀ F ∈ maximizingFits likelihood w, ∀ j, v n F j ≤ z j}
    let S' (n : ℕ) := {w : Sample a b n |
      ∃ F ∈ maximizingFits likelihood w, ∀ j, v n F j ≤ z j}
    have he (n : ℕ) (hn : 2 ≤ n) : P n (A' n) = Pc n (A n) ∧ P n (S' n) = Pc n (S n) := by
      let x (j : Fin d) := H (t j) + LEANI1.scale n * z j
      have hx (F : ℝ → ℝ) (j : Fin d) : v n F j ≤ z j ↔ F (t j) ≤ x j :=
        LEANBP.normalized_le_iff hn _ _ _
      have hm : MeasurableSet (A n) ∧ MeasurableSet (S n) := by
        simpa only [A,S,hx] using measurableSet_compact_thresholds (n := n) t x
      rw [← hmap n, Measure.map_apply measurable_compactRowOfSchedules hm.1,
        Measure.map_apply measurable_compactRowOfSchedules hm.2]
      constructor <;> apply measure_congr
      · filter_upwards [hrow n] with w hw
        change (∀ F ∈ maximizingFits likelihood w, ∀ j, v n F j ≤ z j) =
          (∀ F ∈ maximizingFits compactLikelihood (compactRowOfSchedules w), ∀ j, v n F j ≤ z j)
        rw [hw]
      · filter_upwards [hrow n] with w hw
        change (∃ F ∈ maximizingFits likelihood w, ∀ j, v n F j ≤ z j) =
          (∃ F ∈ maximizingFits compactLikelihood (compactRowOfSchedules w), ∀ j, v n F j ≤ z j)
        rw [hw]
    have hA := (h.2 z).1.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n hn => (he n hn).1)
    have hS := (h.2 z).2.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n hn => (he n hn).2)
    simpa only [← hfactor] using And.intro hA hS

/-- Theorem 4, including both likelihood-fiber rectangle limits. -/
theorem joint_chernoff_limit : JointChernoffLimit :=
  ⟨compact_joint_limit, mixed_joint_limit⟩

#print axioms compact_joint_limit
#print axioms joint_chernoff_limit

end GW.LEANFULLA
