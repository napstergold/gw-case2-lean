import GW.LEANINT10.Main
import GW.LEANH4.Representative

/-! A measurable original-time NPMLE and its compact-design Chernoff limit. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANEXIST

open LEANG1 LEANMIX LEANINT10

noncomputable section

private def unitClock {a b : ℝ} (hab : a < b) : ℝ ≃o ℝ :=
  (OrderIso.addRight (-a)).trans (OrderIso.mulRight₀ (b - a)⁻¹ (inv_pos.mpr (sub_pos.mpr hab)))

private theorem unitClock_left {a b : ℝ} (hab : a < b) : unitClock hab a = 0 := by
  change (a + -a) * (b - a)⁻¹ = 0
  rw [add_neg_cancel, zero_mul]

private theorem unitClock_right {a b : ℝ} (hab : a < b) : unitClock hab b = 1 := by
  change (b + -a) * (b - a)⁻¹ = 1
  rw [← sub_eq_add_neg, mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne')]

private def scheduleOfPair (p : ℝ × ℝ) (hp : p ∈ orderedTriangle 0 1) : Schedule 1 :=
  ⟨![p.1, p.2], by
    refine ⟨?_, ?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      exact hp.2.2
    · intro i
      fin_cases i
      · exact hp.1
      · exact hp.2.1⟩

private theorem visitPair_scheduleOfPair (p : ℝ × ℝ) (hp : p ∈ orderedTriangle 0 1) :
    visitPair (scheduleOfPair p hp) = p := rfl

private def defaultSchedule : Schedule 1 :=
  scheduleOfPair (1 / 3, 2 / 3) (by norm_num [orderedTriangle])

/-- Invert the schedule embedding, using an arbitrary schedule off its range. -/
private def decodeSchedule : ℝ × ℝ → Schedule 1 :=
  Function.extend visitPair id (fun _ => defaultSchedule)

private theorem measurable_decodeSchedule : Measurable decodeSchedule :=
  visitPair_embedding.measurable_extend measurable_id measurable_const

private theorem visitPair_decodeSchedule {p : ℝ × ℝ} (hp : p ∈ orderedTriangle 0 1) :
    visitPair (decodeSchedule p) = p := by
  rw [← visitPair_scheduleOfPair p hp]
  unfold decodeSchedule
  rw [visitPair_embedding.injective.extend_apply]
  rfl

private def liftSample {n : ℕ} (e : ℝ ≃o ℝ) (s : OriginalSample n) : Sample n :=
  fun i => (decodeSchedule (Prod.map e e (s i).1), (s i).2)

private theorem measurable_liftSample {n : ℕ} (e : ℝ ≃o ℝ) :
    Measurable (@liftSample n e) := by
  have hpair : Measurable (Prod.map e e : ℝ × ℝ → ℝ × ℝ) :=
    (e.continuous.measurable.comp measurable_fst).prodMk
      (e.continuous.measurable.comp measurable_snd)
  exact measurable_pi_lambda _ fun i =>
    ((measurable_decodeSchedule.comp (hpair.comp measurable_fst)).prodMk measurable_snd).comp
      (measurable_pi_apply i)

private theorem originalRow_liftSample {a b : ℝ} {n : ℕ} (e : ℝ ≃o ℝ)
    (ha : e a = 0) (hb : e b = 1) (s : OriginalSample n)
    (hs : ∀ i, (s i).1 ∈ orderedTriangle a b) :
    originalRow e (liftSample e s) = s := by
  funext i
  have hi := hs i
  have hpair : Prod.map e e (s i).1 ∈ orderedTriangle 0 1 := by
    refine ⟨?_, ?_, e.strictMono hi.2.2⟩
    · rw [← ha, ← hb]
      exact ⟨e.strictMono hi.1.1, e.strictMono hi.1.2⟩
    · rw [← ha, ← hb]
      exact ⟨e.strictMono hi.2.1.1, e.strictMono hi.2.1.2⟩
  change (Prod.map e.symm e.symm (visitPair (decodeSchedule (Prod.map e e (s i).1))),
    (s i).2) = s i
  rw [visitPair_decodeSchedule hpair]
  apply Prod.ext
  · ext <;> exact e.symm_apply_apply _
  · rfl

/-- Select the quantile representative after affine normalization, then
transport its evaluation to the original time scale. -/
def originalRepresentative {a b : ℝ} (hab : a < b) (n : ℕ) (s : OriginalSample n)
    (t : ℝ) : ℝ :=
  LEANH4.representative (liftSample (unitClock hab) s) (unitClock hab t)

theorem measurable_originalRepresentative {a b : ℝ} (hab : a < b) (n : ℕ) :
    Measurable (fun p : OriginalSample n × ℝ => originalRepresentative hab n p.1 p.2) :=
  LEANH4.measurable_representative.comp
    (((measurable_liftSample (unitClock hab)).comp measurable_fst).prodMk
      ((unitClock hab).continuous.measurable.comp measurable_snd))

/-- Every sample with strictly ordered interior inspection pairs has a
maximizer given by the jointly measurable original-scale representative. -/
theorem originalRepresentative_mem_originalFits {a b : ℝ} (hab : a < b) (n : ℕ)
    (s : OriginalSample n) (hs : ∀ i, (s i).1 ∈ orderedTriangle a b) :
    originalRepresentative hab n s ∈ originalFits a b s := by
  let e := unitClock hab
  have ha : e a = 0 := unitClock_left hab
  have hb : e b = 1 := unitClock_right hab
  have hfit := (originalFits_transport e ha hb (liftSample e s)
    (originalRepresentative hab n s)).mpr (by
      simpa only [originalRepresentative, Function.comp_def, OrderIso.apply_symm_apply, e]
        using LEANH4.representative_mem_fits (liftSample e s))
  rwa [originalRow_liftSample e ha hb s hs] at hfit

/-- Measurable original-scale maximizing selection for every fixed sample size. -/
theorem exists_measurable_original_maximizer {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ F : OriginalSample n → ℝ → ℝ,
      Measurable (fun p : OriginalSample n × ℝ => F p.1 p.2) ∧
      ∀ s : OriginalSample n, (∀ i, (s i).1 ∈ orderedTriangle a b) → F s ∈ originalFits a b s :=
  ⟨originalRepresentative hab n, measurable_originalRepresentative hab n,
    originalRepresentative_mem_originalFits hab n⟩

/-- All inspection pairs belong to the ordered open triangle almost surely,
so the original-scale representative maximizes the observed likelihood. -/
theorem originalRepresentative_ae_mem_originalFits {a b : ℝ} (hab : a < b)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℝ × ℝ → ℝ)
    [IsProbabilityMeasure (originalDesign a b k)] (n : ℕ) :
    ∀ᵐ s ∂originalSampleLaw ν (originalDesign a b k) n,
      originalRepresentative hab n s ∈ originalFits a b s := by
  let η := originalDesign a b k
  have htriangle : MeasurableSet (orderedTriangle a b) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  suffices ∀ᵐ s ∂originalSampleLaw ν η n, ∀ i, (s i).1 ∈ orderedTriangle a b from
    this.mono (originalRepresentative_mem_originalFits hab n)
  have hm : Measurable (fun (s : Fin n → (ℝ × ℝ) × ℝ) i => originalObserve (s i)) :=
    measurable_pi_lambda _ fun i => measurable_originalObserve.comp (measurable_pi_apply i)
  have hset : MeasurableSet {s : OriginalSample n | ∀ i, (s i).1 ∈ orderedTriangle a b} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i => (measurable_fst.comp (measurable_pi_apply i)) htriangle
  rw [originalSampleLaw, ae_map_iff hm.aemeasurable hset, ae_all_iff]
  have hη : ∀ᵐ p ∂η, p ∈ orderedTriangle a b :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem htriangle)
  have hfst : (η.prod ν).map Prod.fst = η := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [← hfst] at hη
  have hprod := ae_of_ae_map measurable_fst.aemeasurable hη
  intro i
  exact (Measure.tendsto_eval_ae_ae (i := i) (μ := fun _ : Fin n => η.prod ν)).eventually hprod

/-- Under the compact smooth design assumptions, a jointly measurable
original-scale maximizing selection attains the Chernoff limit of Theorem 1. -/
theorem compact_design_limit_exists
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContDiff ℝ 2 k)
    (hk₀ : ∀ p, p.1 ∈ Icc a b → p.2 ∈ Icc a b → p.1 ≤ p.2 → 0 ≤ k p)
    (hkpos : 0 < k (t₀, t₀)) :
    ∃ chooseFit : (n : ℕ) → OriginalSample n → ℝ → ℝ,
    ∃ hmeas : ∀ n, Measurable (fun p : OriginalSample n × ℝ => chooseFit n p.1 p.2),
      (∀ n, ∀ᵐ s ∂originalSampleLaw ν (originalDesign a b k) n,
        chooseFit n s ∈ originalFits a b s) ∧
      let hvalue : ∀ n, Measurable (fun s => chooseFit n s t₀) :=
        fun n => (hmeas n).comp (measurable_id.prodMk measurable_const)
      let scaled := fun (n : ℕ) s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
        (chooseFit n s t₀ - cdf ν t₀)
      let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
      Tendsto (fun n => ProbabilityMeasure.map
        (⟨originalSampleLaw ν (originalDesign a b k) n, inferInstance⟩ :
          ProbabilityMeasure (OriginalSample n))
        (measurable_const.mul ((hvalue n).sub measurable_const) : Measurable (scaled n)).aemeasurable)
        atTop (𝓝 (LEANINT3.chernoffLaw.map
          (measurable_const.mul measurable_id : Measurable dilation).aemeasurable)) := by
  have hab := ht.1.trans ht.2
  have hfit := originalRepresentative_ae_mem_originalFits hab ν k
  refine ⟨originalRepresentative hab, measurable_originalRepresentative hab, hfit, ?_⟩
  exact compact_design_limit ht hf hpos ν hν k hk hk₀ hkpos (originalRepresentative hab)
    (fun n => (measurable_originalRepresentative hab n).comp (measurable_id.prodMk measurable_const))
    hfit

#print axioms measurable_originalRepresentative
#print axioms originalRepresentative_mem_originalFits
#print axioms exists_measurable_original_maximizer
#print axioms originalRepresentative_ae_mem_originalFits
#print axioms compact_design_limit_exists

end
end GW.LEANEXIST
