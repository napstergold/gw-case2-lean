import GW.LEANMIX.Reduction
import GW.LEANMIX.Quantile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF

open MeasureTheory Set
open Filter
open scoped ENNReal BigOperators Topology

namespace GW.LEANG1

open LEANMIX

abbrev Observation := Schedule 1 × Fin 3
abbrev Sample (n : ℕ) := Fin n → Observation

noncomputable def observationBase (μ : Measure (Schedule 1)) : Measure Observation :=
  ∑ i : Fin 3, μ.map (fun v => (v, i))

noncomputable def observationLaw (μ : Measure (Schedule 1)) (F : ℝ → ℝ) :
    Measure Observation :=
  (observationBase μ).withDensity (fun o => ENNReal.ofReal (cellMass F (occupied o.1 o.2)))

def reduce (o : Observation) : Cell := occupied o.1 o.2

theorem measurable_reduce : Measurable reduce := measurable_occupied_prod 1

private theorem observationLaw_apply (μ : Measure (Schedule 1)) {F : ℝ → ℝ}
    (hF : Measurable F) {s : Set Observation} (hs : MeasurableSet s) :
    observationLaw μ F s =
      ∫⁻ v, ∑ i : Fin 3, s.indicator (fun o => ENNReal.ofReal (cellMass F (reduce o))) (v, i)
        ∂μ := by
  rw [observationLaw, withDensity_apply _ hs, ← lintegral_indicator hs]
  simp only [observationBase, lintegral_finset_sum_measure]
  have hg : Measurable (s.indicator (fun o => ENNReal.ofReal (cellMass F (reduce o)))) :=
    ((measurable_cellMass hF).ennreal_ofReal.comp measurable_reduce).indicator hs
  have hp (i : Fin 3) : Measurable (fun v : Schedule 1 => (v, i)) :=
    measurable_id.prodMk measurable_const
  rw [lintegral_finset_sum Finset.univ (fun i _ =>
    show Measurable (fun v => s.indicator (fun o => ENNReal.ofReal (cellMass F (reduce o))) (v, i)) from
      hg.comp (hp i))]
  exact Finset.sum_congr rfl (fun i _ => lintegral_map hg (hp i))

/-- The two original-time cuts of the quantile schedule are compared to an
independent event time. Equality goes into the cell on the left. -/
noncomputable def observe (Q : ℝ → ℝ) (p : Schedule 1 × ℝ) : Observation :=
  (p.1, if p.2 ≤ Q (p.1.val 0) then 0 else if p.2 ≤ Q (p.1.val 1) then 1 else 2)

theorem measurable_observe {Q : ℝ → ℝ} (hQ : Measurable Q) : Measurable (observe Q) :=
  measurable_fst.prodMk <|
    measurable_const.ite
      (measurableSet_le measurable_snd (hQ.comp ((measurable_visit 0).comp measurable_fst)))
      (measurable_const.ite
        (measurableSet_le measurable_snd (hQ.comp ((measurable_visit 1).comp measurable_fst)))
        measurable_const)

/-- The independent experiment has the full likelihood density with respect
to the design times counting measure on the three marks. -/
theorem observe_map (μ : Measure (Schedule 1)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {Q : ℝ → ℝ} (hm : Measurable Q) (hQ : MonotoneOn Q (Ioo 0 1)) :
    (μ.prod ν).map (observe Q) = observationLaw μ (ProbabilityTheory.cdf ν ∘ Q) := by
  classical
  let F : ℝ → ℝ := ProbabilityTheory.cdf ν ∘ Q
  ext s hs
  rw [Measure.map_apply (measurable_observe hm) hs, Measure.prod_apply (measurable_observe hm hs),
    observationLaw_apply μ ((ProbabilityTheory.monotone_cdf ν).measurable.comp hm) hs]
  apply lintegral_congr
  intro v
  let c : Fin 3 → Set ℝ := fun i => {x | (observe Q (v, x)).2 = i}
  have huv : Q (v.val 0) ≤ Q (v.val 1) :=
    hQ (v.property.2 _) (v.property.2 _) (v.property.1.monotone (by decide))
  have h₀ : c 0 = Iic (Q (v.val 0)) := by
    ext x
    by_cases hx : x ≤ Q (v.val 0)
    · simp [c, observe, hx]
    · by_cases hy : x ≤ Q (v.val 1) <;> simp [c, observe, hx, hy]
  have h₁ : c 1 = Ioc (Q (v.val 0)) (Q (v.val 1)) := by
    ext x
    by_cases hx : x ≤ Q (v.val 0)
    · simp [c, observe, hx, not_lt.mpr hx]
    · by_cases hy : x ≤ Q (v.val 1) <;> simp [c, observe, hx, hy, lt_of_not_ge hx]
  have h₂ : c 2 = Ioi (Q (v.val 1)) := by
    ext x
    by_cases hy : x ≤ Q (v.val 1)
    · by_cases hx : x ≤ Q (v.val 0) <;> simp [c, observe, hx, hy, not_lt.mpr hy]
    · have hx : ¬ x ≤ Q (v.val 0) := fun h => hy (h.trans huv)
      simp [c, observe, hx, hy, lt_of_not_ge hy]
  have hmeas (i : Fin 3) : MeasurableSet (c i) := by
    fin_cases i
    · change MeasurableSet (c 0)
      rw [h₀]
      exact measurableSet_Iic
    · change MeasurableSet (c 1)
      rw [h₁]
      exact measurableSet_Ioc
    · change MeasurableSet (c 2)
      rw [h₂]
      exact measurableSet_Ioi
  have hmass (i : Fin 3) : ν (c i) = ENNReal.ofReal (cellMass F (reduce (v, i))) := by
    fin_cases i
    · exact (congrArg ν h₀).trans (ProbabilityTheory.ofReal_cdf ν _).symm
    · change ν (c 1) = ENNReal.ofReal (cellMass F (reduce (v, 1)))
      rw [h₁, ← ProbabilityTheory.measure_cdf ν, StieltjesFunction.measure_Ioc]
      simp [reduce, F, cellMass,
        show occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) from occupied_middle v 0]
    · change ν (c 2) = ENNReal.ofReal (cellMass F (reduce (v, 2)))
      rw [h₂, ← ProbabilityTheory.measure_cdf ν,
        StieltjesFunction.measure_Ioi _ (ProbabilityTheory.tendsto_cdf_atTop ν)]
      simp [reduce, F, cellMass,
        show occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) from occupied_last v]
  let d (i : Fin 3) : Set ℝ := if (v, i) ∈ s then c i else ∅
  have hd (i : Fin 3) : d i ⊆ c i := by
    by_cases hi : (v, i) ∈ s <;> simp [d, hi]
  have hpre : Prod.mk v ⁻¹' (observe Q ⁻¹' s) = ⋃ i, d i := by
    ext x
    constructor
    · intro hx
      change observe Q (v, x) ∈ s at hx
      refine mem_iUnion.mpr ⟨(observe Q (v, x)).2, ?_⟩
      simpa only [d, if_pos (show (v, (observe Q (v, x)).2) ∈ s from hx)] using
        (show x ∈ c (observe Q (v, x)).2 from rfl)
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hi' : (observe Q (v, x)).2 = i := hd i hi
      have hsi : (v, i) ∈ s := by
        by_cases hsi : (v, i) ∈ s
        · exact hsi
        · simp only [d, if_neg hsi, mem_empty_iff_false] at hi
      change observe Q (v, x) ∈ s
      rwa [show observe Q (v, x) = (v, i) from Prod.ext rfl hi']
  rw [hpre, measure_iUnion (fun i j hij => disjoint_left.mpr fun _ hi hj =>
    hij ((hd i hi : (observe Q (v, _)).2 = i).symm.trans (hd j hj)))
    (fun i => by by_cases hi : (v, i) ∈ s <;> simp [d, hi, hmeas]),
    tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (v, i) ∈ s <;> simp [d, hi, hmass, F]

theorem observationLaw_probability (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF : ValidCDF F) : IsProbabilityMeasure (observationLaw μ F) := by
  constructor
  rw [observationLaw_apply μ hF.1.measurable MeasurableSet.univ]
  simp only [indicator_univ]
  have h (v : Schedule 1) :
      ∑ i : Fin 3, ENNReal.ofReal (cellMass F (reduce (v, i))) = 1 := by
    change ∑ i : Fin 3, ENNReal.ofReal (cellMass F (occupied v i)) = 1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => cellMass_nonneg hF v i)]
    rw [sum_cellMass, ENNReal.ofReal_one]
  simp only [h, lintegral_const, measure_univ, mul_one]

noncomputable def sampleLaw (μ : Measure (Schedule 1)) (F : ℝ → ℝ) (n : ℕ) :
    Measure (Sample n) :=
  Measure.pi (fun _ => observationLaw μ F)

theorem sampleLaw_probability (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF : ValidCDF F) (n : ℕ) : IsProbabilityMeasure (sampleLaw μ F n) := by
  letI := observationLaw_probability μ hF
  unfold sampleLaw
  infer_instance

private theorem lintegral_pi_prod {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {n : ℕ} (g : Fin n → α → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    (∫⁻ s : Fin n → α, ∏ i, g i (s i) ∂Measure.pi (fun _ => μ)) =
      ∏ i, ∫⁻ x, g i x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm e
    have htail : Measurable (fun s : Fin n → α => ∏ i, g i.succ (s i)) :=
      Finset.measurable_prod _ (fun i _ => (hg i.succ).comp (measurable_pi_apply i))
    calc
      _ = ∫⁻ p : α × (Fin n → α), g 0 p.1 * (∏ i, g i.succ (p.2 i))
          ∂μ.prod (Measure.pi (fun _ => μ)) := by
        rw [← he.lintegral_comp_emb e.symm.measurableEmbedding]
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, cast_eq]
      _ = _ := by
        rw [lintegral_prod_mul (hg 0).aemeasurable htail.aemeasurable,
          ih _ (fun i => hg i.succ), Fin.prod_univ_succ]

/-- The full finite-sample likelihood is a density, for all candidates and
all finite sample sizes. The reference measure does not depend on the candidate. -/
theorem sampleLaw_withDensity (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF : ValidCDF F) (n : ℕ) :
    sampleLaw μ F n = (Measure.pi (fun _ : Fin n => observationBase μ)).withDensity
      (fun s => ENNReal.ofReal (fullLikelihood (fun _ => 1) s F)) := by
  classical
  letI := observationLaw_probability μ hF
  letI : IsFiniteMeasure (observationBase μ) := by
    unfold observationBase
    infer_instance
  have hg : Measurable (fun o : Observation => ENNReal.ofReal (cellMass F (reduce o))) :=
    (measurable_cellMass hF.1.measurable).ennreal_ofReal.comp measurable_reduce
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp only [observationLaw, withDensity_apply _ (hs _)]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [← lintegral_indicator (hs _)]
  change _ = ∏ i, ∫⁻ x, (s i).indicator
    (fun o => ENNReal.ofReal (cellMass F (reduce o))) x ∂observationBase μ
  rw [← lintegral_pi_prod (observationBase μ) _ (fun i => hg.indicator (hs i))]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ univ.pi s
  · have hwi := mem_univ_pi.mp hw
    simp only [indicator_of_mem hw, indicator_of_mem (hwi _)]
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ => cellMass_nonneg hF (w i).1 (w i).2)
  · rw [indicator_of_not_mem hw]
    obtain ⟨i, hi⟩ : ∃ i, w i ∉ s i := by simpa [mem_univ_pi] using hw
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_not_mem hi _)).symm

/-- The sample law at the truth is the pushforward of independent original
event times and independent schedules, under the inverse-CDF observation map. -/
theorem sampleLaw_from_independent (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {Q : ℝ → ℝ} (hm : Measurable Q)
    (hmono : MonotoneOn Q (Ioo 0 1))
    (hinv : ∀ y ∈ Ioo (0 : ℝ) 1, ProbabilityTheory.cdf ν (Q y) = y) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => μ.prod ν)).map (fun s i => observe Q (s i)) =
      sampleLaw μ id n := by
  have hlaw : (μ.prod ν).map (observe Q) = observationLaw μ id := by
    rw [observe_map μ ν hm hmono]
    apply congrArg ((observationBase μ).withDensity)
    funext o
    obtain ⟨v, i⟩ := o
    have h (j : Fin 2) : ProbabilityTheory.cdf ν (Q (v.val j)) = v.val j :=
      hinv _ (v.property.2 j)
    fin_cases i
    · exact congrArg ENNReal.ofReal (h 0)
    · change ENNReal.ofReal (cellMass (ProbabilityTheory.cdf ν ∘ Q) (occupied v 1)) =
        ENNReal.ofReal (cellMass id (occupied v 1))
      rw [show occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) from occupied_middle v 0]
      simp [cellMass, h]
    · change ENNReal.ofReal (cellMass (ProbabilityTheory.cdf ν ∘ Q) (occupied v 2)) =
        ENNReal.ofReal (cellMass id (occupied v 2))
      rw [show occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) from occupied_last v]
      simp [cellMass, h]
  letI := observationLaw_probability μ validCDF_id
  exact (measurePreserving_pi _ _ (fun _ => ⟨measurable_observe hm, hlaw⟩)).map_eq

theorem sample_reduction (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF : ValidCDF F) (n : ℕ) :
    (sampleLaw μ F n).map (fun s i => reduce (s i)) =
      Measure.pi (fun _ : Fin n => (observationLaw μ F).map reduce) := by
  letI := observationLaw_probability μ hF
  letI : IsProbabilityMeasure ((observationLaw μ F).map reduce) :=
    isProbabilityMeasure_map measurable_reduce.aemeasurable
  exact (measurePreserving_pi _ _ (fun _ => ⟨measurable_reduce, rfl⟩)).map_eq

/-- The maximizing fibre includes every monotone interpolation of its observed values. -/
def fits {n : ℕ} (s : Sample n) : Set (ℝ → ℝ) :=
  {F | ValidCDF F ∧ ∀ G, ValidCDF G →
    fullLikelihood (fun _ => 1) s G ≤ fullLikelihood (fun _ => 1) s F}

theorem fits_occupied {n : ℕ} (s : Sample n) :
    fits s = {F | ValidCDF F ∧ ∀ G, ValidCDF G →
      reducedLikelihood (reduce ∘ s) G ≤ reducedLikelihood (reduce ∘ s) F} := by
  ext F
  exact maximizing_iff (fun _ => 1) s {F | ValidCDF F} F

/-- A finite order type determines the possible values of all monotone interpolants. -/
private theorem transport_values {ι : Type*} {a b : ι → ℝ}
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hab : ∀ i j, a i ≤ a j ↔ b i ≤ b j)
    {F : ℝ → ℝ} (hF : ValidCDF F) :
    ∃ G, ValidCDF G ∧ ∀ i, G (b i) = F (a i) := by
  let levels (x : ℝ) : Set ℝ := insert 0 ((F ∘ a) '' {i | b i ≤ x})
  have hn (x : ℝ) : (levels x).Nonempty := ⟨0, mem_insert _ _⟩
  have hb (x : ℝ) : BddAbove (levels x) := by
    refine ⟨1, ?_⟩
    rintro _ (rfl | ⟨i, _, rfl⟩)
    · exact zero_le_one
    · exact (hF.2 _ (ha i)).2
  refine ⟨fun x => sSup (levels x), ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    apply csSup_le_csSup (hb _) (hn _)
    rintro _ (rfl | ⟨i, hi, rfl⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨i, hi.trans hxy, rfl⟩
  · intro x _
    exact ⟨le_csSup (hb _) (mem_insert _ _), csSup_le (hn _) (by
      rintro _ (rfl | ⟨i, _, rfl⟩)
      · exact zero_le_one
      · exact (hF.2 _ (ha i)).2)⟩
  · intro i
    apply le_antisymm (csSup_le (hn _) ?_) (le_csSup (hb _) (mem_insert_of_mem _ ⟨i, show b i ≤ b i from le_rfl, rfl⟩))
    rintro _ (rfl | ⟨j, hj, rfl⟩)
    · exact (hF.2 _ (ha i)).1
    · exact hF.1 ((hab j i).2 hj)

private def coords {n : ℕ} (y : ℝ) (s : Sample n) : Option (Fin n × Fin 2) → ℝ
  | none => y
  | some (i, j) => (s i).1.val j

private theorem transport_likelihood {n : ℕ} {s t : Sample n} {y : ℝ}
    (hm : ∀ i, (s i).2 = (t i).2) {F G : ℝ → ℝ}
    (h : ∀ j, G (coords y t j) = F (coords y s j)) :
    fullLikelihood (fun _ => 1) s F = fullLikelihood (fun _ => 1) t G := by
  apply Finset.prod_congr rfl
  intro i _
  have h₀ := h (some (i, 0))
  have h₁ := h (some (i, 1))
  simp only [coords] at h₀ h₁
  change cellMass F (occupied (s i).1 (s i).2) = cellMass G (occupied (t i).1 (t i).2)
  rw [← hm]
  have hlast (v : Schedule 1) : occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) :=
    occupied_last v
  have hmid (v : Schedule 1) : occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) :=
    occupied_middle v 0
  generalize (s i).2 = j
  fin_cases j <;> simp [hlast, hmid, cellMass, ← h₀, ← h₁, coords]

private noncomputable def pattern {n : ℕ} (y : ℝ) (s : Sample n) :
    (Fin n → Fin 3) × ((Option (Fin n × Fin 2) × Option (Fin n × Fin 2)) → Bool) :=
  (fun i => (s i).2, fun p => decide (coords y s p.1 ≤ coords y s p.2))

private theorem pattern_measurable {n : ℕ} (y : ℝ) : Measurable (@pattern n y) := by
  have hc (i : Option (Fin n × Fin 2)) : Measurable (fun s : Sample n => coords y s i) := by
    cases i with
    | none => exact measurable_const
    | some p =>
      exact (measurable_visit p.2).comp (measurable_fst.comp (measurable_pi_apply p.1))
  refine (measurable_pi_iff.mpr (fun i => measurable_snd.comp (measurable_pi_apply i))).prodMk
    (measurable_pi_iff.mpr (fun p => ?_))
  apply measurable_to_bool
  simpa [pattern, Set.preimage, Set.setOf_app_iff] using measurableSet_le (hc p.1) (hc p.2)

/-- The existential event for all maximizing interpolants is Borel, including
samples with ties or a visit at the target. -/
theorem measurableSet_someBelow {n : ℕ} {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    MeasurableSet {s : Sample n | ∃ F ∈ fits s, F y ≤ x} := by
  classical
  let e : Set (Sample n) := {s | ∃ F ∈ fits s, F y ≤ x}
  have hcoord (s : Sample n) (i) : coords y s i ∈ Ioo (0 : ℝ) 1 := by
    cases i with
    | none => exact hy
    | some p => exact (s p.1).1.property.2 p.2
  have hsat {s t : Sample n} (hp : pattern y s = pattern y t) (hs : s ∈ e) : t ∈ e := by
    have hm (i) : (s i).2 = (t i).2 := congrFun (congrArg Prod.fst hp) i
    have ho (i j) : coords y s i ≤ coords y s j ↔ coords y t i ≤ coords y t j := by
      simpa [pattern] using congrFun (congrArg Prod.snd hp) (i, j)
    obtain ⟨F, ⟨hF, hmax⟩, hx⟩ := hs
    obtain ⟨G, hG, heq⟩ := transport_values (hcoord s) ho hF
    refine ⟨G, ⟨hG, ?_⟩, (heq none).trans_le hx⟩
    intro G' hG'
    obtain ⟨F', hF', heq'⟩ := transport_values (hcoord t) (fun i j => (ho i j).symm) hG'
    rw [← transport_likelihood hm heq, transport_likelihood (fun i => (hm i).symm) heq']
    exact hmax F' hF'
  suffices he : e = pattern y ⁻¹' (pattern y '' e) by
    change MeasurableSet e
    rw [he]
    exact pattern_measurable y (Set.to_countable _).measurableSet
  exact Subset.antisymm (subset_preimage_image _ _) (by
    rintro t ⟨s, hs, hst⟩
    exact hsat hst hs)

/-- Pull the finite-sample event back to a common sample space used by an
asymptotic statement. -/
theorem measurableSet_someBelow_comp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {s : Ω → Sample n} (hs : Measurable s) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    MeasurableSet {ω : Ω | ∃ F ∈ fits (s ω), F y - x ≤ 0} := by
  simpa only [sub_nonpos] using hs (measurableSet_someBelow (n := n) hy x)

def orderedTriangle (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a b ∧ p.1 < p.2}

private theorem measurableSet_triangle (a b : ℝ) : MeasurableSet (orderedTriangle a b) :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))

def visitPair (v : Schedule 1) : ℝ × ℝ := (v.val 0, v.val 1)

private def pairEquiv : Schedule 1 ≃ᵐ orderedTriangle 0 1 := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have h (v : Fin 2 → ℝ) :
      (StrictMono v ∧ ∀ i, v i ∈ Ioo (0 : ℝ) 1) ↔ e v ∈ orderedTriangle 0 1 := by
    have hs : StrictMono v ↔ v 0 < v 1 := by
      rw [Fin.strictMono_iff_lt_succ]
      exact ⟨fun h => h 0, fun h i => by
        fin_cases i
        exact h⟩
    rw [hs, Fin.forall_fin_two]
    change (v 0 < v 1 ∧ v 0 ∈ Ioo 0 1 ∧ v 1 ∈ Ioo 0 1) ↔
      (v 0 ∈ Ioo 0 1 ∧ v 1 ∈ Ioo 0 1 ∧ v 0 < v 1)
    tauto
  exact {
    toFun := fun v => ⟨e v.val, (h v.val).1 v.property⟩
    invFun := fun p => ⟨e.symm p.val, (h _).2 (by simpa only [e.apply_symm_apply] using p.property)⟩
    left_inv := fun v => Subtype.ext (e.symm_apply_apply v.val)
    right_inv := fun p => Subtype.ext (e.apply_symm_apply p.val)
    measurable_toFun := (e.measurable.comp measurable_subtype_coe).subtype_mk
    measurable_invFun := (e.symm.measurable.comp measurable_subtype_coe).subtype_mk }

theorem visitPair_embedding : MeasurableEmbedding visitPair :=
  (MeasurableEmbedding.subtype_coe (measurableSet_triangle 0 1)).comp pairEquiv.measurableEmbedding

private theorem visitPair_range : range visitPair = orderedTriangle 0 1 := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    exact (pairEquiv v).property
  · intro hp
    exact ⟨pairEquiv.symm ⟨p, hp⟩, congrArg Subtype.val (pairEquiv.apply_symm_apply ⟨p, hp⟩)⟩

theorem image_triangle {a b : ℝ} {Q : ℝ → ℝ}
    (hQ : BijOn Q (Ioo 0 1) (Ioo a b)) (hmono : StrictMonoOn Q (Ioo 0 1)) :
    Prod.map Q Q '' orderedTriangle 0 1 = orderedTriangle a b := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hQ.mapsTo hx.1, hQ.mapsTo hx.2.1, hmono hx.1 hx.2.1 hx.2.2⟩
  · intro hp
    obtain ⟨x, hx, hx'⟩ := hQ.surjOn hp.1
    obtain ⟨y, hy, hy'⟩ := hQ.surjOn hp.2.1
    have hxy : x < y := by
      by_contra! hn
      have hle := hmono.monotoneOn hy hx hn
      rw [hx', hy'] at hle
      exact (not_le_of_gt hp.2.2) hle
    exact ⟨(x, y), ⟨hx, hy, hxy⟩, Prod.ext hx' hy'⟩

/-- The compact event law has the required CDF properties from continuity
of its density on the closed interval and normalization of the measure. -/
theorem compact_event_cdf {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 ≤ f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f)) :
    let F : ℝ → ℝ := ProbabilityTheory.cdf ν
    ContinuousOn F (Icc a b) ∧ F a = 0 ∧ F b = 1 ∧
      ∀ t ∈ Ioo a b, HasDerivAt F (f t) t := by
  let F : ℝ → ℝ := ProbabilityTheory.cdf ν
  let g : ℝ → ℝ := fun t => f (projIcc a b hab.le t)
  have hg : Continuous g := hcont.restrict.comp continuous_projIcc
  have hEq (t : ℝ) (ht : t ∈ Icc a b) : F t = ∫ x in a..t, g x := by
    have hinter : Iic t ∩ Icc a b = Icc a t := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h => ⟨h.2, h.1, h.2.trans ht.2⟩
    have hint : IntegrableOn f (Icc a t) :=
      (hcont.mono (Icc_subset_Icc_right ht.2)).integrableOn_compact isCompact_Icc
    have hnon : 0 ≤ᵐ[volume.restrict (Icc a t)] f :=
      (ae_restrict_mem measurableSet_Icc).mono fun x hx => hpos x ⟨hx.1, hx.2.trans ht.2⟩
    change ProbabilityTheory.cdf ν t = _
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, hν, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hinter]
    change (∫⁻ x in Icc a t, ENNReal.ofReal (f x)).toReal = _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnon, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnon),
      intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx =>
      congrArg f (congrArg Subtype.val (projIcc_of_mem hab.le ⟨hx.1, hx.2.trans ht.2⟩)).symm
  have hprimitive : ∀ t, HasDerivAt (fun y => ∫ x in a..y, g x) (g t) t :=
    fun t => (hg.integral_hasStrictDerivAt a t).hasDerivAt
  have hcontinuous : ContinuousOn (fun y => ∫ x in a..y, g x) (Icc a b) :=
    fun t _ => (hprimitive t).continuousAt.continuousWithinAt
  refine ⟨hcontinuous.congr hEq, ?_, ?_, ?_⟩
  · change F a = 0
    rw [hEq a (left_mem_Icc.mpr hab.le), intervalIntegral.integral_same]
  · change ProbabilityTheory.cdf ν b = _
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
    have hmass : ν (Iic b) = ν univ := by
      rw [hν, withDensity_apply _ measurableSet_Iic, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_restrict measurableSet_Iic, Measure.restrict_restrict MeasurableSet.univ,
        inter_eq_right.mpr (show Icc a b ⊆ Iic b from fun _ hx => hx.2), univ_inter]
    rw [hmass, measure_univ, ENNReal.toReal_one]
  · intro t ht
    have he : (fun y => ∫ x in a..y, g x) =ᶠ[𝓝 t] F :=
      (show ∀ᶠ y in 𝓝 t, y ∈ Ioo a b from isOpen_Ioo.mem_nhds ht).mono
        fun y hy => (hEq y (Ioo_subset_Icc_self hy)).symm
    have hgt : g t = f t := by
      unfold g
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
    rw [← hgt]
    exact (hprimitive t).congr_of_eventuallyEq he.symm

/-- The positive interior derivative and the two endpoint values determine a
continuous inverse on the whole unit interval, including the diagonal. -/
theorem compact_inverse {a b : ℝ} (hab : a < b) {F f : ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b)) (ha : F a = 0) (hb : F b = 1)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t ∧ 0 < f t) :
    ∃ Q : ℝ → ℝ, Continuous Q ∧ BijOn Q (Ioo 0 1) (Ioo a b) ∧
      StrictMonoOn Q (Ioo 0 1) ∧
      (∀ y ∈ Ioo 0 1, F (Q y) = y) ∧ (∀ t ∈ Ioo a b, Q (F t) = t) := by
  have hmono : StrictMonoOn F (Icc a b) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := f) (convex_Icc a b) hF
    · simpa only [interior_Icc] using fun t ht => (hf t ht).1.hasDerivWithinAt (s := Ioo a b)
    · simpa only [interior_Icc] using fun t ht => (hf t ht).2
  have hmaps : MapsTo F (Icc a b) (Icc 0 1) := by
    intro t ht
    rw [← ha, ← hb]
    exact ⟨hmono.monotoneOn (left_mem_Icc.mpr hab.le) ht ht.1,
      hmono.monotoneOn ht (right_mem_Icc.mpr hab.le) ht.2⟩
  have hmapsOpen : MapsTo F (Ioo a b) (Ioo 0 1) := by
    intro t ht
    rw [← ha, ← hb]
    exact ⟨hmono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self ht) ht.1,
      hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hab.le) ht.2⟩
  have hsurj : SurjOn F (Icc a b) (Icc 0 1) := by
    simpa only [ha, hb] using intermediate_value_Icc hab.le hF
  let e : Icc a b ≃o Icc (0 : ℝ) 1 := StrictMono.orderIsoOfSurjective
    (fun t => ⟨F t.val, hmaps t.property⟩)
    (fun x y hxy => hmono x.property y.property hxy)
    (by
      intro y
      obtain ⟨t, ht, hty⟩ := hsurj y.property
      exact ⟨⟨t, ht⟩, Subtype.ext hty⟩)
  let Q : ℝ → ℝ := fun y => (e.symm (projIcc 0 1 zero_le_one y)).val
  have hEq (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : F (Q y) = y := by
    unfold Q
    rw [projIcc_of_mem _ hy]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  have hLeft (t : ℝ) (ht : t ∈ Icc a b) : Q (F t) = t := by
    unfold Q
    rw [projIcc_of_mem _ (hmaps ht)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨t, ht⟩)
  have hstrict : StrictMonoOn Q (Ioo 0 1) := by
    intro x hx y hy hxy
    unfold Q
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hx), projIcc_of_mem _ (Ioo_subset_Icc_self hy)]
    exact e.symm.strictMono (show (⟨x, Ioo_subset_Icc_self hx⟩ : Icc (0 : ℝ) 1) <
      ⟨y, Ioo_subset_Icc_self hy⟩ from hxy)
  have hto : MapsTo Q (Ioo 0 1) (Ioo a b) := by
    intro y hy
    have hmem := (e.symm (projIcc 0 1 zero_le_one y)).property
    change Q y ∈ Icc a b at hmem
    have hy' := hEq y (Ioo_subset_Icc_self hy)
    refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
    · intro h
      rw [← h, ha] at hy'
      exact hy.1.ne hy'
    · intro h
      rw [h, hb] at hy'
      exact hy.2.ne hy'.symm
  refine ⟨Q, continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc),
    ⟨hto, hstrict.injOn, ?_⟩, hstrict,
    fun y hy => hEq y (Ioo_subset_Icc_self hy), fun t ht => hLeft t (Ioo_subset_Icc_self ht)⟩
  intro t ht
  exact ⟨F t, hmapsOpen ht, hLeft t (Ioo_subset_Icc_self ht)⟩

/-- The original design density is integrated only on the open triangle.
The diagonal value of its specified extension is handled separately. -/
noncomputable def originalDesign (a b : ℝ) (k : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (orderedTriangle a b)).withDensity (ENNReal.ofReal ∘ k)

noncomputable def compactScheduleLaw (a b : ℝ) (k : ℝ × ℝ → ℝ) (F : ℝ → ℝ) :
    Measure (Schedule 1) :=
  ((originalDesign a b k).map (Prod.map F F)).comap visitPair

noncomputable def quantileDensity (Q f : ℝ → ℝ) (k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  k (Q p.1, Q p.2) / (f (Q p.1) * f (Q p.2))

theorem compactDesign_quantile_density {a b : ℝ} {F Q f : ℝ → ℝ} {k : ℝ × ℝ → ℝ}
    (hF : Measurable F) (hQ : BijOn Q (Ioo 0 1) (Ioo a b))
    (hmono : StrictMonoOn Q (Ioo 0 1))
    (hinv : ∀ y ∈ Ioo (0 : ℝ) 1, F (Q y) = y)
    (hcont : ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousAt Q y)
    (hf : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f (Q y)) (Q y) ∧ 0 < f (Q y)) :
    (originalDesign a b k).map (Prod.map F F) = originalDesign 0 1 (quantileDensity Q f k) := by
  have he := adjacent_density_in_quantiles (k := ENNReal.ofReal ∘ k) hF hinv hcont hf
  change (((volume : Measure (ℝ × ℝ)).restrict (Prod.map Q Q '' orderedTriangle 0 1)).withDensity
      (ENNReal.ofReal ∘ k)).map (Prod.map F F) = _ at he
  rw [image_triangle hQ hmono] at he
  rw [originalDesign, he, originalDesign]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_triangle 0 1)] with p hp
  have hd : 0 ≤ 1 / (f (Q p.1) * f (Q p.2)) :=
    div_nonneg zero_le_one (mul_nonneg (hf _ hp.1).2.le (hf _ hp.2.1).2.le)
  change ENNReal.ofReal (1 / (f (Q p.1) * f (Q p.2))) * ENNReal.ofReal (k (Q p.1, Q p.2)) =
    ENNReal.ofReal (k (Q p.1, Q p.2) / (f (Q p.1) * f (Q p.2)))
  rw [← ENNReal.ofReal_mul hd, mul_comm]
  congr 1
  exact (div_eq_mul_one_div _ _).symm

theorem compactScheduleLaw_pair {a b : ℝ} {F Q f : ℝ → ℝ} {k : ℝ × ℝ → ℝ}
    (hF : Measurable F) (hQ : BijOn Q (Ioo 0 1) (Ioo a b))
    (hmono : StrictMonoOn Q (Ioo 0 1))
    (hinv : ∀ y ∈ Ioo (0 : ℝ) 1, F (Q y) = y)
    (hcont : ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousAt Q y)
    (hf : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f (Q y)) (Q y) ∧ 0 < f (Q y)) :
    (compactScheduleLaw a b k F).map visitPair = originalDesign 0 1 (quantileDensity Q f k) := by
  rw [compactScheduleLaw, visitPair_embedding.map_comap, visitPair_range,
    compactDesign_quantile_density hF hQ hmono hinv hcont hf]
  simp only [originalDesign, restrict_withDensity (measurableSet_triangle 0 1),
    Measure.restrict_restrict (measurableSet_triangle 0 1), inter_self]

/-- Recovering original visit times from the normalized schedule gives
the original inspection-pair law. -/
theorem compactScheduleLaw_original_pair {a b : ℝ} {F Q f : ℝ → ℝ} {k : ℝ × ℝ → ℝ}
    (hF : Measurable F) (hQ : BijOn Q (Ioo 0 1) (Ioo a b))
    (hmono : StrictMonoOn Q (Ioo 0 1))
    (hinv : ∀ y ∈ Ioo (0 : ℝ) 1, F (Q y) = y)
    (hcont : Continuous Q) (hleft : ∀ t ∈ Ioo a b, Q (F t) = t)
    (hf : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f (Q y)) (Q y) ∧ 0 < f (Q y)) :
    (compactScheduleLaw a b k F).map (Prod.map Q Q ∘ visitPair) = originalDesign a b k := by
  have hFm : Measurable (Prod.map F F) :=
    (hF.comp measurable_fst).prodMk (hF.comp measurable_snd)
  have hQm : Measurable (Prod.map Q Q) :=
    (hcont.measurable.comp measurable_fst).prodMk (hcont.measurable.comp measurable_snd)
  rw [← Measure.map_map hQm visitPair_embedding.measurable,
    compactScheduleLaw_pair hF hQ hmono hinv (fun _ _ => hcont.continuousAt) hf,
    ← compactDesign_quantile_density hF hQ hmono hinv (fun _ _ => hcont.continuousAt) hf,
    Measure.map_map hQm hFm]
  have ha : ∀ᵐ p ∂originalDesign a b k, p ∈ orderedTriangle a b :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_triangle a b))
  have he : Prod.map Q Q ∘ Prod.map F F =ᵐ[originalDesign a b k] id := by
    filter_upwards [ha] with p hp
    exact Prod.ext (hleft p.1 hp.1) (hleft p.2 hp.2.1)
  rw [Measure.map_congr he, Measure.map_id]

theorem diagonal_density {Q f F : ℝ → ℝ} (k : ℝ × ℝ → ℝ) {t : ℝ}
    (hQ : Q (F t) = t) :
    quantileDensity Q f k (F t, F t) = k (t, t) / f t ^ 2 := by
  simp only [quantileDensity, hQ, pow_two]

/-- The normalized design, viewed as a two-visit schedule, has mass one. -/
theorem compactScheduleLaw_probability {a b : ℝ} {F Q f : ℝ → ℝ} {k : ℝ × ℝ → ℝ}
    [IsProbabilityMeasure (originalDesign a b k)]
    (hF : Measurable F) (hQ : BijOn Q (Ioo 0 1) (Ioo a b))
    (hmono : StrictMonoOn Q (Ioo 0 1))
    (hinv : ∀ y ∈ Ioo (0 : ℝ) 1, F (Q y) = y)
    (hcont : ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousAt Q y)
    (hf : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f (Q y)) (Q y) ∧ 0 < f (Q y)) :
    IsProbabilityMeasure (compactScheduleLaw a b k F) := by
  constructor
  have hmass := Measure.map_apply (μ := compactScheduleLaw a b k F)
    visitPair_embedding.measurable (s := univ) MeasurableSet.univ
  rw [preimage_univ] at hmass
  rw [← hmass]
  have hm : Measurable (Prod.map F F) :=
    (hF.comp measurable_fst).prodMk (hF.comp measurable_snd)
  rw [compactScheduleLaw_pair hF hQ hmono hinv hcont hf,
    ← compactDesign_quantile_density hF hQ hmono hinv hcont hf,
    Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]

/-- Compact-design sampling starts from the independent original event time
and a normalized inspection pair. It yields the true occupied-cell likelihood,
the Jacobian density version, and its specified diagonal value. -/
theorem compact_experiment {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b)
    {f : ℝ → ℝ} (hcont : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)] :
    let F : ℝ → ℝ := ProbabilityTheory.cdf ν
    let μ := compactScheduleLaw a b k F
    ∃ Q : ℝ → ℝ, Continuous Q ∧
      (μ.map visitPair = originalDesign 0 1 (quantileDensity Q f k)) ∧
      (μ.map (Prod.map Q Q ∘ visitPair) = originalDesign a b k) ∧
      quantileDensity Q f k (F t₀, F t₀) = k (t₀, t₀) / f t₀ ^ 2 ∧
      F t₀ ∈ Ioo (0 : ℝ) 1 ∧ IsProbabilityMeasure μ ∧
      ∀ n, (Measure.pi (fun _ : Fin n => μ.prod ν)).map (fun s i => observe Q (s i)) =
        sampleLaw μ id n := by
  intro F μ
  have hab : a < b := ht.1.trans ht.2
  obtain ⟨hc, ha, hb, hd⟩ := compact_event_cdf hab hcont (fun t h => (hpos t h).le) ν hν
  have hf (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt F (f t) t ∧ 0 < f t :=
    ⟨hd t ht, hpos t (Ioo_subset_Icc_self ht)⟩
  obtain ⟨Q, hcontQ, hQ, hmono, hright, hleft⟩ := compact_inverse hab hc ha hb hf
  have hF : Measurable F := (ProbabilityTheory.monotone_cdf ν).measurable
  have hderiv (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :=
    hf (Q y) (hQ.mapsTo hy)
  letI : IsProbabilityMeasure μ :=
    compactScheduleLaw_probability hF hQ hmono hright (fun y _ => hcontQ.continuousAt) hderiv
  have hy : F t₀ ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨y, hy, he⟩ := hQ.surjOn ht
    have hy' : F (Q y) = y := hright y hy
    rwa [← he, hy']
  exact ⟨Q, hcontQ, compactScheduleLaw_pair hF hQ hmono hright
    (fun y _ => hcontQ.continuousAt) hderiv,
    compactScheduleLaw_original_pair hF hQ hmono hright hcontQ hleft hderiv,
    diagonal_density k (hleft _ ht), hy,
    inferInstance, sampleLaw_from_independent μ ν hcontQ.measurable hmono.monotoneOn hright⟩

#print axioms visitPair_embedding
#print axioms image_triangle
#print axioms compact_event_cdf
#print axioms compact_inverse
#print axioms compactDesign_quantile_density
#print axioms compactScheduleLaw_pair
#print axioms compactScheduleLaw_original_pair

#print axioms measurable_reduce
#print axioms measurable_observe
#print axioms observe_map
#print axioms observationLaw_probability
#print axioms sampleLaw_probability
#print axioms sampleLaw_withDensity
#print axioms sampleLaw_from_independent
#print axioms sample_reduction
#print axioms fits_occupied
#print axioms measurableSet_someBelow
#print axioms measurableSet_someBelow_comp
#print axioms diagonal_density
#print axioms compactScheduleLaw_probability
#print axioms compact_experiment

end GW.LEANG1
