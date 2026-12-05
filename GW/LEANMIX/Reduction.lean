import GW.LEANMIX.Schedule
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory
open scoped ENNReal BigOperators

namespace GW.LEANMIX

/-- The mass of each stratum includes its mixing weight. There is no
deterministic upper bound on the number of visits. -/
abbrev Design := (n : ℕ) → Measure (Schedule n)

noncomputable def cellBaseAt (μ : Design) (n : ℕ) :
    Measure (Schedule n × Fin (n + 2)) :=
  ∑ i : Fin (n + 2), (μ n).map (fun v => (v, i))

noncomputable def cellBase (μ : Design) : Measure Cell :=
  Measure.sum fun n => ∑ i : Fin (n + 2), (μ n).map (fun v => occupied v i)

theorem measurable_occupied_prod (n : ℕ) :
    Measurable (fun p : Schedule n × Fin (n + 2) => occupied p.1 p.2) :=
  measurable_from_prod_countable (fun i => measurable_occupied i)

private theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {T : α → β} (hT : Measurable T) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ T)).map T = (μ.map T).withDensity f := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    Measure.restrict_map hT hs, lintegral_map hf hT]
  rfl

/-- On every stratum the full experiment has a cell-probability density.
Pushing it onto occupied cells gives the reduced experiment. -/
theorem occupied_cell_reduction (μ : Design) {F : ℝ → ℝ} (hF : Measurable F) :
    (Measure.sum fun n =>
      ((cellBaseAt μ n).withDensity (fun p => ENNReal.ofReal
        (cellMass F (occupied p.1 p.2)))).map (fun p => occupied p.1 p.2)) =
      (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass F c)) := by
  have hf := (measurable_cellMass hF).ennreal_ofReal
  have hbase (n : ℕ) : (cellBaseAt μ n).map (fun p => occupied p.1 p.2) =
      ∑ i : Fin (n + 2), (μ n).map (fun v => occupied v i) := by
    ext s hs
    simp only [cellBaseAt, Measure.map_apply (measurable_occupied_prod n) hs, Measure.finset_sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hpair : Measurable (fun v : Schedule n => (v, i)) :=
      measurable_id.prodMk measurable_const
    rw [Measure.map_apply hpair (measurable_occupied_prod n hs),
      Measure.map_apply (measurable_occupied i) hs]
    rfl
  rw [cellBase, withDensity_sum]
  congr 1
  funext n
  rw [← hbase n, ← map_withDensity_comp _ (measurable_occupied_prod n) hf]
  rfl

def fullLikelihood {m : ℕ} (n : Fin m → ℕ)
    (sample : (a : Fin m) → Schedule (n a) × Fin (n a + 2)) (F : ℝ → ℝ) : ℝ :=
  ∏ a, cellMass F (occupied (sample a).1 (sample a).2)

def reducedLikelihood {m : ℕ} (sample : Fin m → Cell) (F : ℝ → ℝ) : ℝ :=
  ∏ a, cellMass F (sample a)

/-- The parameter-dependent likelihood agrees for every finite sample
and every candidate, including zero-likelihood candidates. -/
theorem sample_likelihood_eq {m : ℕ} (n : Fin m → ℕ)
    (sample : (a : Fin m) → Schedule (n a) × Fin (n a + 2)) (F : ℝ → ℝ) :
    fullLikelihood n sample F =
      reducedLikelihood (fun a => occupied (sample a).1 (sample a).2) F := rfl

theorem maximizing_iff {m : ℕ} (n : Fin m → ℕ)
    (sample : (a : Fin m) → Schedule (n a) × Fin (n a + 2)) (candidates : Set (ℝ → ℝ))
    (F : ℝ → ℝ) :
    (F ∈ candidates ∧ ∀ G ∈ candidates, fullLikelihood n sample G ≤ fullLikelihood n sample F) ↔
    (F ∈ candidates ∧ ∀ G ∈ candidates,
      reducedLikelihood (fun a => occupied (sample a).1 (sample a).2) G ≤
        reducedLikelihood (fun a => occupied (sample a).1 (sample a).2) F) := Iff.rfl

theorem measurable_visit {n : ℕ} (i : Fin (n + 1)) :
    Measurable (fun v : Schedule n => v.val i) :=
  (measurable_pi_apply i).comp measurable_subtype_coe

noncomputable def visitMeasure (μ : Design) : Measure ℝ :=
  Measure.sum fun n => ∑ i : Fin (n + 1), (μ n).map (fun v => v.val i)

noncomputable def firstMeasure (μ : Design) : Measure ℝ :=
  Measure.sum fun n => (μ n).map (fun v => v.val 0)

noncomputable def lastMeasure (μ : Design) : Measure ℝ :=
  Measure.sum fun n => (μ n).map (fun v => v.val (Fin.last n))

noncomputable def adjacentMeasure (μ : Design) : Measure (ℝ × ℝ) :=
  Measure.sum fun n => ∑ i : Fin n, (μ n).map (fun v => (v.val i.castSucc, v.val i.succ))

private theorem adjacent_map_fst (μ : Design) :
    (adjacentMeasure μ).map Prod.fst =
      Measure.sum fun n => ∑ i : Fin n, (μ n).map (fun v => v.val i.castSucc) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  simp only [adjacentMeasure, Measure.sum_apply _ hs,
    Measure.sum_apply _ (measurable_fst hs), Measure.finset_sum_apply]
  congr 1
  funext n
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_apply ((measurable_visit i.castSucc).prodMk (measurable_visit i.succ))
      (measurable_fst hs), Measure.map_apply (measurable_visit i.castSucc) hs]
  rfl

private theorem adjacent_map_snd (μ : Design) :
    (adjacentMeasure μ).map Prod.snd =
      Measure.sum fun n => ∑ i : Fin n, (μ n).map (fun v => v.val i.succ) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs]
  simp only [adjacentMeasure, Measure.sum_apply _ hs,
    Measure.sum_apply _ (measurable_snd hs), Measure.finset_sum_apply]
  congr 1
  funext n
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_apply ((measurable_visit i.castSucc).prodMk (measurable_visit i.succ))
      (measurable_snd hs), Measure.map_apply (measurable_visit i.succ) hs]
  rfl

/-- Balance (B) as a measure identity. A visit is either first or a right
endpoint of an adjacent pair, and either last or a left endpoint of a pair. -/
theorem visit_balance (μ : Design) :
    firstMeasure μ + (adjacentMeasure μ).map Prod.snd = visitMeasure μ ∧
    lastMeasure μ + (adjacentMeasure μ).map Prod.fst = visitMeasure μ := by
  constructor
  · ext s hs
    rw [adjacent_map_snd]
    simp only [firstMeasure, visitMeasure, Measure.add_apply, Measure.sum_apply _ hs,
      Measure.finset_sum_apply, ← ENNReal.tsum_add, Fin.sum_univ_succ]
  · ext s hs
    rw [adjacent_map_fst]
    simp only [lastMeasure, visitMeasure, Measure.add_apply, Measure.sum_apply _ hs,
      Measure.finset_sum_apply, ← ENNReal.tsum_add, Fin.sum_univ_castSucc, add_comm]

/-- With two visits almost surely, the two tail measures add up to
the entire visit-count measure. -/
theorem two_visit_tail_domination (μ : Design) (hμ : ∀ n ≠ 1, μ n = 0) :
    visitMeasure μ = firstMeasure μ + lastMeasure μ := by
  ext s hs
  simp only [visitMeasure, firstMeasure, lastMeasure, Measure.add_apply,
    Measure.sum_apply _ hs, Measure.finset_sum_apply]
  have hzero (n : ℕ) (hn : n ≠ 1) :
      (∑ i : Fin (n + 1), ((μ n).map (fun v => v.val i)) s) = 0 := by
    simp [hμ n hn]
  rw [tsum_eq_single 1 hzero,
    tsum_eq_single 1 (fun n hn => by simp [hμ n hn]),
    tsum_eq_single 1 (fun n hn => by simp [hμ n hn])]
  simp [Fin.sum_univ_two]

noncomputable def rowMeasure (μ : Design) : Measure ℝ :=
  (firstMeasure μ + (adjacentMeasure μ).map Prod.snd) +
    (lastMeasure μ + (adjacentMeasure μ).map Prod.fst)

theorem rowMeasure_eq (μ : Design) :
    rowMeasure μ = (2 : ℝ≥0∞) • visitMeasure μ := by
  rw [rowMeasure, (visit_balance μ).1, (visit_balance μ).2, two_smul]

theorem lintegral_cellBase (μ : Design) {g : Cell → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ c, g c ∂cellBase μ =
      ∑' n, ∫⁻ v, ∑ i : Fin (n + 2), g (occupied v i) ∂μ n := by
  simp only [cellBase, lintegral_sum_measure, lintegral_finset_sum_measure]
  congr 1
  funext n
  rw [lintegral_finset_sum _ (fun i _ =>
    show Measurable (fun v : Schedule n => g (occupied v i)) from hg.comp (measurable_occupied i))]
  exact Finset.sum_congr rfl (fun i _ => lintegral_map hg (measurable_occupied i))

theorem lintegral_visitMeasure (μ : Design) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂visitMeasure μ =
      ∑' n, ∫⁻ v, ∑ i : Fin (n + 1), g (v.val i) ∂μ n := by
  simp only [visitMeasure, lintegral_sum_measure, lintegral_finset_sum_measure]
  congr 1
  funext n
  rw [lintegral_finset_sum _ (fun i _ =>
    show Measurable (fun v : Schedule n => g (v.val i)) from hg.comp (measurable_visit i))]
  exact Finset.sum_congr rfl (fun i _ => lintegral_map hg (measurable_visit i))

/-- The occupied-mark law has mass one whenever the design strata do. -/
theorem reduced_mass_univ (μ : Design) {F : ℝ → ℝ} (hF : ValidCDF F) :
    ((cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass F c))) Set.univ =
      ∑' n, μ n Set.univ := by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_cellBase μ (measurable_cellMass hF.1.measurable).ennreal_ofReal]
  congr 1
  funext n
  calc
    _ = ∫⁻ _v, (1 : ℝ≥0∞) ∂μ n := by
      apply lintegral_congr
      intro v
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => cellMass_nonneg hF v i),
        sum_cellMass]
      exact ENNReal.ofReal_one
    _ = _ := by simp

theorem cellBase_split (μ : Design) :
    cellBase μ = (firstMeasure μ).map Sum.inl +
      (adjacentMeasure μ).map (fun p => Sum.inr (Sum.inl p)) +
      (lastMeasure μ).map (fun x => Sum.inr (Sum.inr x)) := by
  have hmid : Measurable (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell)) :=
    measurable_inr.comp measurable_inl
  have hlast : Measurable (fun x : ℝ => (Sum.inr (Sum.inr x) : Cell)) :=
    measurable_inr.comp measurable_inr
  ext s hs
  simp only [cellBase, firstMeasure, adjacentMeasure, lastMeasure, Measure.add_apply,
    Measure.map_apply measurable_inl hs, Measure.map_apply hmid hs, Measure.map_apply hlast hs,
    Measure.sum_apply _ hs, Measure.sum_apply _ (measurable_inl hs : MeasurableSet (Sum.inl ⁻¹' s)),
    Measure.sum_apply _ (hmid hs), Measure.sum_apply _ (hlast hs),
    Measure.finset_sum_apply, ← ENNReal.tsum_add]
  congr 1
  funext n
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [add_assoc]
  congr 1
  · rw [Measure.map_apply (measurable_occupied 0) hs,
      Measure.map_apply (measurable_visit 0) (measurable_inl hs)]
    rfl
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_apply (measurable_occupied i.castSucc.succ) hs,
      Measure.map_apply ((measurable_visit i.castSucc).prodMk (measurable_visit i.succ)) (hmid hs)]
    simp only [occupied_middle]
    rfl
  · rw [Measure.map_apply (measurable_occupied (Fin.last n).succ) hs,
      Measure.map_apply (measurable_visit (Fin.last n)) (hlast hs)]
    simp only [occupied_last]
    rfl

end GW.LEANMIX
