import GW.LEANG1.Design
import Mathlib.MeasureTheory.Order.Lattice

/-! A jointly measurable ordinary NPMLE on the unit quantile scale. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace GW.LEANH4

open LEANG1 LEANMIX

private abbrev Visits (n : ℕ) := Fin n × Fin 2

private def visit {n : ℕ} (s : Sample n) (i : Visits n) : ℝ := (s i.1).1.val i.2

private theorem measurable_visit_coord {n : ℕ} (i : Visits n) :
    Measurable (fun s : Sample n => visit s i) :=
  (measurable_visit i.2).comp (measurable_fst.comp (measurable_pi_apply i.1))

private abbrev Pattern (n : ℕ) :=
  (Fin n → Fin 3) × (Visits n × Visits n → Bool)

private noncomputable def pattern {n : ℕ} (s : Sample n) : Pattern n :=
  (fun i => (s i).2, fun p => decide (visit s p.1 ≤ visit s p.2))

private theorem measurable_pattern {n : ℕ} : Measurable (@pattern n) := by
  refine (measurable_pi_iff.mpr (fun i => measurable_snd.comp (measurable_pi_apply i))).prodMk
    (measurable_pi_iff.mpr (fun p => ?_))
  apply measurable_to_bool
  simpa [pattern, Set.preimage, Set.setOf_app_iff] using
    measurableSet_le (measurable_visit_coord p.1) (measurable_visit_coord p.2)

private def feasible {n : ℕ} (p : Pattern n) : Set (Visits n → ℝ) :=
  {a | (∀ i, a i ∈ Icc 0 1) ∧ ∀ i j, p.2 (i, j) = true → a i ≤ a j}

private def gridLikelihood {n : ℕ} (marks : Fin n → Fin 3) (a : Visits n → ℝ) : ℝ :=
  ∏ i, (![a (i, 0), a (i, 1) - a (i, 0), 1 - a (i, 1)] : Fin 3 → ℝ) (marks i)

private theorem continuous_gridLikelihood {n : ℕ} (marks : Fin n → Fin 3) :
    Continuous (gridLikelihood marks) := by
  apply continuous_finset_prod
  intro i _
  generalize marks i = j
  fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
    fun_prop

private theorem exists_grid_max {n : ℕ} (p : Pattern n) :
    ∃ a ∈ feasible p, IsMaxOn (gridLikelihood p.1) (feasible p) a := by
  have hc : IsCompact (Set.pi univ (fun _ : Visits n => Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have heq : feasible p = Set.pi univ (fun _ => Icc (0 : ℝ) 1) ∩
      ⋂ i, ⋂ j, ⋂ (_ : p.2 (i, j) = true), {a : Visits n → ℝ | a i ≤ a j} := by
    ext a
    change (a ∈ feasible p) ↔ a ∈ _
    simp only [feasible, mem_setOf_eq, mem_inter_iff, mem_univ_pi, mem_iInter]
  have hclosed : IsClosed (⋂ i, ⋂ j, ⋂ (_ : p.2 (i, j) = true),
      {a : Visits n → ℝ | a i ≤ a j}) :=
    isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)
  have hne : (feasible p).Nonempty := ⟨fun _ => 0, by simp [feasible]⟩
  have hf : IsCompact (feasible p) := heq.symm ▸ hc.inter_right hclosed
  exact hf.exists_isMaxOn hne
    (continuous_gridLikelihood p.1).continuousOn

private noncomputable def grid {n : ℕ} (p : Pattern n) : Visits n → ℝ :=
  (exists_grid_max p).choose

private theorem grid_spec {n : ℕ} (p : Pattern n) :
    grid p ∈ feasible p ∧ IsMaxOn (gridLikelihood p.1) (feasible p) (grid p) :=
  (exists_grid_max p).choose_spec

-- The extra coordinate provides a zero below the first visit, even in an empty sample.
private noncomputable def height {n : ℕ} (s : Sample n) (x : ℝ) :
    Option (Visits n) → ℝ
  | none => 0
  | some i => if visit s i ≤ x then grid (pattern s) i else 0

/-- Extend the selected likelihood maximizer by a right-continuous step function,
placing any residual mass at the right endpoint of the quantile interval. -/
noncomputable def representative {n : ℕ} (s : Sample n) (x : ℝ) : ℝ :=
  if 1 ≤ x then 1 else Finset.univ.sup' Finset.univ_nonempty (height s x)

theorem measurable_representative {n : ℕ} :
    Measurable (fun p : Sample n × ℝ => representative p.1 p.2) := by
  classical
  apply Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_const
  let f (i : Option (Visits n)) (p : Sample n × ℝ) := height p.1 p.2 i
  have he : (fun p : Sample n × ℝ => Finset.univ.sup' Finset.univ_nonempty (height p.1 p.2)) =
      Finset.univ.sup' Finset.univ_nonempty f :=
    funext fun p => (Finset.sup'_apply Finset.univ_nonempty f p).symm
  rw [he]
  apply Finset.measurable_sup' Finset.univ_nonempty
  intro i _
  cases i with
  | none => exact measurable_const
  | some i =>
    exact Measurable.ite
      (measurableSet_le ((measurable_visit_coord i).comp measurable_fst) measurable_snd)
      (((measurable_of_countable (fun p : Pattern n => grid p i)).comp
        measurable_pattern).comp measurable_fst) measurable_const

private theorem height_bounds {n : ℕ} (s : Sample n) (x : ℝ) (i : Option (Visits n)) :
    height s x i ∈ Icc 0 1 := by
  cases i with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some i =>
    by_cases h : visit s i ≤ x
    · simpa [height, h] using (grid_spec (pattern s)).1.1 i
    · simp [height, h]

private theorem valid_representative {n : ℕ} (s : Sample n) :
    ValidCDF (representative s) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    simp only [representative]
    by_cases hy : 1 ≤ y
    · rw [if_pos hy]
      by_cases hx : 1 ≤ x
      · simp [hx]
      · rw [if_neg hx, Finset.sup'_le_iff]
        exact fun i _ => (height_bounds s x i).2
    · rw [if_neg (fun hx => hy (hx.trans hxy)), if_neg hy,
        Finset.sup'_le_iff]
      intro i _
      apply (le_trans ?_ (Finset.le_sup' (height s y) (Finset.mem_univ i)))
      cases i with
      | none => exact le_rfl
      | some i =>
        by_cases hx : visit s i ≤ x
        · simp [height, hx, hx.trans hxy]
        · simpa [height, hx] using (height_bounds s y (some i)).1
  · intro x hx
    rw [representative, if_neg (not_le.mpr hx.2)]
    refine ⟨?_, (Finset.sup'_le_iff _ _).mpr (fun i _ => (height_bounds s x i).2)⟩
    exact Finset.le_sup' (height s x) (Finset.mem_univ none)

private theorem representative_visit {n : ℕ} (s : Sample n) (i : Visits n) :
    representative s (visit s i) = grid (pattern s) i := by
  have hi : visit s i < 1 := ((s i.1).1.property.2 i.2).2
  rw [representative, if_neg (not_le.mpr hi)]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro j _
    cases j with
    | none => exact (grid_spec (pattern s)).1.1 i |>.1
    | some j =>
      by_cases h : visit s j ≤ visit s i
      · simp only [height, h, if_pos]
        exact (grid_spec (pattern s)).1.2 j i (by simp [pattern, h])
      · simpa [height, h] using (grid_spec (pattern s)).1.1 i |>.1
  · simpa [height] using Finset.le_sup' (height s (visit s i))
      (Finset.mem_univ (some i))

private theorem likelihood_grid {n : ℕ} (s : Sample n) (F : ℝ → ℝ) :
    fullLikelihood (fun _ => 1) s F =
      gridLikelihood (pattern s).1 (fun i => F (visit s i)) := by
  apply Finset.prod_congr rfl
  intro i _
  have hlast (v : Schedule 1) : occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) :=
    occupied_last v
  have hmid (v : Schedule 1) : occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) :=
    occupied_middle v 0
  change cellMass F (occupied (s i).1 (s i).2) =
    (![F (visit s (i, 0)), F (visit s (i, 1)) - F (visit s (i, 0)),
        1 - F (visit s (i, 1))] : Fin 3 → ℝ) (s i).2
  generalize (s i).2 = j
  fin_cases j <;> simp [hlast, hmid, cellMass, visit]

theorem representative_mem_fits {n : ℕ} (s : Sample n) : representative s ∈ fits s := by
  refine ⟨valid_representative s, fun F hF => ?_⟩
  rw [likelihood_grid, likelihood_grid]
  simp only [representative_visit]
  apply (grid_spec (pattern s)).2
  refine ⟨fun i => hF.2 _ ((s i.1).1.property.2 i.2), ?_⟩
  intro i j hij
  exact hF.1 (by simpa [pattern] using hij)

theorem representative_zero {n : ℕ} (s : Sample n) {x : ℝ} (hx : x ≤ 0) :
    representative s x = 0 := by
  have hx' : ¬ 1 ≤ x := by linarith
  rw [representative, if_neg hx']
  apply le_antisymm ((Finset.sup'_le_iff _ _).mpr ?_) (Finset.le_sup' _ (Finset.mem_univ none))
  intro i _
  cases i with
  | none => exact le_rfl
  | some i =>
    have hi : 0 < visit s i := ((s i.1).1.property.2 i.2).1
    simp [height, not_le.mpr (hx.trans_lt hi)]

theorem representative_one {n : ℕ} (s : Sample n) {x : ℝ} (hx : 1 ≤ x) :
    representative s x = 1 := if_pos hx

private theorem step_test_eventually {x u : ℝ} :
    ∀ᶠ y in 𝓝[Ici x] x, (u ≤ y ↔ u ≤ x) := by
  by_cases h : u ≤ x
  · filter_upwards [@self_mem_nhdsWithin ℝ _ x (Ici x)] with y hy
    exact ⟨fun _ => h, fun _ => h.trans hy⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))] with y hy
    exact iff_of_false (not_le.mpr hy) h

theorem representative_rightContinuous {n : ℕ} (s : Sample n) (x : ℝ) :
    ContinuousWithinAt (representative s) (Ici x) x := by
  have htest : ∀ᶠ y in 𝓝[Ici x] x, ∀ i : Visits n, (visit s i ≤ y ↔ visit s i ≤ x) := by
    exact Filter.eventually_all.mpr (fun i => step_test_eventually (u := visit s i))
  have heq : ∀ᶠ y in 𝓝[Ici x] x, representative s y = representative s x := by
    filter_upwards [htest, step_test_eventually (x := x) (u := 1)] with y hy h1
    simp only [representative, h1]
    congr 1
    apply Finset.sup'_congr _ rfl
    intro i _
    cases i with
    | none => rfl
    | some i => simp [height, hy i]
  change Tendsto (representative s) (𝓝[Ici x] x) (𝓝 (representative s x))
  exact tendsto_const_nhds.congr' (heq.mono fun _ hy => hy.symm)

#print axioms measurable_representative
#print axioms representative_mem_fits
#print axioms representative_zero
#print axioms representative_one
#print axioms representative_rightContinuous

end GW.LEANH4
