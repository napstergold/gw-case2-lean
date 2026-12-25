import GW.LEANFULLC.CombReturnScoreCrossing
import GW.LEANFULLC.CombReturnStretch

/-! The rational discrepancy as a process on the conditional product space. -/

open MeasureTheory Set
open scoped BigOperators

namespace GW.LEANFULLC

noncomputable section

/-- The contribution of a middle mark to a rational half-line count. -/
def combReturnMiddleIndicator (q : ℚ) (z : ℝ × Bool) : ℝ :=
  (Iic (q : ℝ) ×ˢ {true}).indicator (fun _ => 1) z

theorem measurable_combReturnMiddleIndicator (q : ℚ) :
    Measurable (combReturnMiddleIndicator q) :=
  measurable_const.indicator (measurableSet_Iic.prod (measurableSet_singleton _))

private theorem indicator_range (q : ℚ) (z : ℝ × Bool) :
    combReturnMiddleIndicator q z ∈ Icc 0 1 := by
  by_cases hz : z ∈ Iic (q : ℝ) ×ˢ {true} <;>
    simp [combReturnMiddleIndicator, hz]

/-- The summands of a label discrepancy with the centering taken
under each actual second-visit kernel. -/
def combReturnCenteredCut {n : ℕ} (D : CombDesign) (i : Fin 3)
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (q : ℚ)
    (j : Fin n) (z : ℝ × Bool) : ℝ :=
  if label j = i then combReturnMiddleIndicator q z -
    (combReturnRowKernel D (label j) (u j)).real (Iic (q : ℝ) ×ˢ {true}) else 0

theorem measurable_combReturnCenteredCut {n : ℕ} (D : CombDesign) (i : Fin 3)
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (q : ℚ) (j : Fin n) :
    Measurable (combReturnCenteredCut D i label u q j) := by
  unfold combReturnCenteredCut
  split_ifs
  · exact (measurable_combReturnMiddleIndicator q).sub_const _
  · exact measurable_const

theorem comb_return_cut_centered {D : CombDesign} (h : D.allowed) {n : ℕ} (i : Fin 3)
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (q : ℚ) (j : Fin n) :
    (∫ z, combReturnCenteredCut D i label u q j z
      ∂combReturnRowKernel D (label j) (u j)) = 0 := by
  letI := comb_return_row_markov h (label j)
  unfold combReturnCenteredCut
  split_ifs
  · have hs : MeasurableSet (Iic (q : ℝ) ×ˢ {true}) :=
      measurableSet_Iic.prod (measurableSet_singleton _)
    rw [integral_sub, integral_const, measureReal_univ_eq_one, one_smul]
    · simp [combReturnMiddleIndicator, integral_indicator hs, integral_const]
    · exact (integrable_const (1 : ℝ)).indicator hs
    · exact integrable_const _
  · exact integral_zero _ _

private theorem centered_cut_bound {D : CombDesign} (h : D.allowed) {n : ℕ}
    (i : Fin 3) (label : Fin n → Fin 3) (u : Fin n → ℝ) (q : ℚ)
    (j : Fin n) (z : ℝ × Bool) : |combReturnCenteredCut D i label u q j z| ≤ 1 := by
  letI := comb_return_row_markov h (label j)
  unfold combReturnCenteredCut
  split_ifs
  · have hp : (combReturnRowKernel D (label j) (u j)).real (Iic (q : ℝ) ×ˢ {true}) ∈
        Icc 0 1 := ⟨measureReal_nonneg, by
      rw [← measureReal_univ_eq_one (μ := combReturnRowKernel D (label j) (u j))]
      exact measureReal_mono (subset_univ _)⟩
    exact abs_le.2 ⟨by linarith only [(indicator_range q z).1, hp.2],
      by linarith only [(indicator_range q z).2, hp.1]⟩
  · simp

/-- The discrepancy of the first `m` rows in the selected visit order. -/
def combReturnPrefixDiscrepancy {n : ℕ} (D : CombDesign) (i : Fin 3)
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (m : ℕ) (w : Fin n → ℝ × Bool) : ℝ :=
  ⨆ q : ℚ, |combReturnPrefix (combReturnCenteredCut D i label u q) m w|

theorem measurable_combReturnPrefixDiscrepancy {n : ℕ} (D : CombDesign) (i : Fin 3)
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (m : ℕ) :
    Measurable (combReturnPrefixDiscrepancy D i label u m) :=
  Measurable.iSup fun q =>
    (measurable_combReturnPrefix (measurable_combReturnCenteredCut D i label u q) m).abs

private theorem prefix_cut_bound {D : CombDesign} (h : D.allowed) {n : ℕ}
    (i : Fin 3) (label : Fin n → Fin 3) (u : Fin n → ℝ) (m : ℕ) (w : Fin n → ℝ × Bool)
    (q : ℚ) : |combReturnPrefix (combReturnCenteredCut D i label u q) m w| ≤ n := by
  unfold combReturnPrefix
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
      split_ifs
      · exact centered_cut_bound h i label u q j (w j)
      · simp
    _ = _ := by simp

private theorem prefix_cut_range {D : CombDesign} (h : D.allowed) {n : ℕ}
    (i : Fin 3) (label : Fin n → Fin 3) (u : Fin n → ℝ) (m : ℕ) (w : Fin n → ℝ × Bool) :
    BddAbove (range fun q => |combReturnPrefix (combReturnCenteredCut D i label u q) m w|) :=
  ⟨n, fun _ ⟨q, hq⟩ => hq ▸ prefix_cut_bound h i label u m w q⟩

theorem comb_return_prefix_discrepancy_bound {D : CombDesign} (h : D.allowed) {n : ℕ}
    (i : Fin 3) (label : Fin n → Fin 3) (u : Fin n → ℝ) (m : ℕ) (w : Fin n → ℝ × Bool) :
    combReturnPrefixDiscrepancy D i label u m w ∈ Icc 0 (n : ℝ) :=
  ⟨(abs_nonneg _).trans (le_ciSup (prefix_cut_range h i label u m w) 0),
    ciSup_le (prefix_cut_bound h i label u m w)⟩

private theorem cut_oscillation {n : ℕ} (D : CombDesign) (i : Fin 3)
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (q : ℚ) (m : ℕ)
    {k : Fin n} {w w' : Fin n → ℝ × Bool} (hw : ∀ j ≠ k, w j = w' j) :
    |combReturnPrefix (combReturnCenteredCut D i label u q) m w -
      combReturnPrefix (combReturnCenteredCut D i label u q) m w'| ≤ 1 := by
  classical
  unfold combReturnPrefix
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · unfold combReturnCenteredCut
    split_ifs
    · rw [sub_sub_sub_cancel_right]
      exact abs_le.2 ⟨by linarith only [(indicator_range q (w k)).1,
          (indicator_range q (w' k)).2],
        by linarith only [(indicator_range q (w k)).2, (indicator_range q (w' k)).1]⟩
    all_goals simp
  · intro j _ hj
    rw [hw j hj, sub_self]
  · simp

/-- Replacing one conditional row changes the discrepancy by at most
one. A row outside the prefix or from another label has no effect. -/
theorem comb_return_prefix_discrepancy_oscillation {D : CombDesign} (h : D.allowed)
    {n : ℕ} (i : Fin 3) (label : Fin n → Fin 3) (u : Fin n → ℝ) (m : ℕ)
    {k : Fin n} {w w' : Fin n → ℝ × Bool} (hw : ∀ j ≠ k, w j = w' j) :
    |combReturnPrefixDiscrepancy D i label u m w -
      combReturnPrefixDiscrepancy D i label u m w'| ≤ 1 := by
  let R := combReturnPrefixDiscrepancy D i label u m
  have hup (a b : Fin n → ℝ × Bool) (hab : ∀ j ≠ k, a j = b j) : R a ≤ R b+1 := by
    apply ciSup_le
    intro q
    let X := combReturnCenteredCut D i label u q
    calc
      |combReturnPrefix X m a| ≤
          |combReturnPrefix X m b| + |combReturnPrefix X m a - combReturnPrefix X m b| := by
        simpa only [add_sub_cancel] using
          (abs_add_le (combReturnPrefix X m b)
            (combReturnPrefix X m a - combReturnPrefix X m b))
      _ ≤ R b+1 := add_le_add (le_ciSup (prefix_cut_range h i label u m b) q)
        (cut_oscillation D i label u q m hab)
  exact abs_le.2 ⟨by linarith only [hup w' w (fun j hj => (hw j hj).symm)],
    by linarith only [hup w w' hw]⟩

/-- The process on the latent rows is exactly the rational supremum
that appears in the deterministic score comparison (S10.9). -/
theorem comb_return_prefix_discrepancy_eq {D : CombDesign} (h : D.allowed) {n : ℕ}
    (i : Fin 3) (label : Fin n → Fin 3) (u : Fin n → ℝ) (m : ℕ) (w : Fin n → ℝ × Bool)
    (hu : ∀ j, u j ∈ combCheckpointBand) :
    combReturnPrefixDiscrepancy D i label u m w =
      combReturnDiscrepancy D i
        (Finset.univ.filter fun j : Fin n => j.val < m ∧ label j = i)
        (fun j => (w j).1) u (fun j => (w j).2) := by
  simp only [combReturnPrefixDiscrepancy, combReturnDiscrepancy]
  congr 1
  funext q
  congr 1
  unfold combReturnPrefix combReturnCut
  simp only [← Finset.sum_filter, combReturnCenteredCut, Finset.filter_filter]
  apply Finset.sum_congr rfl
  intro j hj
  have hl := (Finset.mem_filter.mp hj).2.2
  rw [comb_return_row_middle_halfline h _ (hu j), hl]
  unfold combReturnMiddleIndicator
  cases b : (w j).2 <;> simp [Set.indicator, b]

#print axioms comb_return_cut_centered
#print axioms measurable_combReturnPrefixDiscrepancy
#print axioms comb_return_prefix_discrepancy_bound
#print axioms comb_return_prefix_discrepancy_oscillation
#print axioms comb_return_prefix_discrepancy_eq

end

end GW.LEANFULLC
