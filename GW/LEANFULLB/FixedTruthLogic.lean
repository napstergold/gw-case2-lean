import GW.LEANFULLB.Statement
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Tightness and escape for the maximizing selections in Theorem 3. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

theorem eventual_tail_bound_of_weak_limit {α : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)] (P : (n : ℕ) → ProbabilityMeasure (α n))
    {X : (n : ℕ) → α n → ℝ} (hX : ∀ n, Measurable (X n))
    {Q : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n => (P n).map (hX n).aemeasurable) atTop (𝓝 Q)) :
    ∀ ε > (0 : ℝ), ∃ C > 0, ∀ᶠ n in atTop,
      (P n : Measure (α n)) {s | C < |X n s|} ≤ ENNReal.ofReal ε := by
  intro ε hε
  let tail (C : ℝ) : Set ℝ := {x | C ≤ |x|}
  have hclosed (C : ℝ) : IsClosed (tail C) := isClosed_le continuous_const continuous_abs
  have hanti : Antitone tail := fun _ _ h _ hx => h.trans hx
  have hempty : (⋂ C : ℝ, tail C) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro x hx
    have h : |x| + 1 ≤ |x| := mem_iInter.mp hx (|x| + 1)
    linarith
  have hvanish : Tendsto (fun C : ℝ => (Q : Measure ℝ) (tail C)) atTop (𝓝 0) := by
    simpa only [hempty, measure_empty] using
      (tendsto_measure_iInter_atTop (μ := (Q : Measure ℝ))
        (fun C => (hclosed C).measurableSet.nullMeasurableSet) hanti
        ⟨1, (measure_lt_top _ _).ne⟩)
  obtain ⟨C, hsmall, hC⟩ := ((hvanish.eventually_lt_const
    (ENNReal.ofReal_pos.mpr hε)).and (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨C, hC, ?_⟩
  have hbound := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (hclosed C)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun n => ((P n).map (hX n).aemeasurable : Measure ℝ) (tail C)) :=
    ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  filter_upwards [eventually_lt_of_limsup_lt (hbound.trans_lt hsmall) hbdd] with n hn
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hX n) (hclosed C).measurableSet] at hn
  exact (measure_mono (fun _ hx => show C ≤ _ from hx.le)).trans hn.le

theorem no_tight_selection_of_escape {α : Type*} [MeasurableSpace α]
    (P : (n : ℕ) → ProbabilityMeasure (Rows α n))
    (fits : (n : ℕ) → Rows α n → Set (ℝ → ℝ)) (t p : ℝ)
    (hescape : ∀ M : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (P n : Measure (Rows α n)) {row | ∃ F ∈ fits n row, |scaledAt n F t p| ≤ M}
        ≤ ENNReal.ofReal ε) :
    ¬ ∃ choose, IsSelection (fun n => (P n : Measure (Rows α n))) fits choose t ∧
      ∀ ε > (0 : ℝ), ∃ C > 0, ∀ᶠ n in atTop,
        (P n : Measure (Rows α n)) {row | C < |scaledAt n (choose n row) t p|}
          ≤ ENNReal.ofReal ε := by
  rintro ⟨choose, hchoose, htight⟩
  obtain ⟨C, _, hC⟩ := htight (1 / 4) (by norm_num)
  obtain ⟨n, hn, hclose⟩ := (hC.and (hescape C (1 / 4) (by norm_num))).exists
  let A : Set (Rows α n) := {row | C < |scaledAt n (choose n row) t p|}
  let B : Set (Rows α n) := {row | ∃ F ∈ fits n row, |scaledAt n F t p| ≤ C}
  have hcover : ∀ᵐ row ∂(P n : Measure (Rows α n)), row ∈ A ∪ B := by
    filter_upwards [hchoose.2 n] with row hrow
    exact (lt_or_ge C |scaledAt n (choose n row) t p|).elim
      (fun h => Or.inl h) (fun h => Or.inr ⟨choose n row, hrow, h⟩)
  have hmass : 1 ≤ (P n : Measure (Rows α n)) (A ∪ B) := by
    rw [← measure_univ (μ := (P n : Measure (Rows α n)))]
    exact measure_mono_ae (hcover.mono fun _ h _ => h)
  have hsum := hmass.trans (measure_union_le (μ := (P n : Measure (Rows α n))) A B)
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
    hsum.trans (add_le_add hn hclose)
  norm_num [← ENNReal.ofReal_add (show 0 ≤ (1 / 4 : ℝ) by norm_num)
    (show 0 ≤ (1 / 4 : ℝ) by norm_num)] at hle

#print axioms eventual_tail_bound_of_weak_limit
#print axioms no_tight_selection_of_escape

end GW.LEANFULLB
