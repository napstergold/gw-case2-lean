import GW.LEANFULLB.FixedTruthRecordedBudgets
import GW.LEANFULLB.FixedTruthCounts
import GW.LEANFULLB.FixedTruthEvents

/-! The coordinate-only counting event used to condition the score
oscillation argument in S15.4. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design)
open LEANFULLA (legalCells taggedCell RectangleCounts)
open LEANG3 (Except)
open private ae_mixed_valid from GW.LEANFULLB.MixedFibre

noncomputable section

def fixedTruthRecordCount {n : ℕ} (record : Rows (ℝ ⊕ Unit) n) (S : Set ℝ) : ℝ :=
  ∑ i, (Sum.inl '' S).indicator (fun _ => (1 : ℝ)) (record i)

theorem measurable_fixedTruthRecordCount {n : ℕ} {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (fun record : Rows (ℝ ⊕ Unit) n => fixedTruthRecordCount record S) := by
  have himage : MeasurableSet (Sum.inl '' S : Set (ℝ ⊕ Unit)) :=
    measurableSet_inl_image.mpr hS
  exact Finset.measurable_sum _ (fun i _ => (measurable_const.indicator himage).comp
    (measurable_pi_apply i))

/-- Each tail in the span is recorded. Each record in the span comes
from at least one occupied endpoint in the span. -/
theorem fixed_truth_record_count_bounds {n : ℕ} (row : Rows Cell n) (right : Bool)
    {S W : Set ℝ} (hS : S ⊆ W) :
    fixedTruthTailCount row right S ≤ fixedTruthRecordCount (fixedTruthRecord W ∘ row) S ∧
    fixedTruthRecordCount (fixedTruthRecord W ∘ row) S ≤
      ∑ i, (S.indicator (fun _ => (1 : ℝ)) (taggedCell (row i)).2.1 +
        S.indicator (fun _ => 1) (taggedCell (row i)).2.2) := by
  classical
  constructor
  · apply Finset.sum_le_sum
    intro i _
    simp only [Function.comp_apply]
    generalize row i = cell
    rcases cell with x | ⟨t,u⟩ | x
    · cases right <;> by_cases hx : x ∈ S <;> by_cases hw : x ∈ W <;>
        first | exact (hw (hS hx)).elim |
          simp [fixedTruthTailTag, fixedTruthRecord, taggedCell, Set.indicator, hx, hw]
    · cases right <;>
        simp [fixedTruthTailTag, taggedCell, Set.indicator] <;> split_ifs <;> norm_num
    · cases right <;> by_cases hx : x ∈ S <;> by_cases hw : x ∈ W <;>
        first | exact (hw (hS hx)).elim |
          simp [fixedTruthTailTag, fixedTruthRecord, taggedCell, Set.indicator, hx, hw]
  · apply Finset.sum_le_sum
    intro i _
    simp only [Function.comp_apply]
    generalize row i = cell
    rcases cell with x | ⟨t,u⟩ | x
    · by_cases hx : x ∈ W <;> by_cases hs : x ∈ S <;>
        simp [Function.comp_def, fixedTruthRecord, taggedCell, Set.indicator, hx, hs]
    · by_cases ht : t ∈ W <;> by_cases hu : u ∈ W <;>
        by_cases hst : t ∈ S <;> by_cases hsu : u ∈ S <;>
        simp [Function.comp_def, fixedTruthRecord, taggedCell, Set.indicator, ht, hu, hst, hsu]
    · by_cases hx : x ∈ W <;> by_cases hs : x ∈ S <;>
        simp [Function.comp_def, fixedTruthRecord, taggedCell, Set.indicator, hx, hs]

def precedingCellWidth (n : ℕ) : ℝ := (n : ℝ) ^ (-(2/3) : ℝ) * Real.log n ^ 2

def precedingCellCount (n : ℕ) : ℕ := ⌊precedingWindowWidth n / precedingCellWidth n⌋₊

def precedingEndpoint (y : ℝ) (n j : ℕ) : ℝ := y - (j : ℝ) * precedingCellWidth n

def fixedTruthRecordCountEvent (y : ℝ) (n : ℕ) (c C : ℝ) (record : Rows (ℝ ⊕ Unit) n) : Prop :=
  (∀ j ≤ precedingCellCount n, 0 < j →
    fixedTruthRecordCount record (Ioc (precedingEndpoint y n j) (precedingEndpoint y n (j-1))) ≤
      C*((n : ℝ)*precedingCellWidth n)) ∧
  (∀ i j : ℕ, i < j → j ≤ precedingCellCount n →
    c*((n : ℝ)*precedingCellWidth n*((j : ℝ)-i)) ≤
      fixedTruthRecordCount record (Ioc (precedingEndpoint y n j) (precedingEndpoint y n i)))

theorem measurableSet_fixedTruthRecordCountEvent (y : ℝ) (n : ℕ) (c C : ℝ) :
    MeasurableSet {record : Rows (ℝ ⊕ Unit) n | fixedTruthRecordCountEvent y n c C record} := by
  simp only [fixedTruthRecordCountEvent, setOf_and, setOf_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ : j ≤ precedingCellCount n =>
      MeasurableSet.iInter fun _ : 0 < j => measurableSet_le
        (measurable_fixedTruthRecordCount measurableSet_Ioc) measurable_const
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ : i < j => MeasurableSet.iInter fun _ : j ≤ precedingCellCount n =>
        measurableSet_le measurable_const (measurable_fixedTruthRecordCount measurableSet_Ioc)

private theorem precedingCellWidth_pos {n : ℕ} (hn : (1 : ℝ) < n) :
    0 < precedingCellWidth n :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hn) _) (sq_pos_of_pos (Real.log_pos hn))

theorem preceding_cell_span {y : ℝ} {n i j : ℕ} (hn : (1 : ℝ) < n) (hij : i < j)
    (hj : j ≤ precedingCellCount n) :
    Ioc (precedingEndpoint y n j) (precedingEndpoint y n i) ⊆ Ioc (y-precedingWindowWidth n) y ∧
    precedingEndpoint y n j ∈ Icc (y-precedingWindowWidth n) y ∧
    precedingEndpoint y n i ∈ Icc (y-precedingWindowWidth n) y ∧
    precedingEndpoint y n i - precedingEndpoint y n j = ((j : ℝ)-i)*precedingCellWidth n ∧
    Real.log n ^ 2 ≤ (n : ℝ)*(precedingEndpoint y n i - precedingEndpoint y n j) := by
  have hd := precedingCellWidth_pos hn
  have hw : 0 ≤ precedingWindowWidth n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hj' : (j : ℝ) ≤ precedingWindowWidth n / precedingCellWidth n := by
    exact (Nat.cast_le.mpr hj).trans (Nat.floor_le (div_nonneg hw hd.le))
  have hlow : y-precedingWindowWidth n ≤ precedingEndpoint y n j := by
    unfold precedingEndpoint
    linarith only [(le_div_iff₀ hd).mp hj']
  have hdiff : precedingEndpoint y n i - precedingEndpoint y n j =
      ((j : ℝ)-i)*precedingCellWidth n := by unfold precedingEndpoint; ring
  have h1 : 1 ≤ (j : ℝ)-i := by
    have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith only [hcast]
  have hspan : precedingCellWidth n ≤ precedingEndpoint y n i - precedingEndpoint y n j := by
    rw [hdiff]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hd.le
  have hhi : precedingEndpoint y n i ≤ y := by
    unfold precedingEndpoint
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hd.le)
  have horder : precedingEndpoint y n j ≤ precedingEndpoint y n i := by linarith only [hd, hspan]
  refine ⟨fun x hx => ⟨hlow.trans_lt hx.1, hx.2.trans hhi⟩,
    ⟨hlow, horder.trans hhi⟩, ⟨hlow.trans horder, hhi⟩, hdiff, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hspan (Nat.cast_nonneg _))
  unfold precedingCellWidth
  have hpow : (n : ℝ) * (n : ℝ) ^ (-(2/3) : ℝ) = (n : ℝ) ^ (1/3 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add (zero_lt_one.trans hn)]
    norm_num
  rw [← mul_assoc, hpow]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (Real.one_le_rpow hn.le (by norm_num : (0 : ℝ) ≤ 1/3)) (sq_nonneg (Real.log n))

/-- The common rectangle event implies the measurable cell and span
count event under the original mixed sample law. -/
theorem eventual_fixed_truth_record_count_event {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y + s₁ y) :
    ∃ c > 0, ∃ C > 0, ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Except (mixedSamples μ n) (ENNReal.ofReal ε) (fun row =>
        fixedTruthRecordCountEvent y n c C (fixedTruthRecord (Ioc (y-precedingWindowWidth n) y) ∘ row)) := by
  obtain ⟨right, r, hr, c, hc, C, hC, hcounts⟩ := fixed_truth_local_grid_counts hμ hy htail
  obtain ⟨_, _, hevents⟩ := eventual_fixed_truth_weighted_rectangles hμ
  refine ⟨c, hc, C, hC, fun ε hε => ?_⟩
  obtain ⟨_, _, hevents⟩ := hevents (ε/2) (by positivity)
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hden : Tendsto (fun n : ℕ => ((n : ℝ)+1)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp (tendsto_atTop_add_const_right atTop 1 hN)
  have hδ := tendsto_const_nhds.div_atTop hden (a := (12 : ℝ))
  have hw : Tendsto precedingWindowWidth atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11/18)).comp hN
  filter_upwards [hcounts, hevents, hδ.eventually_le_const (show 0 < ε/2 by positivity),
    hw.eventually_le_const hr, hN.eventually_gt_atTop 1] with n hcounts hE hδ hw hn
  let W := Ioc (y-precedingWindowWidth n) y
  have hlegal : ∀ᵐ row ∂mixedSamples μ n, ∀ i, row i ∈ legalCells := by
    filter_upwards [ae_mixed_valid μ n hμ.1] with row hrow
    intro i
    have hi := hrow i
    generalize row i = cell at hi ⊢
    rcases cell with t | p | u <;> exact hi
  have hae : Except (mixedSamples μ n) 0 (fun row => ∀ i, row i ∈ legalCells) :=
    Except.of_outer (ae_iff.mp hlegal).le
  refine (hE.union hae).mono ?_ ?_
  · rw [add_zero]
    calc
      _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) :=
        add_le_add_left (ENNReal.ofReal_le_ofReal hδ) _
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · rintro row ⟨⟨hrect, _⟩, hrow⟩
    have hlocal : Icc (y-precedingWindowWidth n) y ⊆ Icc (y-r) (y+r) :=
      Icc_subset_Icc (by linarith only [hw]) (by linarith only [hr])
    have hspan (i j : ℕ) (hij : i < j) (hj : j ≤ precedingCellCount n) :
        let S := Ioc (precedingEndpoint y n j) (precedingEndpoint y n i)
        let count := fixedTruthRecordCount (fixedTruthRecord W ∘ row) S
        let size := (n : ℝ)*(precedingEndpoint y n i - precedingEndpoint y n j)
        c*size ≤ count ∧ count ≤ C*size := by
      obtain ⟨hsub, ha, hb, hd, hlen⟩ := preceding_cell_span (y := y) hn hij hj
      have hab : precedingEndpoint y n j ≤ precedingEndpoint y n i := by
        apply sub_nonneg.mp
        rw [hd]
        exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij.le)) (precedingCellWidth_pos hn).le
      obtain ⟨hlower, hupper⟩ := hcounts row hrow hrect _ _ (hlocal ha) (hlocal hb) hab hlen
      obtain ⟨hleft, hright⟩ := fixed_truth_record_count_bounds row right hsub
      exact ⟨(hlower.trans hleft), hright.trans hupper⟩
    constructor
    · intro j hj hjpos
      have hj' : j-1 < j := Nat.sub_lt hjpos (by decide)
      have hd := (preceding_cell_span (y := y) hn hj' hj).2.2.2.1
      have hcast : (j : ℝ) - ((j-1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub hjpos, Nat.cast_one]
        ring
      simpa only [hd, hcast, one_mul] using (hspan (j-1) j hj' hj).2
    · intro i j hij hj
      have hd := (preceding_cell_span (y := y) hn hij hj).2.2.2.1
      have hs : (n : ℝ)*(precedingEndpoint y n i - precedingEndpoint y n j) =
          (n : ℝ)*precedingCellWidth n*((j : ℝ)-i) := by rw [hd]; ring
      simpa only [hs] using (hspan i j hij hj).1

#print axioms measurable_fixedTruthRecordCount
#print axioms fixed_truth_record_count_bounds
#print axioms measurableSet_fixedTruthRecordCountEvent
#print axioms preceding_cell_span
#print axioms eventual_fixed_truth_record_count_event

end
end GW.LEANFULLB
