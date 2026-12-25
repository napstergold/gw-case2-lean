import GW.LEANFULLB.FixedTruthJumpComparison
import GW.LEANFULLB.FixedTruthCounts
import GW.LEANFULLB.FixedTruthEvents

/-! Tail observations bracketing the target on the logarithmic mesh
used for interpolation agreement in S15.4. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design cellMass)
open LEANFULLA (legalCells taggedCell)
open LEANG3 (Except)
open private ae_mixed_valid endpoints_quantileCell truth_mass_pos from GW.LEANFULLB.MixedFibre

theorem tail_anchor_of_positive_count {n : ℕ} {row : Rows Cell n} {right : Bool} {S : Set ℝ}
    (hcount : 0 < fixedTruthTailCount row right S) :
    ∃ t ∈ S, ∃ i, row i = (if right then .inr (.inr t) else .inl t) := by
  classical
  by_contra! h
  have hz (i : Fin n) : ({fixedTruthTailTag right} ×ˢ (S ×ˢ S)).indicator
      (fun _ => (1 : ℝ)) (taggedCell (row i)) = 0 := by
    apply indicator_of_not_mem
    intro hi
    rcases he : row i with x | p | x <;> rw [he] at hi
    · cases right
      · have hx : x ∈ S := hi.2.1
        exact h x hx i (by simpa using he)
      · have htag : (0 : Fin 3) = 2 := hi.1
        exact (by decide : (0 : Fin 3) ≠ 2) htag
    · cases right
      · have htag : (1 : Fin 3) = 0 := hi.1
        exact (by decide : (1 : Fin 3) ≠ 0) htag
      · have htag : (1 : Fin 3) = 2 := hi.1
        exact (by decide : (1 : Fin 3) ≠ 2) htag
    · cases right
      · have htag : (2 : Fin 3) = 0 := hi.1
        exact (by decide : (2 : Fin 3) ≠ 0) htag
      · have hx : x ∈ S := hi.2.1
        exact h x hx i (by simpa using he)
  simp only [fixedTruthTailCount, hz, Finset.sum_const_zero, lt_self_iff_false] at hcount

noncomputable def tailAnchorRadius (n : ℕ) : ℝ := Real.log n ^ 2 / n

/-- Both half-windows contain a tail observation of the locally abundant
mark with probability tending to one. -/
theorem eventual_fixed_truth_tail_anchors {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y + s₁ y) :
    ∃ right : Bool, ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Except (mixedSamples μ n) (ENNReal.ofReal ε) (fun row =>
        (∃ u ∈ Ioc (y-tailAnchorRadius n) y, ∃ i,
          row i = (if right then .inr (.inr u) else .inl u)) ∧
        (∃ v ∈ Ioc y (y+tailAnchorRadius n), ∃ i,
          row i = (if right then .inr (.inr v) else .inl v))) := by
  obtain ⟨right, r, hr, c, hc, _, _, hcounts⟩ := fixed_truth_local_grid_counts hμ hy htail
  obtain ⟨_, _, hevents⟩ := eventual_fixed_truth_weighted_rectangles hμ
  refine ⟨right, fun ε hε => ?_⟩
  obtain ⟨_, _, hevents⟩ := hevents (ε/2) (by positivity)
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hden : Tendsto (fun n : ℕ => ((n : ℝ)+1)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp (tendsto_atTop_add_const_right atTop 1 hN)
  have hδ := tendsto_const_nhds.div_atTop hden (a := (12 : ℝ))
  have hradius : Tendsto tailAnchorRadius atTop (𝓝 0) := by
    simpa only [tailAnchorRadius, Function.comp_apply, Real.rpow_one, Real.rpow_two] using
      ((isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) 2 (by positivity)).tendsto_div_nhds_zero.comp hN)
  filter_upwards [hcounts, hevents, hδ.eventually_le_const (show 0 < ε/2 by positivity),
    hradius.eventually_le_const hr, hN.eventually_gt_atTop 1] with n hcounts hE hδ hradius hn
  change 1 < (n : ℝ) at hn
  let d := tailAnchorRadius n
  have hn₀ := zero_lt_one.trans hn
  have hd : 0 < d := div_pos (sq_pos_of_pos (Real.log_pos hn)) hn₀
  have hdmesh : Real.log n ^ 2 = (n : ℝ) * d := by
    dsimp only [d, tailAnchorRadius]
    rw [mul_div_cancel₀ _ hn₀.ne']
  have hl : y-d ∈ Icc (y-r) (y+r) :=
    ⟨by linarith only [hradius], by linarith only [hd, hr]⟩
  have hy' : y ∈ Icc (y-r) (y+r) := ⟨by linarith only [hr], by linarith only [hr]⟩
  have hu : y+d ∈ Icc (y-r) (y+r) :=
    ⟨by linarith only [hd, hr], by linarith only [hradius]⟩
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
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · rintro row ⟨⟨hrect, _⟩, hrow⟩
    have hleft : y-(y-d) = d := by ring
    have hright : (y+d)-y = d := by ring
    have hL := (hcounts row hrow hrect (y-d) y hl hy' (by linarith only [hd])
      (by rw [hleft, hdmesh])).1
    have hR := (hcounts row hrow hrect y (y+d) hy' hu (by linarith only [hd])
      (by rw [hright, hdmesh])).1
    rw [hleft] at hL
    rw [hright] at hR
    have hpos := mul_pos hc (mul_pos hn₀ hd)
    exact ⟨tail_anchor_of_positive_count (hpos.trans_le hL), tail_anchor_of_positive_count (hpos.trans_le hR)⟩

/-- Once the translated mesh window is jump-free with high probability,
all maximizing interpolations agree at the target with high probability. -/
theorem eventual_fixed_truth_agreement_of_jumpFree {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y + s₁ y)
    (hjump : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Except (mixedSamples μ n) (ENNReal.ofReal ε) (fun row =>
        ∀ t ∈ Ioc (y-tailAnchorRadius n) (y+tailAnchorRadius n), ¬ leastOccupiedJump row t)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Except (mixedSamples μ n) (ENNReal.ofReal ε)
        (fun row => ∀ F ∈ maximizingCDFs row, F y = leastOccupiedValue row y) := by
  obtain ⟨right, hanchors⟩ := eventual_fixed_truth_tail_anchors hμ hy htail
  intro ε hε
  filter_upwards [hanchors (ε/2) (by positivity), hjump (ε/2) (by positivity)] with n ha hj
  have hae : Except (mixedSamples μ n) 0 (fun row =>
      (labelledGrid row : Set ℝ) ⊆ Ioo 0 1 ∧ ∀ i, 0 < cellMass id (row i)) := by
    apply Except.of_outer
    rw [le_zero_iff, ← ae_iff]
    filter_upwards [ae_mixed_valid μ n hμ.1] with row hrow
    refine ⟨?_, fun i => truth_mass_pos (hrow i)⟩
    intro x hx
    obtain ⟨⟨i, b⟩, rfl⟩ := mem_labelledGrid.mp hx
    exact endpoints_quantileCell (hrow i) (mem_cellEndpoints_iff_labelled.mpr ⟨b, rfl⟩)
  refine ((ha.union hj).union hae).mono ?_ ?_
  · rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · rintro row ⟨⟨⟨⟨u, hu, i, hi⟩, ⟨v, hv, j, hj'⟩⟩, hzero⟩, hgrid, hpos⟩
    have hu' : ∃ i, row i = .inl u ∨ row i = .inr (.inr u) := by
      cases right <;> simp only [Bool.false_eq_true, if_false, if_true] at hi
      · exact ⟨i, Or.inl hi⟩
      · exact ⟨i, Or.inr hi⟩
    have hv' : ∃ i, row i = .inl v ∨ row i = .inr (.inr v) := by
      cases right <;> simp only [Bool.false_eq_true, if_false, if_true] at hj'
      · exact ⟨j, Or.inl hj'⟩
      · exact ⟨j, Or.inr hj'⟩
    exact maximizingCDFs_agree_on_jumpFree_interval hgrid hpos hu.2 hv.1.le hu' hv'
      (fun t ht => hzero t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩)

#print axioms eventual_fixed_truth_agreement_of_jumpFree
#print axioms tail_anchor_of_positive_count
#print axioms eventual_fixed_truth_tail_anchors

end GW.LEANFULLB
