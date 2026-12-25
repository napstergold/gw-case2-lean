import GW.LEANFULLB.FixedTruthRecordedBudgets
import GW.LEANFULLB.FixedTruthTailAnchors
import GW.LEANFULLB.FixedTruthCoarse

/-! The recorded score bound on a common event in S15.4. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design cellMass visitMeasure)
open LEANFULLA (taggedCell legalCells)
open LEANG3 (Except)
open private precedingWindowWidth_le_cutoff from GW.LEANFULLB.FixedTruthRecordedBudgets
open private ae_mixed_valid endpoints_quantileCell truth_mass_pos from GW.LEANFULLB.MixedFibre

private theorem tail_count_le_all_endpoints {n : ℕ} (row : Rows Cell n) (W : Set ℝ) :
    (∑ i, fixedTruthWindowTail W (row i)) ≤
      ∑ i, (W.indicator (fun _ => (1 : ℝ)) (taggedCell (row i)).2.1 +
        W.indicator (fun _ => 1) (taggedCell (row i)).2.2) := by
  classical
  apply Finset.sum_le_sum
  intro i _
  generalize row i = c
  rcases c with x | p | x <;>
    simp [fixedTruthWindowTail, taggedCell, indicator_apply] <;>
    split_ifs <;> norm_num

private theorem eventual_preceding_score_scales (C : ℝ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop,
      let w := precedingWindowWidth n
      let D := precedingGapCutoff n
      let E := C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ)
      1 < n ∧ w ≤ k ∧ w ≤ r ∧ D ≤ k ∧ 4*E ≤ D ∧
        Real.log n ^ 2 ≤ (n : ℝ)*w ∧ 1 ≤ Real.log n := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hw : Tendsto precedingWindowWidth atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 11/18)).comp hn
  have hD : Tendsto precedingGapCutoff atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/6)).comp hn
  have hL := Real.tendsto_log_atTop.comp hn
  have hquotSmall := isLittleO_log_rpow_rpow_atTop (s := (1/18 : ℝ)) (1/9) (by norm_num)
  have hquot := (hquotSmall.tendsto_div_nhds_zero.comp hn).const_mul (4*C)
  have hmeshSmall := isLittleO_log_rpow_rpow_atTop (s := (7/18 : ℝ)) 2 (by norm_num)
  have hmesh := hmeshSmall.tendsto_div_nhds_zero.comp hn
  simp only [Function.comp_apply, mul_zero] at hquot hmesh
  filter_upwards [eventually_gt_atTop (1 : ℕ), hw.eventually_le_const hk,
    hw.eventually_le_const hr, hD.eventually_le_const hk,
    hquot.eventually_le_const zero_lt_one, hmesh.eventually_le_const zero_lt_one,
    hL.eventually_ge_atTop 1] with n hn hkw hrw hkd hq hm hlog
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmesh : (n : ℝ)^(7/18 : ℝ) = (n : ℝ)*precedingWindowWidth n := by
    rw [precedingWindowWidth]
    conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn₀]
    norm_num
  have hq' : (4*C)*(Real.log n^(1/9 : ℝ)/(n : ℝ)^(1/18 : ℝ)) =
      4*(C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ))/precedingGapCutoff n := by
    rw [precedingGapCutoff, show 4*(C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ))/
        (n : ℝ)^(-(1/6) : ℝ) =
        (4*C)*(((n : ℝ)^(-(2/9) : ℝ)/(n : ℝ)^(-(1/6) : ℝ))*Real.log n^(1/9 : ℝ)) by ring,
      ← Real.rpow_sub hn₀, show (-(2/9) : ℝ)- -(1/6) = -(1/18) by norm_num,
      Real.rpow_neg hn₀.le]
    ring
  rw [hq'] at hq
  refine ⟨hn,hkw,hrw,hkd,?_,?_,hlog⟩
  · simpa only [one_mul] using
      (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ (-(1/6) : ℝ))).mp hq
  · rw [← Real.rpow_natCast, ← hmesh]
    simpa only [one_mul] using
      (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ (7/18 : ℝ))).mp hm

/-- The bound (S15.6) holds for every pair of jumps in the window,
on one event with arbitrarily small probability of failure. -/
theorem eventual_fixed_truth_recorded_score_between_jumps {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (hzero : J (y,y) = 0) (htail : 0 < s₀ y+s₁ y) :
    ∃ K > 0, ∀ ε > (0 : ℝ), ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      let w := precedingWindowWidth n
      let W := Ioc (y-w) y
      let D := precedingGapCutoff n
      let E := C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ)
      Except (mixedSamples μ n) (ENNReal.ofReal ε) (fun row =>
        ∀ a b : ℝ, a ∈ W → b ∈ W → a ≤ b →
          leastOccupiedJump row a → leastOccupiedJump row b →
          |fixedTruthRecordedPrefixLeft row W D b - fixedTruthRecordedPrefixLeft row W D a| ≤
            K*E*Real.log n*((n : ℝ)*w)) := by
  obtain ⟨_,r,hr,_,_,A,hA,hcounts⟩ := fixed_truth_local_grid_counts hμ hy htail
  let k := min y (1-y)/2
  have hk : 0 < k := half_pos (lt_min hy.1 (sub_pos.mpr hy.2))
  have hyk : 2*k ≤ y := by dsimp only [k]; linarith [min_le_left y (1-y)]
  have hyk' : 2*k ≤ 1-y := by dsimp only [k]; linarith [min_le_right y (1-y)]
  let K := 2*A/k^2 + 4
  refine ⟨K, by dsimp only [K]; positivity, fun ε hε => ?_⟩
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨C,hC,hcoarse⟩ := eventual_fixed_truth_coarse_and_short_gap hμ hvisit
    (Ioo_subset_Icc_self hy) hzero (le_refl (0 : ℝ)) (ε/3) hε'
  let budget := ENNReal.ofReal (ε/3)
  have hbudget : 0 < budget := ENNReal.ofReal_pos.mpr hε'
  have hs := (fixed_truth_preceding_short_gap_event hμ (Ioo_subset_Icc_self hy) hzero).eventually_le_const hbudget
  have hi := (fixed_truth_preceding_invSq_event hμ (Ioo_subset_Icc_self hy) hzero).eventually_le_const hbudget
  refine ⟨C,hC,?_⟩
  filter_upwards [hcoarse, hcounts, eventual_preceding_score_scales C hk hr, hs, hi]
    with n hcoarse hcounts hscale hshort hinv
  let w := precedingWindowWidth n
  let W := Ioc (y-w) y
  let D := precedingGapCutoff n
  let E := C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ)
  obtain ⟨hn,hwk,hwr,hDk,hED,hmesh,hL⟩ := hscale
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw : 0 < w := Real.rpow_pos_of_pos hn₀ _
  have hD : 0 < D := Real.rpow_pos_of_pos hn₀ _
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hn₀.le _))
    (Real.rpow_nonneg (by linarith) _)
  change 4*E ≤ D at hED
  change D ≤ k at hDk
  have hEk : 2*E ≤ k := by linarith
  have hinterior : ∀ x ∈ W, k ≤ x ∧ k ≤ 1-x :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hshort' : Except (mixedSamples μ n) budget
      (fun row => ∀ i : Fin n, row i ∉ fixedTruthShortCells y w D) := by
    apply Except.of_outer
    simpa only [Set.mem_setOf_eq, not_forall, not_not] using hshort
  have hinv' : Except (mixedSamples μ n) budget (fun row =>
      ∑ i, fixedTruthWindowInvSq W D (row i) ≤ Real.log n*((n : ℝ)*w)) := by
    apply Except.of_outer
    exact (measure_mono fun _ h => (lt_of_not_ge h).le).trans hinv
  have hvalid : Except (mixedSamples μ n) 0 (fun row =>
      (∀ i, row i ∈ legalCells) ∧ (labelledGrid row : Set ℝ) ⊆ Ioo 0 1 ∧
        ∀ i, 0 < cellMass id (row i)) := by
    apply Except.of_outer
    rw [le_zero_iff, ← ae_iff]
    filter_upwards [ae_mixed_valid μ n hμ.1] with row hrow
    refine ⟨fun i => ?_, ?_, fun i => truth_mass_pos (hrow i)⟩
    · have hi := hrow i
      generalize row i = c at hi ⊢
      rcases c with x | p | x <;> exact hi
    · intro x hx
      obtain ⟨⟨i, b⟩, rfl⟩ := mem_labelledGrid.mp hx
      exact endpoints_quantileCell (hrow i) (mem_cellEndpoints_iff_labelled.mpr ⟨b,rfl⟩)
  refine (((hcoarse.union hshort').union hinv').union hvalid).mono ?_ ?_
  · dsimp only [budget]
    rw [add_zero, ← ENNReal.ofReal_add hε'.le hε'.le,
      ← ENNReal.ofReal_add (add_nonneg hε'.le hε'.le) hε'.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rintro row ⟨⟨⟨⟨hrct,_,hfit⟩,hs⟩,hi⟩,hrow,hgrid,htruth⟩ a b ha hb hab hja hjb
    have hF := (leastOccupiedValue_maximizes hgrid htruth).1
    have hball := (hfit _ hF).1
    have hl : y-w ∈ Icc (y-r) (y+r) := ⟨by linarith, by linarith⟩
    have hy' : y ∈ Icc (y-r) (y+r) := ⟨by linarith, by linarith⟩
    have hcount := (hcounts row hrow hrct (y-w) y hl hy' (by linarith)
      (by simpa only [sub_sub_cancel] using hmesh)).2
    simp only [sub_sub_cancel] at hcount
    have htail := (tail_count_le_all_endpoints row W).trans hcount
    have hgap (i : Fin n) (p : ℝ × ℝ) (hp : row i = .inr (.inl p))
        (hhit : p.1 ∈ W ∨ p.2 ∈ W) : D < p.2-p.1 := by
      apply lt_of_not_ge
      intro h
      have htri : p ∈ LEANG1.orderedTriangle 0 1 := by
        simpa only [hp] using hrow i
      apply hs i
      rw [hp]
      have hsub : W ⊆ Icc (y-w) (y+w) := fun x hx =>
        ⟨hx.1.le, hx.2.trans (by linarith)⟩
      exact ⟨Sum.inl p, ⟨p, ⟨⟨sub_nonneg.mpr htri.2.2.le,h⟩,hhit.imp (fun ht => hsub ht) (fun hu => hsub hu)⟩,rfl⟩,rfl⟩
    have hbound := fixed_truth_recorded_score_between_jumps hgrid htruth
      (precedingWindowWidth_le_cutoff hn.le) hk hD hE hEk hED hinterior
      (fun x hx => hball x (Ioo_subset_Icc_self (hgrid hx))) hgap hab ha hb hja hjb
    refine hbound.trans ?_
    have hh : 0 ≤ (n : ℝ)*w := by positivity
    have hE' : 0 ≤ 2*E/k^2 := by positivity
    have hlog : (n : ℝ)*w ≤ Real.log n*((n : ℝ)*w) :=
      le_mul_of_one_le_left hh hL
    calc
      _ ≤ (2*E/k^2)*(A*((n : ℝ)*w)) + (4*E)*(Real.log n*((n : ℝ)*w)) :=
        add_le_add (mul_le_mul_of_nonneg_left htail hE')
          (mul_le_mul_of_nonneg_left hi (by positivity))
      _ ≤ (2*E/k^2)*(A*(Real.log n*((n : ℝ)*w))) +
          (4*E)*(Real.log n*((n : ℝ)*w)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hA.le) hE') _
      _ = _ := by dsimp only [K]; ring

#print axioms eventual_fixed_truth_recorded_score_between_jumps

end GW.LEANFULLB
