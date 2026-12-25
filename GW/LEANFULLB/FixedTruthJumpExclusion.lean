import GW.LEANFULLB.FixedTruthTranslationProduct
import GW.LEANFULLB.FixedTruthHitCellRate
import GW.LEANFULLB.FixedTruthTailAnchors

/-! From the translation comparison and the expected hit fraction to
agreement of all maximizing interpolations in the zero-diagonal case. -/

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design visitMeasure)
open LEANG3 (Except)

private theorem preceding_translation_scales :
    Tendsto precedingWindowWidth atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => √(n : ℝ) * precedingWindowWidth n) atTop (𝓝 0) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨(tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11/18)).comp hN, ?_⟩
  apply ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/9)).comp hN).congr'
  filter_upwards [hN.eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_apply, precedingWindowWidth]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]
  norm_num

private theorem anchor_translation_scales :
    Tendsto tailAnchorRadius atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => √(n : ℝ) * tailAnchorRadius n) atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop, 2 * tailAnchorRadius n ≤ precedingCellWidth n) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [tailAnchorRadius, Function.comp_apply, Real.rpow_one, Real.rpow_two] using
      ((isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) 2 (by positivity)).tendsto_div_nhds_zero.comp hN)
  · apply (((isLittleO_log_rpow_rpow_atTop (s := (1/2 : ℝ)) 2 (by positivity)).tendsto_div_nhds_zero.comp
      hN)).congr'
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn
    simp only [Function.comp_apply, Real.rpow_two, ← Real.sqrt_eq_rpow, tailAnchorRadius]
    calc
      _ = √(n : ℝ) * (Real.log n ^ 2 / (√(n : ℝ) * √(n : ℝ))) := by
        field_simp
        nlinarith only [congrArg (fun t : ℝ => Real.log n ^ 2 * t) (Real.mul_self_sqrt hn.le)]
      _ = _ := by rw [Real.mul_self_sqrt hn.le]
  · have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp hN
    filter_upwards [hpow.eventually_ge_atTop 2, hN.eventually_gt_atTop 0] with n hpow hn
    change 2 ≤ (n : ℝ)^(1/3 : ℝ) at hpow
    have hfac : (n : ℝ)^(1/3 : ℝ) * tailAnchorRadius n = precedingCellWidth n := by
      unfold tailAnchorRadius precedingCellWidth
      rw [div_eq_mul_inv]
      calc
        _ = ((n : ℝ)^(1/3 : ℝ) * (n : ℝ)^(-1 : ℝ)) * Real.log n ^ 2 := by
          rw [Real.rpow_neg_one]
          ring
        _ = _ := by rw [← Real.rpow_add hn]; norm_num
    rw [← hfac]
    exact mul_le_mul_of_nonneg_right hpow (by unfold tailAnchorRadius; positivity)

private theorem precedingCell_one {y : ℝ} {n : ℕ} :
    precedingCell y n 1 = Ioc (y - precedingCellWidth n) y := by
  simp [precedingCell, precedingEndpoint]

/-- Equation (S15.5) for the actual marked sample law. -/
theorem eventual_fixed_truth_first_cell_bound {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, 0 < precedingCellCount n →
      (mixedSamples μ n).real (precedingCellHit y n 1) ≤
        (∑ i ∈ Finset.range (precedingCellCount n),
          (mixedSamples μ n).real (precedingCellHit y n (i+1))) / precedingCellCount n +
            C * √(n : ℝ) * precedingWindowWidth n := by
  obtain ⟨r, hr, ε, hε, C, hC, htranslate⟩ :=
    fixed_truth_translation_forward_events hμ hy h₀ h₁
  refine ⟨C, hC, ?_⟩
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hwlim := preceding_translation_scales.1
  filter_upwards [hwlim.eventually_le_const hr, hwlim.eventually_le_const hε,
    hN.eventually_gt_atTop 1] with n hrn hεn hn hm
  let m := precedingCellCount n
  let w := precedingWindowWidth n
  let s := precedingCellWidth n
  let σ := fun i : Fin m => (i.val : ℝ) * s
  let u := fun i : Fin m => precedingEndpoint y n (i.val + 1)
  let v := fun i : Fin m => precedingEndpoint y n i.val
  have hs : 0 ≤ s := by unfold s precedingCellWidth; positivity
  have hends (i : Fin m) : u i ∈ Icc (y-w) y ∧ v i ∈ Icc (y-w) y := by
    have h := preceding_cell_span (y := y) (n := n) (i := i.val) (j := i.val + 1)
      hn (Nat.lt_succ_self _) i.isLt
    exact ⟨h.2.1, h.2.2.1⟩
  have hσ₀ (i : Fin m) : 0 ≤ σ i := mul_nonneg (Nat.cast_nonneg _) hs
  have hσw (i : Fin m) : σ i ≤ w := by
    have hv := (hends i).2.1
    change y-w ≤ y - (i.val : ℝ) * s at hv
    dsimp [σ]
    linarith
  have hdist (x : ℝ) (hx : x ∈ Icc (y-w) y) : dist x y ≤ r := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
    linarith [hx.1]
  have hchoice (i : Fin m) := htranslate (σ i) ((abs_of_nonneg (hσ₀ i)).trans_le ((hσw i).trans hεn))
  choose ψ hψ0 hψ1 hshift hcomp using hchoice
  have hu (i : Fin m) : ψ i (u i) = y-s := by
    rw [hshift i _ (hdist _ (hends i).1)]
    simp only [u, precedingEndpoint, Nat.cast_add, Nat.cast_one, σ, s]
    ring
  have hv (i : Fin m) : ψ i (v i) = y := by
    rw [hshift i _ (hdist _ (hends i).2)]
    simp [v, precedingEndpoint, σ, s]
  have hδ (i : Fin m) := hcomp i n
    {row | ∃ t ∈ Ioc (y-s) y, leastOccupiedJump row t}
    (measurableSet_leastOccupiedJump_hit measurableSet_Ioc)
  have havg := leastOccupiedJump_probability_le_average hm (mixedSamples μ n) ψ hψ1
    (y-s) y u v hu hv (C * √(n : ℝ) * w) (fun i => by
      have h := (le_abs_self _).trans (hδ i)
      rw [abs_of_nonneg (hσ₀ i)] at h
      have h' := mul_le_mul_of_nonneg_left (hσw i) (show 0 ≤ C * √(n : ℝ) by positivity)
      linarith only [h, h'])
  simp only [precedingCellHit, precedingCell_one]
  simp only [precedingCell, Nat.add_sub_cancel]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (mixedSamples μ n).real
    {row | ∃ x ∈ Ioc (precedingEndpoint y n (i+1)) (precedingEndpoint y n i), leastOccupiedJump row x})]
  exact havg

/-- The first mesh cell is hit with probability tending to zero. -/
theorem eventual_fixed_truth_first_cell_hit_small {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (hzero : J (y,y) = 0) (htail : 0 < s₀ y + s₁ y)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      0 < precedingCellCount n ∧ (mixedSamples μ n).real (precedingCellHit y n 1) ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := eventual_fixed_truth_first_cell_bound hμ hy h₀ h₁
  intro ε hε
  have hsmall : Tendsto (fun n : ℕ => C * (√(n : ℝ) * precedingWindowWidth n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using preceding_translation_scales.2.const_mul C
  filter_upwards [hbound, eventual_fixed_truth_hitCell_average hμ hvisit hy hzero htail
    (ε/2) (by positivity), hsmall.eventually_le_const (show 0 < ε/2 by positivity)] with n hb ⟨hm, ha⟩ hs
  exact ⟨hm, (hb hm).trans (by rw [mul_assoc]; linarith only [ha, hs])⟩

/-- The window containing the two tail anchors is jump-free with
probability tending to one. -/
theorem eventual_fixed_truth_anchor_jumpFree {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (hzero : J (y,y) = 0) (htail : 0 < s₀ y + s₁ y)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Except (mixedSamples μ n) (ENNReal.ofReal ε) (fun row =>
        ∀ t ∈ Ioc (y-tailAnchorRadius n) (y+tailAnchorRadius n), ¬ leastOccupiedJump row t) := by
  obtain ⟨r, hr, δ, hδ, C, hC, htranslate⟩ :=
    fixed_truth_translation_forward_events hμ hy h₀ h₁
  intro ε hε
  obtain ⟨hlim, hrate, hmesh⟩ := anchor_translation_scales
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsmall : Tendsto (fun n : ℕ => C * (√(n : ℝ) * tailAnchorRadius n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hrate.const_mul C
  filter_upwards [eventual_fixed_truth_first_cell_hit_small hμ hvisit hy hzero htail h₀ h₁
    (ε/2) (by positivity), hlim.eventually_le_const hδ,
    preceding_translation_scales.1.eventually_le_const hr, hmesh, hN.eventually_gt_atTop 1,
    hsmall.eventually_le_const (show 0 < ε/2 by positivity)] with
    n ⟨hm, hfirst⟩ hsmallδ hw hmesh hn hsmall
  let d := tailAnchorRadius n
  let s := precedingCellWidth n
  let P := mixedSamples μ n
  letI : Fact ((∑' j, μ j univ) = 1) := ⟨hμ.1⟩
  letI : IsProbabilityMeasure P := mixedSamples_probability μ n
  have hd : 0 ≤ d := by unfold d tailAnchorRadius; positivity
  have hs : 0 ≤ s := by unfold s precedingCellWidth; positivity
  have hs_le : s ≤ precedingWindowWidth n := by
    have h := (preceding_cell_span (y := y) (n := n) (i := 0) (j := 1) hn (by decide) hm).2.1.1
    simp [precedingEndpoint] at h
    linarith
  obtain ⟨ψ, _, hone, hshift, hcomp⟩ := htranslate d ((abs_of_nonneg hd).trans_le hsmallδ)
  have hleft : ψ (y - s) = y-s+d := by
    apply hshift
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg hs]
    exact hs_le.trans hw
  have hright : ψ y = y+d := hshift y (by simpa using hr.le)
  let B := {row : Rows Cell n | ∃ t ∈ Ioc (y-s+d) (y+d), leastOccupiedJump row t}
  let W := {row : Rows Cell n | ∃ t ∈ Ioc (y-d) (y+d), leastOccupiedJump row t}
  have hforward : Measurable (fun row : Rows Cell n => mapOccupiedCoords ψ ∘ row) :=
    measurable_pi_lambda _ fun i =>
      (measurable_mapOccupiedCoords ψ.continuous.measurable).comp (measurable_pi_apply i)
  have hmap : (P.map (fun row : Rows Cell n => mapOccupiedCoords ψ ∘ row)).real B =
      P.real (precedingCellHit y n 1) := by
    have he := leastOccupiedJump_interval_preimage (n := n) ψ hone (y-s) y
    rw [hleft, hright] at he
    rw [measureReal_def, Measure.map_apply hforward
      (measurableSet_leastOccupiedJump_hit measurableSet_Ioc), he, measureReal_def]
    simp [precedingCellHit, precedingCell_one, s]
  have hB := (le_abs_self _).trans (hcomp n B (measurableSet_leastOccupiedJump_hit measurableSet_Ioc))
  rw [hmap, abs_of_nonneg hd, mul_assoc] at hB
  have hBW : W ⊆ B := by
    rintro row ⟨t, ht, hj⟩
    have hcmp : y-s+d ≤ y-d := by linarith only [hmesh]
    exact ⟨t, ⟨hcmp.trans_lt ht.1, ht.2⟩, hj⟩
  have hRW : P.real W ≤ ε := (measureReal_mono hBW).trans (by linarith only [hB, hfirst, hsmall])
  refine ⟨W, measurableSet_leastOccupiedJump_hit measurableSet_Ioc, ?_, ?_⟩
  · exact fun row h t ht hj => h ⟨t, ht, hj⟩
  · simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P W)] using
      ENNReal.ofReal_le_ofReal hRW

/-- At zero diagonal, all maximizing interpolations agree at the target
with probability tending to one, under the paper's assumptions. -/
theorem eventual_fixed_truth_zero_diagonal_agreement {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (hzero : J (y,y) = 0) (htail : 0 < s₀ y + s₁ y)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Except (mixedSamples μ n) (ENNReal.ofReal ε)
        (fun row => ∀ F ∈ maximizingCDFs row, F y = leastOccupiedValue row y) :=
  eventual_fixed_truth_agreement_of_jumpFree hμ hy htail
    (eventual_fixed_truth_anchor_jumpFree hμ hvisit hy hzero htail h₀ h₁)

/-- In original time, the common value is the lower step fit evaluated
at the true event quantile. Here the fibre is the ordinary mixed NPMLE. -/
theorem eventual_fixed_truth_original_agreement {a b t : ℝ} (ν : ProbabilityMeasure ℝ)
    {f : ℝ → ℝ} (hf : EventDensity a b ν f) (ht : t ∈ Ioo a b)
    {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) :
    let y := cdf (ν : Measure ℝ) t
    J (y,y) = 0 → 0 < s₀ y + s₁ y → ContDiffAt ℝ 2 s₀ y → ContDiffAt ℝ 2 s₁ y →
      ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        Except (mixedSamples μ n) (ENNReal.ofReal ε)
          (fun row => ∀ F ∈ mixedOriginalMaximizers a b ν row, F t = leastOccupiedValue row y) := by
  intro y hzero htail h₀ h₁ ε hε
  obtain ⟨e, he, ha, hb⟩ := eventDensity_orderIso (ht.1.trans ht.2) ν hf
  have ht' : e t = y := he (Ioo_subset_Icc_self ht)
  have hy : y ∈ Ioo 0 1 := by
    rw [← ht']
    exact ⟨ha ▸ e.strictMono ht.1, hb ▸ e.strictMono ht.2⟩
  filter_upwards [eventual_fixed_truth_zero_diagonal_agreement hμ hvisit hy hzero htail h₀ h₁ ε hε]
    with n hn
  have hclock := mixed_ae_maximizers_transport ν e he ha hb μ n hμ.1
  have hae := Except.of_outer (ae_iff.mp hclock).le
  refine (hn.union (hae : Except _ 0 _)).mono (by rw [add_zero]) ?_
  rintro row ⟨hquant, hfibre⟩ F hF
  have h := hquant (F ∘ e.symm) ((hfibre F).mp hF)
  rw [← ht', Function.comp_apply, e.symm_apply_apply] at h
  simpa only [ht'] using h

#print axioms eventual_fixed_truth_first_cell_bound
#print axioms eventual_fixed_truth_first_cell_hit_small
#print axioms eventual_fixed_truth_anchor_jumpFree
#print axioms eventual_fixed_truth_zero_diagonal_agreement
#print axioms eventual_fixed_truth_original_agreement

end GW.LEANFULLB
