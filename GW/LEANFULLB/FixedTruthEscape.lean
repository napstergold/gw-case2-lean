import GW.LEANFULLB.FixedTruthShiftEvent
import GW.LEANFULLB.FixedTruthCoupling

/-! Bounded-interval escape from the shift of the two marginal fits. -/

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design visitMeasure)
open LEANG3 (Except)
open private rowLaw from GW.LEANFULLB.FixedTruthReplacementModel

/-- Apply the coupling window bound to the two projections. It only
needs the law comparison on the measurable upper tail at this endpoint. -/
theorem fixed_truth_interval_mass_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Q : Measure Y} [IsProbabilityMeasure Q] {P P' : Measure X} {f g : Y → X} {T : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hT : Measurable T)
    (hfst : Q.map f = P) (hsnd : Q.map g = P') {l u s d ε : ℝ} (hw : u-l < s) (hs : 0 ≤ s)
    (hd : |P.real (T ⁻¹' Ioi u)-P'.real (T ⁻¹' Ioi u)| ≤ d)
    (hε : 0 ≤ ε) (hshift : Except Q (ENNReal.ofReal ε) (fun row => s ≤ T (g row)-T (f row))) :
    P (T ⁻¹' Icc l u) ≤ ENNReal.ofReal (d+ε) := by
  let H := T ⁻¹' Ioi u
  have hH : MeasurableSet H := hT measurableSet_Ioi
  have hP : P H ≠ ∞ := hfst ▸ measure_ne_top (Q.map f) H
  have hP' : P' H ≠ ∞ := hsnd ▸ measure_ne_top (Q.map g) H
  have hd₀ : 0 ≤ d := (abs_nonneg _).trans hd
  have htail : Q {row | u < T (g row)} ≤ Q {row | u < T (f row)} + ENNReal.ofReal d := by
    change Q (g ⁻¹' H) ≤ Q (f ⁻¹' H) + ENNReal.ofReal d
    rw [← Measure.map_apply hg hH, ← Measure.map_apply hf hH, hsnd, hfst,
      ← ENNReal.ofReal_toReal hP', ← ENNReal.ofReal_toReal hP,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hd₀]
    apply ENNReal.ofReal_le_ofReal
    have h := (abs_le.mp hd).1
    change -d ≤ (P H).toReal - (P' H).toReal at h
    linarith only [h]
  obtain ⟨bad, _, hgood, hmass⟩ := hshift
  have hbad : Q {row | T (g row) < T (f row)+s} ≤ ENNReal.ofReal ε := by
    refine (measure_mono (fun row h => ?_)).trans hmass
    by_contra hrow
    have h' := hgood row hrow
    change T (g row) < T (f row)+s at h
    linarith only [h, h']
  have h := window_mass_le_of_upward_coupling Q (hT.comp hf) hs
    (show u < l+s by linarith only [hw]) htail
  change Q (f ⁻¹' (T ⁻¹' Icc l u)) ≤ _ at h
  rw [← Measure.map_apply hf (hT measurableSet_Icc), hfst] at h
  exact h.trans ((add_le_add_left hbad _).trans_eq (ENNReal.ofReal_add hd₀ hε).symm)

/-- At a positive left tail, the lower occupied fit escapes every
bounded interval on the paper's logarithmically refined scale. -/
theorem eventual_fixed_truth_left_escape {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (hzero : J (y,y) = 0) (hleft : 0 < s₀ y)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      mixedSamples μ n {row | |scaledAt n (leastOccupiedValue row) y y| ≤ M} ≤
        ENNReal.ofReal ε := by
  by_cases hM : 0 ≤ M
  swap
  · exact Eventually.of_forall fun n => by
      rw [show {row : Rows Cell n | |scaledAt n (leastOccupiedValue row) y y| ≤ M} = ∅ by
        ext row
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        exact fun h => hM ((abs_nonneg _).trans h), measure_empty]
      exact zero_le _
  obtain ⟨c, hc, hevent⟩ := eventual_fixed_truth_replacement_shift_event hμ hvisit hy hzero hleft h₀ h₁
  let K := (2*M+1)/c
  have hK : 0 < K := div_pos (by positivity) hc
  have hwide : M-(-M) < c*K := by
    have heq : c*K = 2*M+1 := by dsimp only [K]; field_simp
    linarith only [heq]
  have hhalf : 0 < ε/2 := by positivity
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hevent hK hhalf,
    eventual_fixed_truth_replacement_model_events hμ hy h₀ h₁ hK.le hhalf,
    hN.eventually_gt_atTop 1] with n hcoup hdist hn
  obtain ⟨hQ, hfst, hsnd, hshift⟩ := hcoup
  let w := cubeRate n * Real.log n^(1/2 : ℝ)
  let Z := fixedTruthLeftRows (Icc (y-w) (y+w))
  let θ := ENNReal.ofReal (K/logScale n)
  let Q := Measure.pi fun _ : Fin n =>
    fixedTruthReplacement (rowLaw μ) fixedTruthRightRows Z θ
  let P := mixedSamples μ n
  let P' := Measure.pi fun _ : Fin n => fixedTruthModified (rowLaw μ) fixedTruthRightRows Z θ
  let f : Rows (Cell × Cell) n → Rows Cell n := fun row i => (row i).1
  let g : Rows (Cell × Cell) n → Rows Cell n := fun row i => (row i).2
  let T : Rows Cell n → ℝ := fun row => scaledAt n (leastOccupiedValue row) y y
  letI : IsProbabilityMeasure Q := hQ
  letI : Fact ((∑' j, μ j univ) = 1) := ⟨hμ.1⟩
  letI : IsProbabilityMeasure P := mixedSamples_probability μ n
  have hf : Measurable f := measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)
  have hg : Measurable g := measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i)
  have hT : Measurable T :=
    measurable_const.mul ((measurable_leastOccupiedValue.comp
      (measurable_id.prodMk measurable_const)).sub measurable_const)
  have hs : 0 < logScale n := Real.rpow_pos_of_pos
    (mul_pos (zero_lt_one.trans hn) (Real.log_pos hn)) _
  have hscaled : Except Q (ENNReal.ofReal (ε/2)) (fun row => c*K ≤ T (g row)-T (f row)) := by
    refine hshift.mono le_rfl fun row h => ?_
    have h' := (div_le_iff₀ hs).mp h
    dsimp only [T, scaledAt, f, g]
    linarith only [h']
  have hm := fixed_truth_interval_mass_le hf hg hT hfst (show Q.map g = P' from hsnd)
    hwide (mul_nonneg hc.le hK.le) (hdist _ (hT measurableSet_Ioi)) hhalf.le hscaled
  rw [add_halves] at hm
  have hset : {row : Rows Cell n | |scaledAt n (leastOccupiedValue row) y y| ≤ M} =
      T ⁻¹' Icc (-M) M := by
    ext row
    change |T row| ≤ M ↔ -M ≤ T row ∧ T row ≤ M
    exact abs_le
  rw [hset]
  exact hm

end GW.LEANFULLB
