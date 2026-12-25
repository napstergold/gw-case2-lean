import GW.LEANFULLB.FixedTruthEndpointPairs
import GW.LEANFULLB.FixedTruthPairConcentration

/-! The anti-concentration bound on the actual recorded spans in S15.4. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace GW.LEANFULLB

open LEANMIX (Cell Design)
open LEANFULLA (cellLaw)

noncomputable section

/-- The restriction of a finite product to the coordinates in a finset
has the corresponding subproduct law. -/
theorem fixed_truth_product_subfamily {ι : Type*} [Fintype ι]
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (s : Finset ι) :
    MeasurePreserving (fun x : ι → ℝ => fun i : s => x i)
      (Measure.pi P) (Measure.pi fun i : s => P i) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· ∈ s)
  have he := measurePreserving_piEquivPiSubtypeProd P (· ∈ s)
  have hp : MeasurePreserving Prod.fst
      ((Measure.pi fun i : s => P i).prod (Measure.pi fun i : {i // i ∉ s} => P i))
      (Measure.pi fun i : s => P i) :=
    ⟨measurable_fst, by simp⟩
  have htypes : (Subtype.fintype (· ∈ s)) = Finset.Subtype.fintype s :=
    Subsingleton.elim _ _
  rw [htypes] at he
  exact hp.comp (show MeasurePreserving e _ _ from he)

/-- The span count supplies the effective sample size in the
anti-concentration estimate under the actual conditional score law. -/
theorem fixed_truth_conditional_span_bound {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {n : ℕ} {W S : Set ℝ} {D : ℝ} (record : Rows (ℝ ⊕ Unit) n)
    {π : ℝ≥0∞} (hπ : 0 < π)
    (hsign : ∀ i : Fin n, record i ∈ range Sum.inl → ∀ positive : Bool,
      π ≤ fixedTruthScoreKernel μ W D (record i) (fixedTruthScoreSignSet positive))
    {H M : ℝ} (hH : 0 ≤ H) (hM : 0 < M)
    (hcount : M ≤ ((fixedTruthRecordIndices record S).card : ℝ)) :
    (fixedTruthSampleScoreKernel μ n W D record).real
      {score | |∑ i ∈ fixedTruthRecordIndices record S, score i| ≤ H}
      ≤ (20 / π.toReal^4 + Real.sqrt (2 / π.toReal^2)) * (2*H+1) / Real.sqrt M := by
  classical
  let s := fixedTruthRecordIndices record S
  let P (i : Fin n) := fixedTruthScoreKernel μ W D (record i)
  let f (score : Rows ℝ n) (i : s) := score i
  have hf := fixed_truth_product_subfamily P s
  have hpos : 0 < s.card := by exact_mod_cast hM.trans_le hcount
  letI : Nonempty s := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨i, hi⟩⟩
  let E : Set (s → ℝ) := {x | (∑ i, x i) ∈ Icc (-H) (-H+2*H)}
  have hE : MeasurableSet E :=
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)) measurableSet_Icc
  have heq : f ⁻¹' E = {score | |∑ i ∈ s, score i| ≤ H} := by
    ext score
    change ((∑ i : s, score i) ∈ Icc (-H) (-H+2*H)) ↔ _
    rw [show (∑ i : s, score i) = ∑ i ∈ s, score i from Finset.sum_attach s score]
    rw [mem_Icc, mem_setOf_eq, abs_le, show -H+2*H = H by ring]
  have hs (i : s) : record i ∈ range Sum.inl := by
    have hi : i.val ∈ s := i.property
    obtain ⟨x, _, hx⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨x, hx⟩
  change (Measure.pi P).real _ ≤ _
  rw [← heq, Measure.real, ← Measure.map_apply hf.measurable hE, hf.map_eq]
  calc
    _ ≤ (20 / π.toReal^4 + Real.sqrt (2 / π.toReal^2)) * (2*H+1) /
        Real.sqrt (Fintype.card s) := by
      exact fixed_truth_paired_interval_bound (fun i : s => P i) hπ
        (fun i => hsign i (hs i) true) (fun i => hsign i (hs i) false)
        (-H) (2*H) (by positivity)
    _ ≤ _ := by
      rw [Fintype.card_coe]
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hM)
        (Real.sqrt_le_sqrt hcount)


private def closeSpan {n : ℕ} (S : Set ℝ) (H : ℝ) :
    Set (Rows (ℝ ⊕ Unit) n × Rows ℝ n) :=
  {p | |∑ i ∈ fixedTruthRecordIndices p.1 S, p.2 i| ≤ H}

private theorem measurableSet_closeSpan {n : ℕ} {S : Set ℝ} (hS : MeasurableSet S) (H : ℝ) :
    MeasurableSet (closeSpan (n := n) S H) := by
  classical
  apply measurableSet_le _ measurable_const
  apply Measurable.abs
  simp only [fixedTruthRecordIndices, Finset.sum_filter]
  refine Finset.measurable_sum _ fun i _ => ?_
  have hp : Measurable (fun p : Rows (ℝ ⊕ Unit) n × Rows ℝ n => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact ((measurable_pi_apply i).comp measurable_snd).indicator
    (hp (measurableSet_inl_image.mpr hS))

/-- Integrating a single conditional span bound over the count event
gives the same unconditional estimate for the original sample. -/
theorem fixed_truth_close_endpoint_probability {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    [IsProbabilityMeasure (cellLaw μ)] {n : ℕ} {W : Set ℝ} (hW : MeasurableSet W)
    {D y c C H : ℝ} (hH : 0 ≤ H) (hc : 0 < c*((n : ℝ)*precedingCellWidth n))
    {π : ℝ≥0∞} (hπ : 0 < π)
    (hsign : ∀ᵐ record ∂fixedTruthSampleRecordLaw μ n W, ∀ i : Fin n,
      record i ∈ range Sum.inl → ∀ positive : Bool,
      π ≤ fixedTruthScoreKernel μ W D (record i) (fixedTruthScoreSignSet positive))
    {i j : ℕ} (hij : i < j) (hj : j ≤ precedingCellCount n) :
    (mixedSamples μ n).real {row |
      fixedTruthRecordCountEvent y n c C (fixedTruthRecord W ∘ row) ∧
      |fixedTruthRecordedPrefix row W D (precedingEndpoint y n i) -
        fixedTruthRecordedPrefix row W D (precedingEndpoint y n j)| ≤ H} ≤
    (20 / π.toReal^4 + Real.sqrt (2 / π.toReal^2)) * (2*H+1) /
      Real.sqrt (c*((n : ℝ)*precedingCellWidth n)*((j : ℝ)-i)) := by
  let S := Ioc (precedingEndpoint y n j) (precedingEndpoint y n i)
  let R (row : Rows Cell n) := fixedTruthRecord W ∘ row
  let Z (row : Rows Cell n) (i : Fin n) := fixedTruthRecordedScore W D (row i)
  let Q := fixedTruthSampleRecordLaw μ n W
  let κ := fixedTruthSampleScoreKernel μ n W D
  let T := Prod.fst ⁻¹' {record | fixedTruthRecordCountEvent y n c C record} ∩ closeSpan (n := n) S H
  let M := c*((n : ℝ)*precedingCellWidth n)*((j : ℝ)-i)
  let B := (20 / π.toReal^4 + Real.sqrt (2 / π.toReal^2)) * (2*H+1) / Real.sqrt M
  have hR : Measurable R := measurable_pi_lambda _ fun i =>
    (measurable_fixedTruthRecord hW).comp (measurable_pi_apply i)
  have hZ : Measurable Z := measurable_pi_lambda _ fun i =>
    (measurable_fixedTruthRecordedScore hW D).comp (measurable_pi_apply i)
  letI : Fact ((∑' j, μ j univ) = 1) := ⟨hμ.1⟩
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_map hR.aemeasurable
  have hT : MeasurableSet T :=
    (measurable_fst (measurableSet_fixedTruthRecordCountEvent y n c C)).inter
      (measurableSet_closeSpan measurableSet_Ioc H)
  have hgap : 0 < (j : ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
  have hM : 0 < M := mul_pos hc hgap
  have he : precedingEndpoint y n j ≤ precedingEndpoint y n i := by
    have hwidth : 0 ≤ precedingCellWidth n := by unfold precedingCellWidth; positivity
    have hcast : (i : ℝ) ≤ j := by exact_mod_cast hij.le
    unfold precedingEndpoint
    linarith [mul_le_mul_of_nonneg_right hcast hwidth]
  have hcond : ∀ᵐ record ∂Q, κ record (Prod.mk record ⁻¹' T) ≤ ENNReal.ofReal B := by
    filter_upwards [hsign] with record hrecord
    by_cases hcnt : fixedTruthRecordCountEvent y n c C record
    · have ht : Prod.mk record ⁻¹' T =
          {score | |∑ k ∈ fixedTruthRecordIndices record S, score k| ≤ H} := by
        ext score
        simp [T, closeSpan, hcnt]
      rw [ht, ← ofReal_measureReal (μ := κ record)]
      apply ENNReal.ofReal_le_ofReal
      apply fixed_truth_conditional_span_bound record hπ hrecord hH hM
      simpa only [M, mul_assoc] using fixed_truth_recorded_span_count hcnt hij hj
    · have ht : Prod.mk record ⁻¹' T = ∅ := by ext score; simp [T, hcnt]
      simp [ht]
  have hp : (mixedSamples μ n) ((fun row => (R row, Z row)) ⁻¹' T) ≤ ENNReal.ofReal B := by
    rw [← Measure.map_apply (hR.prodMk hZ) hT]
    simp only [R, Z, Function.comp_def]
    rw [← fixed_truth_sample_score_kernel_disintegrates hμ hW n D, Measure.compProd_apply hT]
    refine (lintegral_mono_ae hcond).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have heq : (fun row => (R row, Z row)) ⁻¹' T =
      {row | fixedTruthRecordCountEvent y n c C (fixedTruthRecord W ∘ row) ∧
        |fixedTruthRecordedPrefix row W D (precedingEndpoint y n i) -
          fixedTruthRecordedPrefix row W D (precedingEndpoint y n j)| ≤ H} := by
    ext row
    simp [T, closeSpan, S, R, Z, fixed_truth_recorded_span_sum row W D he]
  rw [heq] at hp
  have hB : 0 ≤ B := by unfold B; positivity
  exact (ENNReal.toReal_mono (by simp) hp).trans_eq (ENNReal.toReal_ofReal hB)


/-- The total mass of the close endpoint pairs on the count event.
This is the expected number of such pairs, with each pair counted once. -/
theorem eventual_fixed_truth_close_endpoint_pairs {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y+s₁ y) :
    ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ c C H : ℝ, 0 < c → 0 ≤ H →
      let W := Ioc (y-precedingWindowWidth n) y
      let D := precedingGapCutoff n
      let L := precedingCellCount n
      (∑ i ∈ Finset.range L, ∑ k ∈ Finset.range (L-i),
        (mixedSamples μ n).real {row |
          fixedTruthRecordCountEvent y n c C (fixedTruthRecord W ∘ row) ∧
          |fixedTruthRecordedPrefix row W D (precedingEndpoint y n i) -
            fixedTruthRecordedPrefix row W D (precedingEndpoint y n (i+k+1))| ≤ H}) ≤
        (2*K*(H+1) / Real.sqrt (c*((n : ℝ)*precedingCellWidth n))) * L * Real.sqrt L := by
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, LEANFULLA.withDensity_eq_occupied,
      LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
  obtain ⟨π, hπ, hsign⟩ := eventual_fixed_truth_sample_conditional_score_signs hμ hy htail
  let A := 20 / π.toReal^4 + Real.sqrt (2 / π.toReal^2)
  refine ⟨2*A+1, by dsimp [A]; positivity, ?_⟩
  filter_upwards [hsign, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1]
    with n hn hn₁
  intro c C H hc hH
  let W := Ioc (y-precedingWindowWidth n) y
  let D := precedingGapCutoff n
  let L := precedingCellCount n
  let b := c*((n : ℝ)*precedingCellWidth n)
  have hb : 0 < b := by
    have hw : 0 < precedingCellWidth n := by
      unfold precedingCellWidth
      exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hn₁) _)
        (sq_pos_of_pos (Real.log_pos hn₁))
    exact mul_pos hc (mul_pos (zero_lt_one.trans hn₁) hw)
  let p (i j : ℕ) := (mixedSamples μ n).real {row |
    fixedTruthRecordCountEvent y n c C (fixedTruthRecord W ∘ row) ∧
    |fixedTruthRecordedPrefix row W D (precedingEndpoint y n i) -
      fixedTruthRecordedPrefix row W D (precedingEndpoint y n j)| ≤ H}
  let B := (2*A+1)*(H+1) / Real.sqrt b
  have hB : 0 ≤ B := by unfold B A; positivity
  have hp (i k : ℕ) (hi : i < L) (hk : k < L-i) :
      p i (i+k+1) ≤ B / Real.sqrt ((k : ℝ)+1) := by
    have hij : i < i+k+1 := by omega
    have hj : i+k+1 ≤ L := by omega
    have hp := fixed_truth_close_endpoint_probability hμ (W := W) (D := D) (y := y) (C := C) measurableSet_Ioc
      hH hb hπ hn hij hj
    change p i (i+k+1) ≤ _ at hp
    have hgap : ((i+k+1 : ℕ) : ℝ)-i = (k : ℝ)+1 := by push_cast; ring
    rw [hgap, ← show b = c*((n : ℝ)*precedingCellWidth n) from rfl,
      Real.sqrt_mul hb.le, ← div_div] at hp
    refine hp.trans ?_
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hA : 0 ≤ A := by unfold A; positivity
    change A * (2*H+1) ≤ (2*A+1)*(H+1)
    nlinarith only [hA, hH]
  have hs := fixed_truth_endpoint_pair_bound L p hB hp
  change (∑ i ∈ Finset.range L, ∑ k ∈ Finset.range (L-i), p i (i+k+1)) ≤ _
  convert hs using 1
  dsimp only [B, b]
  ring


/-- The expected count of close pairs on the record-count event, in
the original model. Each pair occurs once in the sum of indicators. -/
theorem eventual_fixed_truth_expected_close_pairs {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y+s₁ y) :
    ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ c C H : ℝ, 0 < c → 0 ≤ H →
      let W := Ioc (y-precedingWindowWidth n) y
      let D := precedingGapCutoff n
      let L := precedingCellCount n
      (∫ row, ∑ i ∈ Finset.range L, ∑ k ∈ Finset.range (L-i),
        {r | fixedTruthRecordCountEvent y n c C (fixedTruthRecord W ∘ r) ∧
          |fixedTruthRecordedPrefix r W D (precedingEndpoint y n i) -
            fixedTruthRecordedPrefix r W D (precedingEndpoint y n (i+k+1))| ≤ H}.indicator
          (fun _ => (1 : ℝ)) row ∂mixedSamples μ n) ≤
        (2*K*(H+1) / Real.sqrt (c*((n : ℝ)*precedingCellWidth n))) * L * Real.sqrt L := by
  obtain ⟨K,hK,hbound⟩ := eventual_fixed_truth_close_endpoint_pairs hμ hy htail
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with n hn
  intro c C H hc hH
  letI : Fact ((∑' j, μ j univ) = 1) := ⟨hμ.1⟩
  let W := Ioc (y-precedingWindowWidth n) y
  let D := precedingGapCutoff n
  let L := precedingCellCount n
  let E (i k : ℕ) : Set (Rows Cell n) := {r |
    fixedTruthRecordCountEvent y n c C (fixedTruthRecord W ∘ r) ∧
    |fixedTruthRecordedPrefix r W D (precedingEndpoint y n i) -
      fixedTruthRecordedPrefix r W D (precedingEndpoint y n (i+k+1))| ≤ H}
  let R (row : Rows Cell n) := fixedTruthRecord W ∘ row
  let Z (row : Rows Cell n) (i : Fin n) := fixedTruthRecordedScore W D (row i)
  have hW : MeasurableSet W := measurableSet_Ioc
  have hR : Measurable R := measurable_pi_lambda _ fun i =>
    (measurable_fixedTruthRecord hW).comp (measurable_pi_apply i)
  have hZ : Measurable Z := measurable_pi_lambda _ fun i =>
    (measurable_fixedTruthRecordedScore hW D).comp (measurable_pi_apply i)
  have hE (i k : ℕ) : MeasurableSet (E i k) := by
    let S := Ioc (precedingEndpoint y n (i+k+1)) (precedingEndpoint y n i)
    have he : precedingEndpoint y n (i+k+1) ≤ precedingEndpoint y n i := by
      have hw : 0 ≤ precedingCellWidth n := by unfold precedingCellWidth; positivity
      have hi : (i : ℝ) ≤ ((i+k+1 : ℕ) : ℝ) := by exact_mod_cast (show i ≤ i+k+1 by omega)
      unfold precedingEndpoint
      linarith [mul_le_mul_of_nonneg_right hi hw]
    let T := Prod.fst ⁻¹' {record | fixedTruthRecordCountEvent y n c C record} ∩
      closeSpan (n := n) S H
    have hT : MeasurableSet T :=
      (measurable_fst (measurableSet_fixedTruthRecordCountEvent y n c C)).inter
        (measurableSet_closeSpan measurableSet_Ioc H)
    have heq : (fun row => (R row, Z row)) ⁻¹' T = E i k := by
      ext row
      simp [T, closeSpan, E, S, R, Z, fixed_truth_recorded_span_sum row W D he]
    rw [← heq]
    exact (hR.prodMk hZ) hT
  let f (i k : ℕ) := (E i k).indicator (fun _ => (1 : ℝ))
  have hI (i k : ℕ) : Integrable (f i k) (mixedSamples μ n) :=
    (integrable_const _).indicator (hE i k)
  have hterm (i : ℕ) :
      (∫ row, ∑ k ∈ Finset.range (L-i), f i k row ∂mixedSamples μ n) =
      ∑ k ∈ Finset.range (L-i), (mixedSamples μ n).real (E i k) := by
    rw [integral_finset_sum _ (fun k _ => hI i k)]
    exact Finset.sum_congr rfl fun k _ => integral_indicator_one (hE i k)
  change (∫ row, ∑ i ∈ Finset.range L, ∑ k ∈ Finset.range (L-i), f i k row
    ∂mixedSamples μ n) ≤ _
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun k _ => hI i k))]
  simp_rw [hterm]
  exact hn c C H hc hH

end

end GW.LEANFULLB
