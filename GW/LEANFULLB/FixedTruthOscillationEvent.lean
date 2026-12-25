import GW.LEANFULLB.FixedTruthCellOscillation

/-! Removing the conditioning in the cell oscillation argument. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design)
open LEANFULLA (cellLaw)
open LEANG3 (Except)
open private recordValue from GW.LEANFULLB.FixedTruthCellOscillation

noncomputable section

def precedingCell (y : ℝ) (n j : ℕ) : Set ℝ :=
  Ioc (precedingEndpoint y n j) (precedingEndpoint y n (j-1))

private def precedingOscillationBad (y : ℝ) (n : ℕ) (t : ℝ) :
    Set (Rows (ℝ ⊕ Unit) n × Rows ℝ n) :=
  {p | ∃ j ≤ precedingCellCount n, 0 < j ∧
    ∃ T : Set ℝ, IsLowerSet T ∧
      t ≤ |∑ i ∈ fixedTruthRecordIndices p.1 (precedingCell y n j ∩ T), p.2 i|}

private theorem measurableSet_prefix_at_record {n : ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    (j : Fin n) (t : ℝ) : MeasurableSet {p : Rows (ℝ ⊕ Unit) n × Rows ℝ n |
      t ≤ |∑ i ∈ fixedTruthRecordIndices p.1 (S ∩ Iic (recordValue (p.1 j))), p.2 i|} := by
  classical
  have hvalue : Measurable recordValue := measurable_id.sumElim measurable_const
  have hm (i : Fin n) : Measurable (fun p : Rows (ℝ ⊕ Unit) n × Rows ℝ n => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hs (i : Fin n) : MeasurableSet {p : Rows (ℝ ⊕ Unit) n × Rows ℝ n |
      p.1 i ∈ Sum.inl '' (S ∩ Iic (recordValue (p.1 j)))} := by
    have he : {p : Rows (ℝ ⊕ Unit) n × Rows ℝ n |
        p.1 i ∈ Sum.inl '' (S ∩ Iic (recordValue (p.1 j)))} =
        {p | p.1 i ∈ Sum.inl '' S} ∩ {p | recordValue (p.1 i) ≤ recordValue (p.1 j)} := by
      ext p
      constructor
      · rintro ⟨x, hx, he⟩
        refine ⟨⟨x, hx.1, he⟩, ?_⟩
        change recordValue (p.1 i) ≤ recordValue (p.1 j)
        rw [← he]
        exact hx.2
      · rintro ⟨⟨x, hx, he⟩, hp⟩
        refine ⟨x, ⟨hx, ?_⟩, he⟩
        change recordValue (p.1 i) ≤ recordValue (p.1 j) at hp
        rwa [← he] at hp
    rw [he]
    exact (hm i (measurableSet_inl_image.mpr hS)).inter
      (measurableSet_le (hvalue.comp (hm i)) (hvalue.comp (hm j)))
  apply measurableSet_le measurable_const
  apply Measurable.abs
  simp only [fixedTruthRecordIndices, Finset.sum_filter]
  exact Finset.measurable_sum _ (fun i _ =>
    (((measurable_pi_apply i).comp measurable_snd).indicator (hs i)))

private theorem measurableSet_precedingOscillationBad (y : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    MeasurableSet (precedingOscillationBad y n t) := by
  have he : precedingOscillationBad y n t =
      ⋃ j : ℕ, ⋃ _ : j ≤ precedingCellCount n, ⋃ _ : 0 < j,
        ⋃ k : Fin n, {p | t ≤ |∑ i ∈ fixedTruthRecordIndices p.1
          (precedingCell y n j ∩ Iic (recordValue (p.1 k))), p.2 i|} := by
    ext p
    simp only [precedingOscillationBad, mem_setOf_eq, mem_iUnion, exists_prop]
    apply exists_congr
    intro j
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    have h := Set.ext_iff.mp (fixed_truth_cell_prefix_event p.1 (precedingCell y n j) ht) p.2
    simpa only [mem_setOf_eq, mem_iUnion] using h
  rw [he]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun k =>
      measurableSet_prefix_at_record (S := precedingCell y n j) measurableSet_Ioc k t

private theorem eventual_preceding_cell_count_le :
    ∀ᶠ n : ℕ in atTop, precedingCellCount n ≤ n := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hnat.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 1] with n hn hlog
  have hn₀ := zero_lt_one.trans hn
  change 1 ≤ Real.log (n : ℝ) at hlog
  have hw : 0 < precedingCellWidth n := by
    unfold precedingCellWidth
    exact mul_pos (Real.rpow_pos_of_pos hn₀ _) (sq_pos_of_pos (Real.log_pos hn))
  have hw₁ : precedingWindowWidth n ≤ 1 := by
    unfold precedingWindowWidth
    rw [Real.rpow_neg hn₀.le, inv_le_one₀ (Real.rpow_pos_of_pos hn₀ _)]
    exact Real.one_le_rpow hn.le (by norm_num)
  have hnc : 1 ≤ (n : ℝ)*precedingCellWidth n := by
    have hp : (n : ℝ)*(n : ℝ)^(-(2/3) : ℝ) = (n : ℝ)^(1/3 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn₀]
      norm_num
    unfold precedingCellWidth
    rw [← mul_assoc, hp]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn.le (by norm_num))
      (by nlinarith only [hlog, sq_nonneg (Real.log n-1)])
  suffices (precedingCellCount n : ℝ) ≤ (n : ℝ) by exact_mod_cast this
  exact (Nat.floor_le (div_nonneg (by unfold precedingWindowWidth; positivity) hw.le)).trans
    ((div_le_iff₀ hw).mpr (by simpa only [mul_comm] using hw₁.trans hnc))

private theorem eventual_fixed_truth_oscillation_tail {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2*(n : ℝ)^2 * Real.exp (-c * Real.log n ^ 2) ≤ ε := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hnat.eventually_gt_atTop 1, hnat.eventually_ge_atTop (2/ε),
    (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop (3/c)] with n hn hnε hlog
  have hn₀ := zero_lt_one.trans hn
  have hL : 0 ≤ Real.log n := (Real.log_pos hn).le
  have h3 : 3 ≤ c*Real.log n := by
    simpa [mul_comm] using (div_le_iff₀ hc).mp hlog
  have hexp : Real.exp (-c * Real.log n ^ 2) ≤ (n : ℝ)⁻¹^3 := calc
    _ ≤ Real.exp (-(3*Real.log n)) := Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right h3 hL])
    _ = _ := by
      rw [Real.exp_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl,
        Real.exp_nat_mul, Real.exp_log hn₀, inv_pow]
  calc
    _ ≤ 2*(n : ℝ)^2*((n : ℝ)⁻¹^3) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2/(n : ℝ) := by field_simp [hn₀.ne']; ring
    _ ≤ ε := (div_le_iff₀ hn₀).mpr (by
      have h := (div_le_iff₀ hε).mp hnε
      simpa [mul_comm] using h)

private theorem fixed_truth_oscillation_of_cells {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {n : ℕ} {W : Set ℝ} {D y t p : ℝ} (record : Rows (ℝ ⊕ Unit) n)
    (hle : precedingCellCount n ≤ n) (hp : 0 ≤ p)
    (hone : ∀ j ≤ precedingCellCount n, 0 < j →
      (fixedTruthSampleScoreKernel μ n W D record).real
        {score | ∃ T : Set ℝ, IsLowerSet T ∧
          t ≤ |∑ i ∈ fixedTruthRecordIndices record (precedingCell y n j ∩ T), score i|} ≤ p) :
    (fixedTruthSampleScoreKernel μ n W D record).real
      (Prod.mk record ⁻¹' precedingOscillationBad y n t) ≤ (n : ℝ)*p := by
  let P := fixedTruthSampleScoreKernel μ n W D record
  let cells := Finset.Icc 1 (precedingCellCount n)
  let bad j : Set (Rows ℝ n) := {score | ∃ T : Set ℝ, IsLowerSet T ∧
    t ≤ |∑ i ∈ fixedTruthRecordIndices record (precedingCell y n j ∩ T), score i|}
  have he : Prod.mk record ⁻¹' precedingOscillationBad y n t = ⋃ j ∈ cells, bad j := by
    ext score
    simp only [precedingOscillationBad, mem_preimage, mem_setOf_eq, mem_iUnion, cells,
      Finset.mem_Icc, bad, exists_prop, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero]
    apply exists_congr
    intro j
    tauto
  rw [he]
  refine (measureReal_biUnion_finset_le cells bad).trans ?_
  calc
    _ ≤ ∑ _ ∈ cells, p := Finset.sum_le_sum fun j hj =>
      hone j (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hj).1
    _ = (precedingCellCount n : ℝ)*p := by simp [cells, Nat.card_Icc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hp

/-- With probability tending to one every cell prefix, including a
strict prefix at any cutoff, has absolute recorded score below the
paper's threshold. The sample is drawn under the original marked law. -/
theorem eventual_fixed_truth_cell_oscillation {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y+s₁ y) (hzero : J (y,y) = 0) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let W := Ioc (y-precedingWindowWidth n) y
      let D := precedingGapCutoff n
      Except (mixedSamples μ n) (ENNReal.ofReal ε) (fun row =>
        ∀ j ≤ precedingCellCount n, 0 < j → ∀ T : Set ℝ, IsLowerSet T →
          |∑ i ∈ fixedTruthRecordIndices (fixedTruthRecord W ∘ row)
            (precedingCell y n j ∩ T), fixedTruthRecordedScore W D (row i)| <
              2*precedingOscillationLevel n) := by
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, LEANFULLA.withDensity_eq_occupied,
      LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
  obtain ⟨η,hη,M,hM,V,hV,_,_,hinputs⟩ :=
    eventual_fixed_truth_conditional_prefix_inputs hμ hy htail hzero
  obtain ⟨c,hc,C,hC,hcounts⟩ := eventual_fixed_truth_record_count_event hμ hy htail
  obtain ⟨k,hk,hscales⟩ := eventual_fixed_truth_oscillation_scales (M := M) hη hV hC
  intro ε hε
  filter_upwards [hinputs, hcounts (ε/2) (half_pos hε), hscales,
    eventual_preceding_cell_count_le, eventual_fixed_truth_oscillation_tail hk (half_pos hε)]
    with n hinputs hcounts hs hn htail'
  letI : Fact ((∑' j, μ j univ) = 1) := ⟨hμ.1⟩
  let W := Ioc (y-precedingWindowWidth n) y
  let D := precedingGapCutoff n
  let R : Rows Cell n → Rows (ℝ ⊕ Unit) n := fun row i => fixedTruthRecord W (row i)
  let Z : Rows Cell n → Rows ℝ n := fun row i => fixedTruthRecordedScore W D (row i)
  let Q := fixedTruthSampleRecordLaw μ n W
  let κ := fixedTruthSampleScoreKernel μ n W D
  have hW : MeasurableSet W := measurableSet_Ioc
  have hR : Measurable R := measurable_pi_lambda _ fun i =>
    (measurable_fixedTruthRecord hW).comp (measurable_pi_apply i)
  have hZ : Measurable Z := measurable_pi_lambda _ fun i =>
    (measurable_fixedTruthRecordedScore hW D).comp (measurable_pi_apply i)
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_map hR.aemeasurable
  let t := precedingOscillationLevel n
  let B := (η⁻¹+1)*(n : ℝ)^(1/6 : ℝ)
  let N := C*((n : ℝ)*precedingCellWidth n)
  let δ := (n : ℝ) * (2*Real.exp (-k*Real.log n^2))
  let bad := precedingOscillationBad y n (2*t) ∩
    Prod.fst ⁻¹' {record | fixedTruthRecordCountEvent y n c C record}
  have hbad : MeasurableSet bad :=
    (measurableSet_precedingOscillationBad y n (show 0 < 2*t from mul_pos two_pos hs.1)).inter
      (measurable_fst (measurableSet_fixedTruthRecordCountEvent y n c C))
  have hcond : ∀ᵐ record ∂Q, κ record (Prod.mk record ⁻¹' bad) ≤ ENNReal.ofReal ((n : ℝ)*δ) := by
    filter_upwards [hinputs] with record hrecord
    by_cases hcnt : fixedTruthRecordCountEvent y n c C record
    · have sub : Prod.mk record ⁻¹' bad ⊆ Prod.mk record ⁻¹' precedingOscillationBad y n (2*t) :=
        preimage_mono inter_subset_left
      refine (measure_mono sub).trans ?_
      rw [← ofReal_measureReal (μ := κ record)]
      apply ENNReal.ofReal_le_ofReal
      refine fixed_truth_oscillation_of_cells record hn (by dsimp [δ]; positivity) ?_
      intro j hj hj₀
      have hsub' : {score : Rows ℝ n | ∃ T : Set ℝ, IsLowerSet T ∧
          2*t ≤ |∑ i ∈ fixedTruthRecordIndices record (precedingCell y n j ∩ T), score i|} ⊆
          {score | ∃ T : Set ℝ, IsLowerSet T ∧
          (M*cubeRate n)*N+t ≤ |∑ i ∈ fixedTruthRecordIndices record
            (precedingCell y n j ∩ T), score i|} := by
        rintro score ⟨T,hT,h⟩
        exact ⟨T,hT,hs.2.2.2.1.trans h⟩
      refine (measureReal_mono hsub').trans ?_
      have hb := fixed_truth_conditional_cell_oscillation (μ := μ) (W := W) (D := D)
        (S := precedingCell y n j) record hs.2.1
        (mul_nonneg hM.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        hV.le hs.1 (hcnt.1 j hj hj₀) (fun i hi => by
          obtain ⟨x, _, hx⟩ := hi
          obtain ⟨hb, hI, hm, hI₂, hv, _⟩ := hrecord i ⟨x, hx⟩
          exact ⟨hb.mono (fun _ hz => hz.trans hs.2.2.1), hI, hm, hI₂, hv⟩)
      simpa only [δ, hs.2.2.2.2] using hb
    · have hempty : Prod.mk record ⁻¹' bad = ∅ := by
        ext score
        simp [bad, hcnt]
      simp [hempty]
  have hprob : (mixedSamples μ n) ((fun row => (R row, Z row)) ⁻¹' bad) ≤
      ENNReal.ofReal (ε/2) := by
    rw [← Measure.map_apply (hR.prodMk hZ) hbad,
      ← fixed_truth_sample_score_kernel_disintegrates hμ hW n D, Measure.compProd_apply hbad]
    refine (lintegral_mono_ae hcond).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    apply ENNReal.ofReal_le_ofReal
    convert htail' using 1
    dsimp [δ]
    ring
  have hno : Except (mixedSamples μ n) (ENNReal.ofReal (ε/2))
      (fun row => (R row, Z row) ∉ bad) :=
    ⟨_, (hR.prodMk hZ) hbad, fun _ h => h, hprob⟩
  refine (hcounts.union hno).mono ?_ ?_
  · rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  · intro row hr j hj hj₀ T hT
    apply lt_of_not_ge
    intro hfail
    exact hr.2 ⟨⟨j,hj,hj₀,T,hT,hfail⟩, hr.1⟩

/-- The recorded score through the cutoff includes a score at the
cutoff. The strict version is `fixedTruthRecordedPrefixLeft`. -/
def fixedTruthRecordedPrefix {n : ℕ} (row : Rows Cell n) (W : Set ℝ) (D x : ℝ) : ℝ :=
  ∑ i, fixedTruthRecordedPart W D (Iic x) (row i)

private theorem recorded_part_sub {W A B : Set ℝ} {D : ℝ} {row : Cell} (hAB : A ⊆ B) :
    fixedTruthRecordedPart W D B row - fixedTruthRecordedPart W D A row =
      fixedTruthRecordedPart W D (B \ A) row := by
  classical
  unfold fixedTruthRecordedPart
  cases h : fixedTruthRecord W row with
  | inr u => simp [Set.indicator_apply]
  | inl x =>
    by_cases ha : x ∈ A
    · simp [Set.indicator_apply, ha, hAB ha]
    · by_cases hb : x ∈ B <;> simp [Set.indicator_apply, ha, hb]

private theorem recorded_score_sum_indices {n : ℕ} (row : Rows Cell n)
    (W S : Set ℝ) (D : ℝ) :
    (∑ i ∈ fixedTruthRecordIndices (fixedTruthRecord W ∘ row) S,
      fixedTruthRecordedScore W D (row i)) = ∑ i, fixedTruthRecordedPart W D S (row i) := by
  classical
  simp only [fixedTruthRecordIndices, Finset.sum_filter, Function.comp_apply,
    fixedTruthRecordedPart, Set.indicator_apply]

private theorem recorded_prefix_diff {n : ℕ} (row : Rows Cell n)
    (W : Set ℝ) (D y : ℝ) {j : ℕ} {x : ℝ} (hx : x ∈ precedingCell y n j) :
    (fixedTruthRecordedPrefix row W D x -
        fixedTruthRecordedPrefix row W D (precedingEndpoint y n j) =
      ∑ i ∈ fixedTruthRecordIndices (fixedTruthRecord W ∘ row) (precedingCell y n j ∩ Iic x),
        fixedTruthRecordedScore W D (row i)) ∧
    (fixedTruthRecordedPrefixLeft row W D x -
        fixedTruthRecordedPrefix row W D (precedingEndpoint y n j) =
      ∑ i ∈ fixedTruthRecordIndices (fixedTruthRecord W ∘ row) (precedingCell y n j ∩ Iio x),
        fixedTruthRecordedScore W D (row i)) := by
  have hx' : precedingEndpoint y n j < x ∧ x ≤ precedingEndpoint y n (j-1) := hx
  have hclosed : Iic x \ Iic (precedingEndpoint y n j) = precedingCell y n j ∩ Iic x := by
    ext z
    simp only [mem_diff, mem_Iic, not_le, mem_inter_iff, precedingCell, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2, h.1.trans hx'.2⟩, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩
  have hopen : Iio x \ Iic (precedingEndpoint y n j) = precedingCell y n j ∩ Iio x := by
    ext z
    simp only [mem_diff, mem_Iio, mem_Iic, not_le, mem_inter_iff, precedingCell, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2, h.1.le.trans hx'.2⟩, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩
  constructor
  · unfold fixedTruthRecordedPrefix
    rw [← Finset.sum_sub_distrib, recorded_score_sum_indices, ← hclosed]
    exact Finset.sum_congr rfl (fun i _ => recorded_part_sub (Iic_subset_Iic.mpr hx'.1.le))
  · unfold fixedTruthRecordedPrefixLeft fixedTruthRecordedPrefix
    rw [← Finset.sum_sub_distrib, recorded_score_sum_indices, ← hopen]
    exact Finset.sum_congr rfl (fun i _ => recorded_part_sub (fun _ hz => hz.trans_lt hx'.1))

/-- The right-continuous prefix and its left limit both stay within
the stated distance of the score through the cell's left endpoint. -/
theorem eventual_fixed_truth_recorded_prefix_oscillation {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y+s₁ y) (hzero : J (y,y) = 0) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let W := Ioc (y-precedingWindowWidth n) y
      let D := precedingGapCutoff n
      Except (mixedSamples μ n) (ENNReal.ofReal ε) (fun row =>
        ∀ j ≤ precedingCellCount n, 0 < j → ∀ x ∈ precedingCell y n j,
          |fixedTruthRecordedPrefix row W D x -
              fixedTruthRecordedPrefix row W D (precedingEndpoint y n j)| <
                2*precedingOscillationLevel n ∧
          |fixedTruthRecordedPrefixLeft row W D x -
              fixedTruthRecordedPrefix row W D (precedingEndpoint y n j)| <
                2*precedingOscillationLevel n) := by
  intro ε hε
  filter_upwards [eventual_fixed_truth_cell_oscillation hμ hy htail hzero ε hε] with n h
  refine h.mono le_rfl (fun row hr j hj hj₀ x hx => ?_)
  obtain ⟨hclosed, hopen⟩ :=
    recorded_prefix_diff row (Ioc (y-precedingWindowWidth n) y) (precedingGapCutoff n) y hx
  constructor
  · rw [hclosed]
    exact hr j hj hj₀ (Iic x) (isLowerSet_Iic _)
  · rw [hopen]
    exact hr j hj hj₀ (Iio x) (isLowerSet_Iio _)

#print axioms eventual_fixed_truth_cell_oscillation
#print axioms eventual_fixed_truth_recorded_prefix_oscillation

end
end GW.LEANFULLB
