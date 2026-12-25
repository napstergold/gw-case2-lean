import GW.LEANFULLB.FixedTruthConditionalMean
import GW.LEANFULLB.FixedTruthConditionalSignLower
import GW.LEANFULLB.FixedTruthConditionalSample
import GW.LEANFULLB.FixedTruthRecordCounts
import GW.LEANEMP.Bernstein

/-! The conditional score estimates of S15.4 on the sample record law,
and the Bernstein bound for each prefix of a cell. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design)
open LEANFULLA (cellLaw)

noncomputable section

private theorem ae_real_records {P : Measure (ℝ ⊕ Unit)} {Q : Measure ℝ}
    (hP : P.restrict (range Sum.inl) = Q.map Sum.inl) {p : (ℝ ⊕ Unit) → Prop}
    (h : ∀ᵐ x ∂Q, p (.inl x)) :
    ∀ᵐ x ∂P, x ∈ range Sum.inl → p x := by
  have he : MeasurableEmbedding (Sum.inl : ℝ → ℝ ⊕ Unit) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ hs => measurableSet_inl_image.mpr hs⟩
  exact (ae_restrict_iff' he.measurableSet_range).mp (hP ▸ (he.ae_map_iff.mpr h))

def fixedTruthSampleRecordLaw (μ : Design) (n : ℕ) (W : Set ℝ) :
    Measure (Rows (ℝ ⊕ Unit) n) :=
  (mixedSamples μ n).map (fun row i => fixedTruthRecord W (row i))

/-- Every coordinate of the sample record has the one-record marginal. -/
theorem fixed_truth_sample_record_marginal (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) {W : Set ℝ} (hW : MeasurableSet W) (i : Fin n) :
    (fixedTruthSampleRecordLaw μ n W).map (fun record => record i) =
      (cellLaw μ).map (fixedTruthRecord W) := by
  have hsample : mixedSamples μ n = Measure.pi (fun _ : Fin n => cellLaw μ) := by
    unfold mixedSamples cellLaw
    simp only [LEANFULLA.withDensity_eq_occupied]
  have hm := measurable_fixedTruthRecord hW
  have hm' : Measurable (fun row : Rows Cell n => fun j => fixedTruthRecord W (row j)) :=
    measurable_pi_lambda _ fun j => hm.comp (measurable_pi_apply j)
  unfold fixedTruthSampleRecordLaw
  rw [hsample, Measure.map_map (measurable_pi_apply i) hm']
  change (Measure.pi (fun _ : Fin n => cellLaw μ)).map
      (fixedTruthRecord W ∘ fun row => row i) = _
  rw [← Measure.map_map hm (measurable_pi_apply i), GW.BT3L_GAUSS.map_eval_pi]

/-- The moment, support and concentration bounds can all be imposed on
the same full-measure set of sample records. -/
theorem eventual_fixed_truth_conditional_prefix_inputs {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y+s₁ y) (hzero : J (y,y) = 0) :
    letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
      rw [cellLaw, LEANFULLA.withDensity_eq_occupied,
        LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
    ∃ η > 0, ∃ M > 0, ∃ V > 0, ∃ π : ℝ≥0∞, 0 < π ∧ ∀ᶠ n : ℕ in atTop,
      let W := Ioc (y-precedingWindowWidth n) y
      let D := precedingGapCutoff n
      ∀ᵐ record ∂fixedTruthSampleRecordLaw μ n W, ∀ i : Fin n,
        record i ∈ range Sum.inl →
        let P := fixedTruthScoreKernel μ W D (record i)
        (∀ᵐ z ∂P, |z| ≤ max η⁻¹ D⁻¹) ∧
        Integrable (fun z => z) P ∧ |∫ z, z ∂P| ≤ M*cubeRate n ∧
        Integrable (fun z => z^2) P ∧ (∫ z, z^2 ∂P) ≤ V ∧
        ∀ a : ℝ, P (Icc a (a+1)) + π ≤ 1 := by
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, LEANFULLA.withDensity_eq_occupied,
      LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
  let η := min (y/2) (1-y)
  have hη : 0 < η := lt_min (half_pos hy.1) (sub_pos.mpr hy.2)
  obtain ⟨M, hM, hmean⟩ := eventual_fixed_truth_conditional_mean hμ hy htail hzero
  obtain ⟨V, hV, hsecond⟩ := eventual_fixed_truth_conditional_second_moment hμ hy htail hzero
  obtain ⟨π, hπ, hsign⟩ := eventual_fixed_truth_conditional_sign_lower hμ hy htail
  have hw : Tendsto precedingWindowWidth atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11/18)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨η, hη, M, hM, V, hV, π, hπ, ?_⟩
  filter_upwards [hmean, hsecond, hsign, hw.eventually_le_const (half_pos hy.1),
    eventually_ge_atTop (1 : ℕ)] with n hmean hsecond hsign hw hn
  let W := Ioc (y-precedingWindowWidth n) y
  let D := precedingGapCutoff n
  have hmW : MeasurableSet W := measurableSet_Ioc
  have hW : W ⊆ Icc η (1-η) := by
    intro x hx
    have hηl : η ≤ y/2 := min_le_left _ _
    have hηr : η ≤ 1-y := min_le_right _ _
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hD : 0 < D := Real.rpow_pos_of_pos (by exact_mod_cast (zero_lt_one.trans_le hn)) _
  have hcap := fixed_truth_score_kernel_support μ hD hη hmW hW
  have hdata := fixed_truth_record_law_real hμ hmW D
  have hone := ae_real_records hdata (p := fun x =>
    let P := fixedTruthScoreKernel μ W D x
    Integrable (fun z => z) P ∧ |∫ z, z ∂P| ≤ M*cubeRate n ∧
    Integrable (fun z => z^2) P ∧ (∫ z, z^2 ∂P) ≤ V ∧
    ∀ a : ℝ, P (Icc a (a+1)) + π ≤ 1) (by
      filter_upwards [hmean, hsecond, hsign] with x hmean hsecond hsign
      exact ⟨hmean.1, hmean.2, hsecond.1, hsecond.2,
        fixed_truth_unit_interval_of_sign_lower _ hsign⟩)
  have hall := hcap.and hone
  have hcoord (i : Fin n) := (ae_of_ae_map (f := fun record : Rows (ℝ ⊕ Unit) n => record i)
      (measurable_pi_apply i).aemeasurable) <| by
        rw [fixed_truth_sample_record_marginal μ n hmW i]
        exact hall
  filter_upwards [ae_all_iff.mpr hcoord] with record hr i hi
  exact ⟨(hr i).1.mono (fun _ h => h.1), (hr i).2 hi⟩

/-- A finite subset of records within the cell has the same count bound
as the whole cell. In particular, this applies to any prefix. -/
theorem fixed_truth_conditional_prefix_card {n : ℕ} (record : Rows (ℝ ⊕ Unit) n)
    {S : Set ℝ} {s : Finset (Fin n)} (hs : ∀ i ∈ s, record i ∈ Sum.inl '' S) :
    (s.card : ℝ) ≤ fixedTruthRecordCount record S := by
  classical
  calc
    (s.card : ℝ) =
        ∑ i ∈ s, (Sum.inl '' S).indicator (fun _ => (1 : ℝ)) (record i) := by
      rw [Finset.sum_congr rfl (fun i hi => indicator_of_mem (hs i hi) _)]
      simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun _ _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem independent_prefix_bernstein {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι)
    {Y : ι → Ω → ℝ} (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    {B M V N t : ℝ} (hB : 0 < B) (hM : 0 ≤ M) (hV : 0 ≤ V) (ht : 0 < t)
    (hN : (s.card : ℝ) ≤ N)
    (hcap : ∀ i ∈ s, ∀ᵐ ω ∂P, |Y i ω| ≤ B)
    (hfirst : ∀ i ∈ s, Integrable (Y i) P ∧ |∫ ω, Y i ω ∂P| ≤ M)
    (hsecond : ∀ i ∈ s, Integrable (fun ω => Y i ω ^ 2) P ∧
      (∫ ω, Y i ω ^ 2 ∂P) ≤ V) :
    P.real {ω | M*N+t ≤ |∑ i ∈ s, Y i ω|} ≤
      2 * Real.exp (-t^2 / (2 * (2*(N*V) + (2*B)*t))) := by
  let m i := ∫ ω, Y i ω ∂P
  let X i ω := Y i ω - m i
  have hcenter (i) (his : i ∈ s) : (∫ ω, X i ω ∂P) = 0 := by
    change (∫ ω, Y i ω - m i ∂P) = 0
    rw [integral_sub (hfirst i his).1 (integrable_const _)]
    simp [m]
  have hbound (i) (his : i ∈ s) : ∀ᵐ ω ∂P, |X i ω| ≤ 2*B := by
    have hmB : |m i| ≤ B := calc
      _ ≤ ∫ ω, |Y i ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω, B ∂P := integral_mono_ae (hfirst i his).1.abs (integrable_const B) (hcap i his)
      _ = B := by simp
    filter_upwards [hcap i his] with ω hω
    exact (abs_sub _ _).trans (by linarith)
  have hvar (i) (his : i ∈ s) : (∫ ω, X i ω ^ 2 ∂P) ≤ V := by
    have hlinear := (hfirst i his).1.const_mul (2*m i)
    have hsq₀ := (hsecond i his).1
    have heq (ω) : X i ω ^ 2 = (Y i ω ^ 2 - (2*m i)*Y i ω) + (m i)^2 := by
      dsimp only [X]
      ring
    simp_rw [heq]
    have hdiff : Integrable (fun ω => Y i ω ^ 2 - (2*m i)*Y i ω) P := hsq₀.sub hlinear
    rw [integral_add hdiff (integrable_const ((m i)^2)), integral_sub hsq₀ hlinear,
      integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul]
    change (∫ ω, Y i ω ^ 2 ∂P) - (2*m i)*m i + (m i)^2 ≤ V
    nlinarith only [(hsecond i his).2, sq_nonneg (m i)]
  have hmeans : |∑ i ∈ s, m i| ≤ M*N := calc
    _ ≤ ∑ i ∈ s, |m i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ s, M := Finset.sum_le_sum (fun i his => (hfirst i his).2)
    _ = M*(s.card : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hN hM
  have hsub : {ω | M*N+t ≤ |∑ i ∈ s, Y i ω|} ⊆ {ω | t ≤ |∑ i ∈ s, X i ω|} := by
    intro ω hω
    change M*N+t ≤ |∑ i ∈ s, Y i ω| at hω
    change t ≤ |∑ i ∈ s, (Y i ω - m i)|
    rw [Finset.sum_sub_distrib]
    exact (by linarith [abs_sub_abs_le_abs_sub (∑ i ∈ s, Y i ω) (∑ i ∈ s, m i)])
  have hbern := GW.LEANEMP.bernstein s (fun i => (hm i).sub_const (m i))
    (hi.comp (fun i z => z - m i) (fun _ => measurable_id.sub_const _))
    (show 0 < 2*B by positivity) ht (fun _ => V) (fun _ _ => hV) hbound hcenter hvar
  have hsum : (∑ _ ∈ s, V) = (s.card : ℝ)*V := by simp
  have hden : 0 < 2 * (2 * ((s.card : ℝ)*V) + (2*B)*t) := by positivity
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := hbern
    _ ≤ _ := by
      rw [hsum]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t) hden (by
        have hNV := mul_le_mul_of_nonneg_right hN hV
        linarith))

/-- Under the conditional product law a subset of a cell with at most
`N` records has total mean at most `M*N` and total variance at most
`V*N`. The same inequality applies to every ordered prefix, including
prefixes defined by strict coordinate comparisons. -/
theorem fixed_truth_conditional_prefix_bernstein {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {n : ℕ} {W S : Set ℝ} {D : ℝ} (record : Rows (ℝ ⊕ Unit) n)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, record i ∈ Sum.inl '' S)
    {B M V N t : ℝ} (hB : 0 < B) (hM : 0 ≤ M) (hV : 0 ≤ V) (ht : 0 < t)
    (hN : fixedTruthRecordCount record S ≤ N)
    (hrow : ∀ i ∈ s,
      let P := fixedTruthScoreKernel μ W D (record i)
      (∀ᵐ z ∂P, |z| ≤ B) ∧
      Integrable (fun z => z) P ∧ |∫ z, z ∂P| ≤ M ∧
      Integrable (fun z => z^2) P ∧ (∫ z, z^2 ∂P) ≤ V) :
    (fixedTruthSampleScoreKernel μ n W D record).real
      {score | M*N+t ≤ |∑ i ∈ s, score i|} ≤
      2 * Real.exp (-t^2 / (2 * (2*(N*V) + (2*B)*t))) := by
  let P := fixedTruthSampleScoreKernel μ n W D record
  have hm (i : Fin n) : Measurable (fun score : Rows ℝ n => score i) := measurable_pi_apply i
  have hmap i : P.map (fun score => score i) = fixedTruthScoreKernel μ W D (record i) :=
    fixed_truth_conditional_score_marginal μ n W D record i
  refine independent_prefix_bernstein s hm
    (fixed_truth_conditional_scores_independent μ n W D record) hB hM hV ht
    ((fixed_truth_conditional_prefix_card record hs).trans hN) ?_ ?_ ?_
  · intro i his
    exact ae_of_ae_map (hm i).aemeasurable (hmap i ▸ (hrow i his).1)
  · intro i his
    obtain ⟨_, hI, hμ, _, _⟩ := hrow i his
    have hIm : Integrable id (P.map (fun score => score i)) := by rwa [hmap i]
    refine ⟨hIm.comp_aemeasurable (hm i).aemeasurable, ?_⟩
    change |∫ score, score i ∂P| ≤ M
    have he := integral_map (μ := P) (hm i).aemeasurable
      (f := fun z : ℝ => z) measurable_id.aestronglyMeasurable
    rw [← he, hmap i]
    exact hμ
  · intro i his
    obtain ⟨_, _, _, hI, hσ⟩ := hrow i his
    have hz : Measurable (fun z : ℝ => z^2) := measurable_id.pow_const 2
    have hIm : Integrable (fun z => z^2) (P.map (fun score => score i)) := by rwa [hmap i]
    refine ⟨hIm.comp_aemeasurable (hm i).aemeasurable, ?_⟩
    rw [← integral_map (hm i).aemeasurable hz.aestronglyMeasurable, hmap i]
    exact hσ

#print axioms fixed_truth_sample_record_marginal
#print axioms eventual_fixed_truth_conditional_prefix_inputs
#print axioms fixed_truth_conditional_prefix_card
#print axioms fixed_truth_conditional_prefix_bernstein

end
end GW.LEANFULLB
