import GW.FG_GWC4.Inner
import GW.LEANH2.Oracle

/-! Fit-free Bernstein events for the weighted inner counts. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANPEEL

open GW.LEANG1 GW.LEANMIX GW.LEANBRK GW.FG_GWC4

noncomputable section

/-- An upper Bernstein event for an independent sum of nonnegative bounded marks.
The means can differ across rows. -/
theorem bounded_sum_exception {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    {c B x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hbound : ∀ i ω, X i ω ∈ Icc 0 c)
    (hmean : (∑ i ∈ s, ∫ ω, X i ω ∂P) ≤ B) :
    LEANG3.Except P (ENNReal.ofReal (Real.exp (-x)))
      (fun ω => ∑ i ∈ s, X i ω ≤ 2 * B + 3 * c * x) := by
  let m (i : ι) := ∫ ω, X i ω ∂P
  let Z (i : ι) (ω : Ω) := X i ω - m i
  have hXi (i : ι) : Integrable (X i) P :=
    (integrable_const c).mono' (hX i).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbound i ω).1]
        exact (hbound i ω).2)
  have hm (i : ι) : m i ∈ Icc 0 c := by
    refine ⟨integral_nonneg (fun ω => (hbound i ω).1), ?_⟩
    simpa using integral_mono (hXi i) (integrable_const c) (fun ω => (hbound i ω).2)
  have hZ (i : ι) : Measurable (Z i) := (hX i).sub_const _
  have hZi : iIndepFun Z P := hi.comp (fun i y => y - m i) (fun _ => measurable_id.sub_const _)
  have hZb (i : ι) (ω : Ω) : |Z i ω| ≤ c := by
    apply abs_le.mpr
    have h := hbound i ω
    have h' := hm i
    change -c ≤ X i ω - m i ∧ X i ω - m i ≤ c
    exact ⟨by linarith [h.1, h'.2], by linarith [h.2, h'.1]⟩
  have hZc (i : ι) : ∫ ω, Z i ω ∂P = 0 := by
    change ∫ ω, X i ω - m i ∂P = 0
    rw [integral_sub (hXi i) (integrable_const _)]
    simp [m]
  have hZv (i : ι) : (∫ ω, Z i ω ^ 2 ∂P) ≤ c * m i := by
    have hint : Integrable (fun ω => Z i ω ^ 2) P :=
      (integrable_const (c ^ 2)).mono' ((hZ i).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hZb i ω) 2)
    calc
      _ ≤ ∫ ω, (c - 2 * m i) * X i ω + m i ^ 2 ∂P := by
        apply integral_mono hint (((hXi i).const_mul _).add (integrable_const _))
        intro ω
        dsimp [Z]
        nlinarith only [mul_nonneg (hbound i ω).1 (sub_nonneg.mpr (hbound i ω).2)]
      _ = (c - 2 * m i) * m i + m i ^ 2 := by
        rw [integral_add ((hXi i).const_mul _) (integrable_const _), integral_const_mul]
        simp [m]
      _ ≤ c * m i := by nlinarith only [sq_nonneg (m i)]
  have hB : 0 ≤ B := (Finset.sum_nonneg fun i _ => (hm i).1).trans hmean
  let t := B + 3 * c * x
  have ht : 0 < t := by dsimp [t]; positivity
  let V := ∑ i ∈ s, c * m i
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg hc.le (hm i).1
  have hVB : V ≤ c * B := by
    dsimp [V]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hmean hc.le
  have hD : 0 < 2 * (2 * V + c * t) := by positivity
  have hexp : -t ^ 2 / (2 * (2 * V + c * t)) ≤ -x := by
    apply (div_le_iff₀ hD).2
    have h := mul_le_mul_of_nonneg_left hVB (show 0 ≤ 4 * x by positivity)
    dsimp [t]
    nlinarith only [h, sq_nonneg B, sq_nonneg (c*x)]
  have htail := GW.LEANEMP.bernstein_upper s hZ hZi hc ht (fun i => c * m i)
    (fun i _ => mul_nonneg hc.le (hm i).1) (fun i _ => ae_of_all _ (hZb i))
    (fun i _ => hZc i) (fun i _ => hZv i)
  change P.real {ω | t ≤ ∑ i ∈ s, Z i ω} ≤ Real.exp (-t ^ 2 / (2 * (2 * V + c * t))) at htail
  refine ⟨{ω | t ≤ ∑ i ∈ s, Z i ω},
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => hZ i), ?_, ?_⟩
  · intro ω hω
    have hgood : (∑ i ∈ s, Z i ω) < t := lt_of_not_ge hω
    simp only [Z, Finset.sum_sub_distrib] at hgood
    dsimp [t] at hgood
    linarith only [hgood, hmean]
  · rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (htail.trans (Real.exp_le_exp.mpr hexp))

/-- Simultaneous Bernstein bounds for finitely many parents, with one row
mark per parent. Independence is required across rows for each parent. -/
theorem finite_bounded_sum_exception {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype J]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) (X : J → ι → Ω → ℝ)
    (hX : ∀ j i, Measurable (X j i)) (hi : ∀ j, iIndepFun (X j) P)
    {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (B : J → ℝ)
    (hbound : ∀ j i ω, X j i ω ∈ Icc 0 c)
    (hmean : ∀ j, (∑ i ∈ s, ∫ ω, X j i ω ∂P) ≤ B j) :
    LEANG3.Except P (Fintype.card J * ENNReal.ofReal (Real.exp (-x)))
      (fun ω => ∀ j, ∑ i ∈ s, X j i ω ≤ 2 * B j + 3 * c * x) := by
  classical
  choose bad hbad hgood hprob using fun j =>
    bounded_sum_exception s (hX j) (hi j) hc hx (hbound j) (hmean j)
  refine ⟨⋃ j, bad j, MeasurableSet.iUnion hbad, ?_, ?_⟩
  · intro ω hω j
    exact hgood j ω (fun hj => hω (mem_iUnion.mpr ⟨j, hj⟩))
  · refine (measure_iUnion_fintype_le P bad).trans ?_
    calc ∑ j, P (bad j) ≤ ∑ _j : J, ENNReal.ofReal (Real.exp (-x)) :=
          Finset.sum_le_sum fun j _ => hprob j
      _ = _ := by simp

theorem innerCount_bernstein {J : Type*} [Fintype J]
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n K : ℕ)
    (upper : J → Bool) (I : J → Set ℝ) (V : J → ℕ → Set ℝ)
    (hI : ∀ j, MeasurableSet (I j)) (hV : ∀ j k, MeasurableSet (V j k))
    (hdisj : ∀ j, Pairwise fun k l => Disjoint (V j k) (V j l))
    {d x : ℝ} (hd : 0 < d) (hx : 0 < x) (c : J → ℝ)
    (hmass : ∀ j k, k < K →
      (observationLaw μ id).real (eligible (upper j) (I j) (V j k)) ≤ c j * (d * 2 ^ k) ^ 2) :
    LEANG3.Except (sampleLaw μ id n)
      (Fintype.card J * ENNReal.ofReal (Real.exp (-x)))
      (fun row => ∀ j, innerCount (upper j) (I j) (V j) d K row ≤
        2 * (n * c j * K) + 3 * (d ^ 2)⁻¹ * x) := by
  classical
  letI := sampleLaw_probability μ validCDF_id n
  let W (j : J) (o : Observation) :=
    ∑ k ∈ Finset.range K, ((d * 2 ^ k) ^ 2)⁻¹ *
      (eligible (upper j) (I j) (V j k)).indicator (fun _ => (1 : ℝ)) o
  have hW (j : J) : Measurable (W j) :=
    Finset.measurable_sum _ fun k _ =>
      (measurable_const.indicator (measurable_eligible _ (hI j) (hV j k))).const_mul _
  have hWb (j : J) (o : Observation) : W j o ∈ Icc 0 ((d ^ 2)⁻¹) := by
    refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
      (indicator_nonneg (fun _ _ => zero_le_one) _), ?_⟩
    by_cases h : ∃ k ∈ Finset.range K, o ∈ eligible (upper j) (I j) (V j k)
    · obtain ⟨k, hk, ho⟩ := h
      change (∑ l ∈ Finset.range K, _) ≤ _
      rw [Finset.sum_eq_single_of_mem k hk]
      · rw [indicator_of_mem ho, mul_one]
        apply (inv_le_inv₀ (by positivity) (by positivity)).2
        exact pow_le_pow_left₀ hd.le
          (le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))) 2
      · intro l _ hl
        have hn : o ∉ eligible (upper j) (I j) (V j l) :=
          fun hlo => Set.disjoint_left.mp (hdisj j hl) hlo.2.2 ho.2.2
        rw [indicator_of_not_mem hn, mul_zero]
    · change (∑ l ∈ Finset.range K, _) ≤ _
      rw [Finset.sum_eq_zero fun k hk => by
        rw [indicator_of_not_mem (fun ho => h ⟨k, hk, ho⟩), mul_zero]]
      positivity
  have hsum (j : J) (row : Sample n) :
      ∑ i, W j (row i) = innerCount (upper j) (I j) (V j) d K row := by
    simp only [W, innerCount, Finset.mul_sum]
    exact Finset.sum_comm
  have hWi (j : J) (i : Fin n) :
      Integrable (fun row : Sample n => W j (row i)) (sampleLaw μ id n) :=
    (integrable_const ((d ^ 2)⁻¹)).mono'
      ((hW j).comp (measurable_pi_apply i)).aestronglyMeasurable
      (ae_of_all _ fun row => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hWb j _).1]
        exact (hWb j _).2)
  have hmean (j : J) :
      (∑ i, ∫ row : Sample n, W j (row i) ∂sampleLaw μ id n) ≤ n * c j * K := by
    rw [← integral_finset_sum _ fun i _ => hWi j i]
    simp only [hsum]
    exact integral_innerCount_le μ n (upper j) (hI j) (V j) (hV j) hd K (hmass j)
  have hind (j : J) : iIndepFun (fun (i : Fin n) (row : Sample n) => W j (row i))
      (sampleLaw μ id n) :=
    (LEANH2.sampleLaw_independent μ n).comp (fun _ => W j) (fun _ => hW j)
  have h := finite_bounded_sum_exception Finset.univ
    (fun j (i : Fin n) (row : Sample n) => W j (row i))
    (fun j i => (hW j).comp (measurable_pi_apply i)) hind
    (show 0 < (d ^ 2)⁻¹ by positivity) hx (fun j => n * c j * K)
    (fun j i row => hWb j (row i)) hmean
  exact h.mono le_rfl fun row hg j => by simpa only [hsum] using hg j

/-- The rectangle event and all parents' weighted counts share one measurable
exception. The parent family is fixed before observing the sample. -/
theorem peeling_events {J : Type*} [Fintype J]
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {n : ℕ} (hn : 0 < n) (hlarge : 8 * M ≤ (n : ℝ) ^ 3) (K : ℕ)
    (upper : J → Bool) (I : J → Set ℝ) (V : J → ℕ → Set ℝ)
    (hI : ∀ j, MeasurableSet (I j)) (hV : ∀ j k, MeasurableSet (V j k))
    (hdisj : ∀ j, Pairwise fun k l => Disjoint (V j k) (V j l))
    {d x : ℝ} (hd : 0 < d) (hx : 0 < x) (c : J → ℝ)
    (hmass : ∀ j k, k < K →
      (observationLaw μ id).real (eligible (upper j) (I j) (V j k)) ≤ c j * (d * 2 ^ k) ^ 2) :
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal (12 / ((n : ℝ) + 1) ^ 4) +
        Fintype.card J * ENNReal.ofReal (Real.exp (-x)))
      (fun row => EligibleCounts (observationLaw μ id) row (20 * Real.log ((n : ℝ) + 1)) ∧
        ∀ j, innerCount (upper j) (I j) (V j) d K row ≤
          2 * (n * c j * K) + 3 * (d ^ 2)⁻¹ * x) :=
  (eligibleCounts_exception μ hj hμ hM₀ hM hn hlarge).union
    (innerCount_bernstein μ n K upper I V hI hV hdisj hd hx c hmass)

end

#print axioms peeling_events
#print axioms innerCount_bernstein
#print axioms bounded_sum_exception
#print axioms finite_bounded_sum_exception

end GW.LEANPEEL
