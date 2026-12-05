import GW.FG_GWC4.Bands

/-!
# The inner bands: no centering

Between the separation radius `b` and the radius `d_in` where the centered
estimate becomes effective there are `O(log L)` dyadic bands.  On them the
additive Bernstein term of any rectangle bound is too large, so they are not
centered at all (RESULT.md, Theorem A (a) and Remark 6.3):

* `abs_jump_le_of_gap` — the pointwise bound of the score difference
  (Lemma 0): `|ψ| ≤ m / g²`;
* `abs_sum_cellScore_le`, `inner_abs_le` — pathwise, for every fit in the
  sup-ball, every level and every sub-slab: the uncentered signed sums over
  the inner dyadic bands are at most `(64/49) m` times one fit-free weighted
  count `innerCount` of the parent;
* `integral_rowCount`, `integral_innerCount_le` — the mean of that count
  under the sample law is at most `n c K` (`K` bands, cell masses
  `≤ c (d 2^k)²`);
* `except_lt_of_integral_le`, `innerCount_exception` — Markov:
  `innerCount < t` outside an event of probability at most `n c K / t`.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.FG_GWC4

open GW.LEANG1 GW.LEANMIX GW.LEANBRK GW.LEANH1
open GW.LEANEMP (centeredCount)

noncomputable section

/-- The score difference of one partner, bounded through the two gaps. -/
theorem abs_jump_le_of_gap {x v f m g : ℝ} (hg : 0 < g) (hv : g ≤ |x - v|)
    (hf : g ≤ |x - f|) (hm : |f - v| ≤ m) :
    |(x - f)⁻¹ - (x - v)⁻¹| ≤ m / g ^ 2 := by
  have hv0 : x - v ≠ 0 := abs_pos.mp (hg.trans_le hv)
  have hf0 : x - f ≠ 0 := abs_pos.mp (hg.trans_le hf)
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hm
  have e : x - v - (x - f) = f - v := by ring
  rw [inv_sub_inv hf0 hv0, abs_div, abs_mul, e]
  have hden : g ^ 2 ≤ |x - f| * |x - v| :=
    calc g ^ 2 = g * g := sq g
      _ ≤ |x - f| * |x - v| := mul_le_mul hf hv hg.le (abs_nonneg _)
  have hg2 : 0 < g ^ 2 := by positivity
  have hD : 0 < |x - f| * |x - v| := hg2.trans_le hden
  rw [div_le_div_iff₀ hD hg2]
  calc |f - v| * g ^ 2 ≤ m * g ^ 2 := mul_le_mul_of_nonneg_right hm hg2.le
    _ ≤ m * (|x - f| * |x - v|) := mul_le_mul_of_nonneg_left hden hm0

/-- The fit-free weighted count of the inner dyadic bands of one side and one
orientation: rows of the parent slab `I` with partner in the `k`-th band,
weighted by the inverse square of the band distance. -/
def innerCount {n : ℕ} (upper : Bool) (I : Set ℝ) (V : ℕ → Set ℝ) (d : ℝ) (K : ℕ)
    (row : Sample n) : ℝ :=
  ∑ k ∈ Finset.range K, ((d * 2 ^ k) ^ 2)⁻¹ *
    ∑ i, (eligible upper I (V k)).indicator (fun _ => (1 : ℝ)) (row i)

theorem innerCount_nonneg {n : ℕ} (upper : Bool) (I : Set ℝ) (V : ℕ → Set ℝ) (d : ℝ) (K : ℕ)
    (row : Sample n) : 0 ≤ innerCount upper I V d K row := by
  unfold innerCount
  refine Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  exact indicator_nonneg (fun _ _ => zero_le_one) _

/-- One band, uncentered: the signed sum over the rows of a sub-slab is at
most `m / g²` times the count of the parent cell. -/
theorem abs_sum_cellScore_le {n : ℕ} (row : Sample n) (upper : Bool) {S I V : Set ℝ}
    (hSI : S ⊆ I) {F w : ℝ → ℝ} {m g : ℝ} (hm : 0 ≤ m) (hg : 0 < g)
    (hgapv : ∀ t, ∀ v ∈ V, g ≤ |w t - v|) (hgapF : ∀ t, ∀ v ∈ V, g ≤ |w t - F v|)
    (herr : ∀ v ∈ V, |F v - v| ≤ m) :
    |∑ i, cellScore upper S V F w (row i)| ≤
      m / g ^ 2 * ∑ i, (eligible upper I V).indicator (fun _ => (1 : ℝ)) (row i) := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  unfold cellScore
  by_cases hi : row i ∈ eligible upper S V
  · have hiI : row i ∈ eligible upper I V := ⟨hi.1, hSI hi.2.1, hi.2.2⟩
    rw [indicator_of_mem hi, indicator_of_mem hiI, mul_one]
    exact abs_jump_le_of_gap hg (hgapv _ _ hi.2.2) (hgapF _ _ hi.2.2) (herr _ hi.2.2)
  · rw [indicator_of_not_mem hi, abs_zero]
    exact mul_nonneg (div_nonneg hm (by positivity))
      (indicator_nonneg (fun _ _ => zero_le_one) _)

/-- **Inner dyadic bands, uncentered.**  For bands `V k ⊆ [d 2^k, 2 d 2^k]` on
one side of the center, levels within `a` of the center, a sup-ball of radius
`m` on the bands and the buffer `8 (a + m) ≤ d`: for every sub-slab `S ⊆ I`
the signed sums are at most `(64/49) m` times the fit-free count of `I`. -/
theorem inner_abs_le {n : ℕ} (row : Sample n) (upper : Bool) {S I : Set ℝ} (hSI : S ⊆ I)
    (V : ℕ → Set ℝ) {F w : ℝ → ℝ} {y a m d : ℝ} (K : ℕ) (hm : 0 ≤ m) (hd : 0 < d)
    (hbuf : 8 * (a + m) ≤ d) (hlevel : ∀ t, |w t - y| ≤ a)
    (hside : (∀ k, V k ⊆ Icc (y + d * 2 ^ k) (y + 2 * (d * 2 ^ k))) ∨
      (∀ k, V k ⊆ Icc (y - 2 * (d * 2 ^ k)) (y - d * 2 ^ k)))
    (herr : ∀ k < K, ∀ v ∈ V k, |F v - v| ≤ m) :
    ∑ k ∈ Finset.range K, |∑ i, cellScore upper S (V k) F w (row i)| ≤
      64 / 49 * m * innerCount upper I V d K row := by
  unfold innerCount
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hdk : 0 < d * 2 ^ k := by positivity
  have hdk1 : d ≤ d * 2 ^ k := le_mul_of_one_le_right hd.le h2k
  have hg : 0 < 7 * (d * 2 ^ k) / 8 := by positivity
  have hgapv : ∀ t, ∀ v ∈ V k, 7 * (d * 2 ^ k) / 8 ≤ |w t - v| := by
    intro t v hv
    have hl := abs_le.mp (hlevel t)
    rcases hside with h | h
    · have hv' := (h k hv).1
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have hv' := (h k hv).2
      exact le_trans (by linarith) (le_abs_self _)
  have hgapF : ∀ t, ∀ v ∈ V k, 7 * (d * 2 ^ k) / 8 ≤ |w t - F v| := by
    intro t v hv
    have hl := abs_le.mp (hlevel t)
    have he := abs_le.mp (herr k hk' v hv)
    rcases hside with h | h
    · have hv' := (h k hv).1
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have hv' := (h k hv).2
      exact le_trans (by linarith) (le_abs_self _)
  have hb := abs_sum_cellScore_le row upper hSI hm hg hgapv hgapF (herr k hk')
  have hne : d * 2 ^ k ≠ 0 := hdk.ne'
  have e : m / (7 * (d * 2 ^ k) / 8) ^ 2 = 64 / 49 * m * ((d * 2 ^ k) ^ 2)⁻¹ := by
    field_simp
    ring
  rw [e] at hb
  rw [← mul_assoc]
  exact hb

/-! ### The mean of the fit-free count -/

theorem measurable_rowCount (n : ℕ) {E : Set Observation} (hE : MeasurableSet E) :
    Measurable fun row : Sample n => ∑ i, E.indicator (fun _ => (1 : ℝ)) (row i) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator hE).comp (measurable_pi_apply i)

theorem integrable_rowIndicator (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    {E : Set Observation} (hE : MeasurableSet E) (i : Fin n) :
    Integrable (fun row : Sample n => E.indicator (fun _ => (1 : ℝ)) (row i))
      (sampleLaw μ id n) := by
  letI := sampleLaw_probability μ validCDF_id n
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_const.indicator hE).comp (measurable_pi_apply i)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun row => ?_)
  by_cases h : row i ∈ E
  · simp [indicator_of_mem h]
  · simp [indicator_of_not_mem h]

theorem integrable_rowCount (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    {E : Set Observation} (hE : MeasurableSet E) :
    Integrable (fun row : Sample n => ∑ i, E.indicator (fun _ => (1 : ℝ)) (row i))
      (sampleLaw μ id n) :=
  integrable_finset_sum _ fun i _ => integrable_rowIndicator μ n hE i

/-- The mean number of rows in a measurable set of observations. -/
theorem integral_rowCount (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    {E : Set Observation} (hE : MeasurableSet E) :
    ∫ row : Sample n, ∑ i, E.indicator (fun _ => (1 : ℝ)) (row i) ∂sampleLaw μ id n =
      n * (observationLaw μ id).real E := by
  have hg : Measurable (E.indicator fun _ : Observation => (1 : ℝ)) :=
    measurable_const.indicator hE
  rw [integral_finset_sum _ fun i _ => integrable_rowIndicator μ n hE i]
  have h (i : Fin n) :
      (∫ row : Sample n, E.indicator (fun _ => (1 : ℝ)) (row i) ∂sampleLaw μ id n) =
        (observationLaw μ id).real E :=
    calc (∫ row : Sample n, E.indicator (fun _ => (1 : ℝ)) (row i) ∂sampleLaw μ id n)
        = ∫ o, E.indicator (fun _ => (1 : ℝ)) o ∂(sampleLaw μ id n).map (fun row => row i) :=
          (integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable).symm
      _ = ∫ o, E.indicator (fun _ => (1 : ℝ)) o ∂observationLaw μ id := by
          rw [(sample_iid μ n).2 i]
      _ = (observationLaw μ id).real E := by
          rw [integral_indicator_const _ hE, smul_eq_mul, mul_one]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem measurable_innerCount (n : ℕ) (upper : Bool) {I : Set ℝ} (hI : MeasurableSet I)
    (V : ℕ → Set ℝ) (hV : ∀ k, MeasurableSet (V k)) (d : ℝ) (K : ℕ) :
    Measurable fun row : Sample n => innerCount upper I V d K row := by
  unfold innerCount
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_rowCount n (measurable_eligible upper hI (hV k))).const_mul _

theorem integrable_innerCount (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    (upper : Bool) {I : Set ℝ} (hI : MeasurableSet I)
    (V : ℕ → Set ℝ) (hV : ∀ k, MeasurableSet (V k)) (d : ℝ) (K : ℕ) :
    Integrable (fun row : Sample n => innerCount upper I V d K row) (sampleLaw μ id n) := by
  unfold innerCount
  exact integrable_finset_sum _ fun k _ =>
    (integrable_rowCount μ n (measurable_eligible upper hI (hV k))).const_mul _

/-- If the `k`-th cell has mass at most `c (d 2^k)²`, the weighted count of
`K` bands has mean at most `n c K`. -/
theorem integral_innerCount_le (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    (upper : Bool) {I : Set ℝ} (hI : MeasurableSet I) (V : ℕ → Set ℝ)
    (hV : ∀ k, MeasurableSet (V k)) {d c : ℝ} (hd : 0 < d) (K : ℕ)
    (hmass : ∀ k < K,
      (observationLaw μ id).real (eligible upper I (V k)) ≤ c * (d * 2 ^ k) ^ 2) :
    ∫ row : Sample n, innerCount upper I V d K row ∂sampleLaw μ id n ≤ n * c * K := by
  have hE (k : ℕ) : MeasurableSet (eligible upper I (V k)) :=
    measurable_eligible upper hI (hV k)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold innerCount
  rw [integral_finset_sum _ fun k _ => (integrable_rowCount μ n (hE k)).const_mul _]
  calc ∑ k ∈ Finset.range K, ∫ row : Sample n, ((d * 2 ^ k) ^ 2)⁻¹ *
          ∑ i, (eligible upper I (V k)).indicator (fun _ => (1 : ℝ)) (row i) ∂sampleLaw μ id n
      = ∑ k ∈ Finset.range K, ((d * 2 ^ k) ^ 2)⁻¹ *
          (n * (observationLaw μ id).real (eligible upper I (V k))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, integral_rowCount μ n (hE k)]
    _ ≤ ∑ k ∈ Finset.range K, (n : ℝ) * c := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hdk : 0 < d * 2 ^ k := by positivity
        have hne : (d * 2 ^ k) ^ 2 ≠ 0 := by positivity
        have h := hmass k (Finset.mem_range.mp hk)
        calc ((d * 2 ^ k) ^ 2)⁻¹ * (n * (observationLaw μ id).real (eligible upper I (V k)))
            ≤ ((d * 2 ^ k) ^ 2)⁻¹ * (n * (c * (d * 2 ^ k) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hn0) (by positivity)
          _ = n * c * ((d * 2 ^ k) ^ 2 * ((d * 2 ^ k) ^ 2)⁻¹) := by ring
          _ = n * c := by rw [mul_inv_cancel₀ hne, mul_one]
    _ = n * c * K := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ### Markov -/

/-- Markov's inequality in `Except` form for a nonnegative integrable
function. -/
theorem except_lt_of_integral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) (hfi : Integrable f P)
    (hf0 : ∀ ω, 0 ≤ f ω) {B t : ℝ} (hB : ∫ ω, f ω ∂P ≤ B) (ht : 0 < t) :
    LEANG3.Except P (ENNReal.ofReal (B / t)) (fun ω => f ω < t) := by
  refine ⟨{ω | t ≤ f ω}, measurableSet_le measurable_const hf,
    fun _ h => lt_of_not_ge h, ?_⟩
  have hB0 : 0 ≤ B := (integral_nonneg hf0).trans hB
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (div_nonneg hB0 ht.le),
    le_div_iff₀ ht, mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf0) hfi _).trans hB

/-- **The inner count event.**  Outside an event of probability at most
`n c K / t` the fit-free weighted count of the inner bands is below `t`. -/
theorem innerCount_exception (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    (upper : Bool) {I : Set ℝ} (hI : MeasurableSet I) (V : ℕ → Set ℝ)
    (hV : ∀ k, MeasurableSet (V k)) {d c t : ℝ} (hd : 0 < d) (ht : 0 < t) (K : ℕ)
    (hmass : ∀ k < K,
      (observationLaw μ id).real (eligible upper I (V k)) ≤ c * (d * 2 ^ k) ^ 2) :
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (n * c * K / t))
      (fun row => innerCount upper I V d K row < t) := by
  letI := sampleLaw_probability μ validCDF_id n
  exact except_lt_of_integral_le _ (measurable_innerCount n upper hI V hV d K)
    (integrable_innerCount μ n upper hI V hV d K)
    (fun row => innerCount_nonneg upper I V d K row)
    (integral_innerCount_le μ n upper hI V hV hd K hmass) ht

end

#print axioms inner_abs_le
#print axioms integral_innerCount_le
#print axioms innerCount_exception

end GW.FG_GWC4
