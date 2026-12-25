import GW.LEANFULLC.CombReturnDiscrepancy
import GW.LEANFULLC.CombReturnMiddleMeasure

/-! Assemble the deterministic score comparison across a finite
stretch of return observations. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

def combObservedMiddle (T : ℝ) (middle : Bool) : Measure ℝ :=
  if middle then Measure.dirac T else 0

private instance (T : ℝ) (middle : Bool) : IsFiniteMeasure (combObservedMiddle T middle) := by
  cases middle <;> simp only [combObservedMiddle, Bool.false_eq_true, if_false, if_true] <;> infer_instance

private theorem observed_middle_integral (T : ℝ) (middle : Bool) (f : ℝ → ℝ) :
    (∫ x, f x ∂combObservedMiddle T middle) = if middle then f T else 0 := by
  cases middle <;> simp [combObservedMiddle, integral_dirac]

private theorem observed_middle_real (T : ℝ) (middle : Bool) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (combObservedMiddle T middle).real s = if middle then s.indicator (fun _ => 1) T else 0 := by
  cases middle
  · simp [combObservedMiddle]
  · by_cases hT : T ∈ s <;> simp [combObservedMiddle, measureReal_def,
      Measure.dirac_apply' _ hs, Set.indicator_apply, hT]

private theorem sum_measures_finite {ι : Type*} (J : Finset ι) (m : ι → Measure ℝ)
    (hd : ∀ j ∈ J, IsFiniteMeasure (m j)) : IsFiniteMeasure (∑ j ∈ J, m j) := by
  constructor
  rw [Measure.finset_sum_apply]
  exact ENNReal.sum_lt_top.2 fun j hj => @measure_lt_top _ _ (m j) (hd j hj) _

private theorem ae_mem_sum_measures {ι : Type*} (J : Finset ι) (m : ι → Measure ℝ)
    {s : Set ℝ} (hs : ∀ j ∈ J, ∀ᵐ x ∂m j, x ∈ s) :
    ∀ᵐ x ∂(∑ j ∈ J, m j), x ∈ s := by
  simp only [ae_iff, Measure.finset_sum_apply, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => zero_le _)]
  exact fun j hj => ae_iff.1 (hs j hj)

private theorem real_sum_measures {ι : Type*} (J : Finset ι) (m : ι → Measure ℝ)
    (hd : ∀ j ∈ J, IsFiniteMeasure (m j)) (s : Set ℝ) :
    (∑ j ∈ J, m j).real s = ∑ j ∈ J, (m j).real s := by
  simp only [measureReal_def, Measure.finset_sum_apply]
  exact ENNReal.toReal_sum fun j hj => @measure_ne_top _ _ (m j) (hd j hj) _

/-- For one label, the difference between fitted and oracle returns
is bounded by the sum of the rowwise error budget and the rational
half-line discrepancy. The same finite stretch may be chosen using
the fit because the comparison is pointwise in the sample. -/
theorem comb_return_score_comparison_label {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {ι : Type*} (J : Finset ι) (T U : ι → ℝ) (middle : ι → Bool)
    (F : ℝ → ℝ) (hF : Monotone F)
    {y e₀ B R : ℝ} (hy : y ∈ Icc (79/100 : ℝ) (87/100))
    (he₀ : 0 ≤ e₀) (he₁ : e₀ ≤ 1/1000) (he₂ : e₀ ≤ D.peakWidth)
    (herr : ∀ x ∈ combPeakInterval D i, |F x-x| ≤ e₀)
    (hT : ∀ j ∈ J, T j ∈ combPeakInterval D i)
    (hU : ∀ j ∈ J, U j ∈ Icc (78/100 : ℝ) (869/1000))
    (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hforcing : ∀ j ∈ J,
      |∫ x, (F x-x)*combReturnForcing D i (U j) y x ∂combCoreLaw i| ≤ B)
    (hcut : ∀ q : ℚ, |∑ j ∈ J,
      ((if middle j then (Iic (q : ℝ)).indicator (fun _ => 1) (T j) else 0) -
        (∫ x in Iic (q : ℝ), D.peakAt i x*(U j-x) ∂combCoreLaw i)/
          combNonLeftMass D i)| ≤ R) :
    |∑ j ∈ J, (combReturnScore (middle j) y (F (T j)) -
      combReturnScore (middle j) y (T j))| ≤
      (J.card : ℝ)*(3*B+80*e₀^2)+500*D.peakWidth*R := by
  classical
  let m (j : ι) := combObservedMiddle (T j) (middle j)
  let n (j : ι) := combMiddleFirst D i (U j)
  let μ := ∑ j ∈ J, m j
  let ν := ∑ j ∈ J, n j
  let f (x : ℝ) := (F x-x)/(y-x)^2
  let l := coreStart i+1/20-D.peakWidth/2
  let r := coreStart i+1/20+D.peakWidth/2
  have hwidth : 0 < D.peakWidth := h.2.2.2.2.2.1
  have hlr : l ≤ r := by dsimp [l, r]; linarith
  have hrr := (comb_peak_interval_range h i (show r ∈ combPeakInterval D i from ⟨hlr, le_rfl⟩)).2
  have hgap : (235/1000 : ℝ) ≤ y-r := by linarith only [hy.1, hrr]
  have hm : ∀ j ∈ J, IsFiniteMeasure (m j) := fun _ _ => inferInstance
  have hn : ∀ j ∈ J, IsFiniteMeasure (n j) := fun j hj => comb_middle_first_finite h i (hU j hj)
  letI : IsFiniteMeasure μ := sum_measures_finite J m hm
  letI : IsFiniteMeasure ν := sum_measures_finite J n hn
  have hmA : ∀ j ∈ J, ∀ᵐ x ∂m j, x ∈ combPeakInterval D i := by
    intro j hj
    have hmem := hT j hj
    change ∀ᵐ x ∂combObservedMiddle (T j) (middle j), x ∈ combPeakInterval D i
    cases middle j
    · simp [combObservedMiddle]
    · simpa [combObservedMiddle, ae_dirac_eq] using hmem
  have hnA : ∀ j ∈ J, ∀ᵐ x ∂n j, x ∈ combPeakInterval D i :=
    fun j _ => comb_middle_first_ae_peak h i (U j)
  have hμ := ae_mem_sum_measures J m hmA
  have hν := ae_mem_sum_measures J n hnA
  have hR' (q : ℚ) : |μ.real (Iic (q : ℝ)) - ν.real (Iic (q : ℝ))| ≤ R := by
    change |(∑ j ∈ J, m j).real _ - (∑ j ∈ J, n j).real _| ≤ R
    rw [real_sum_measures J m hm, real_sum_measures J n hn, ← Finset.sum_sub_distrib]
    convert hcut q using 3 with j hj
    rw [observed_middle_real _ _ measurableSet_Iic, comb_middle_first_halfline h i (hU j hj)]
  have hRD := comb_linear_score_discrepancy (μ := μ) (ν := ν) (F := F)
    hR hlr hgap hwidth.le (by dsimp [l, r]; linarith) hμ hν (hF.monotoneOn _)
    (fun x hx => (herr x hx).trans he₂) hR'
  have hfI (σ : Measure ℝ) [IsFiniteMeasure σ]
      (hs : ∀ᵐ x ∂σ, x ∈ combPeakInterval D i) : Integrable f σ := by
    apply (integrable_const (36*e₀)).mono'
    · exact ((hF.measurable.sub measurable_id).div
        ((measurable_const.sub measurable_id).pow_const 2)).aestronglyMeasurable
    · filter_upwards [hs] with x hx
      have hsep : (1/6 : ℝ) ≤ y-x := by
        linarith only [hy.1, (comb_peak_interval_range h i hx).2]
      have hsix := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/6 : ℝ)) hsep 2
      have hspos : 0 < (y-x)^2 := by linarith only [hsix]
      have he := herr x hx
      rw [Real.norm_eq_abs, show f x = (F x-x)/(y-x)^2 from rfl, abs_div,
        abs_of_nonneg hspos.le, div_le_iff₀ hspos]
      nlinarith only [he, mul_nonneg he₀ (sub_nonneg.mpr hsix)]
  change |(∫ x, f x ∂(∑ j ∈ J, m j)) - ∫ x, f x ∂(∑ j ∈ J, n j)| ≤ _ at hRD
  rw [integral_finset_sum_measure (fun j hj => @hfI (m j) (hm j hj) (hmA j hj)),
    integral_finset_sum_measure (fun j hj => @hfI (n j) (hn j hj) (hnA j hj))] at hRD
  let s (j : ι) := combReturnScore (middle j) y (F (T j)) -
    combReturnScore (middle j) y (T j)
  have hρ : |∑ j ∈ J, (s j - ∫ x, f x ∂m j)| ≤ (J.card : ℝ)*(80*e₀^2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    have he := herr (T j) (hT j hj)
    have hrem := comb_return_reciprocal_remainder (comb_peak_interval_range h i (hT j hj))
      hy (he.trans he₁)
    have hs : (F (T j)-T j)^2 ≤ e₀^2 := by
      calc
        _ = |F (T j)-T j|^2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) he 2
    change |s j - ∫ x, f x ∂combObservedMiddle (T j) (middle j)| ≤ _
    rw [observed_middle_integral]
    dsimp [s]
    cases middle j
    · simp [combReturnScore]
      positivity
    · simpa only [combReturnScore, if_true, f] using hrem.trans (by linarith only [hs])
  have hmean : |∑ j ∈ J, ∫ x, f x ∂n j| ≤ (J.card : ℝ)*(3*B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    have hZ := (comb_non_left_mass h i).1
    change |∫ x, (F x-x)/(y-x)^2 ∂combMiddleFirst D i (U j)| ≤ _
    rw [comb_middle_first_score h i (hU j hj), abs_div,
      abs_of_nonneg (by linarith only [hZ] : 0 ≤ combNonLeftMass D i),
      div_le_iff₀ (by linarith only [hZ] : 0 < combNonLeftMass D i)]
    nlinarith only [hforcing j hj, mul_nonneg hB (sub_nonneg.mpr hZ), hB]
  calc
    |∑ j ∈ J, s j| = |(∑ j ∈ J, (s j - ∫ x, f x ∂m j)) +
        ((∑ j ∈ J, ∫ x, f x ∂m j) - (∑ j ∈ J, ∫ x, f x ∂n j)) +
        (∑ j ∈ J, ∫ x, f x ∂n j)| := by
          congr 1
          rw [Finset.sum_sub_distrib (f := fun j => s j) (g := fun j => ∫ x, f x ∂m j)]
          ring
    _ ≤ (J.card : ℝ)*(80*e₀^2) + 500*D.peakWidth*R + (J.card : ℝ)*(3*B) :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hρ hRD)) hmean)
    _ = _ := by ring

#print axioms comb_return_score_comparison_label

end

end GW.LEANFULLC
