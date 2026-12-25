import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Finite-product Hellinger and event bounds for the marked sample comparisons. -/

open Function MeasureTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFULLB

variable {X : Type*} [MeasurableSpace X]

private theorem lintegral_fin_product (n : ℕ) (μ : Fin n → Measure X)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp [Measure.pi_univ]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
    have he := (measurePreserving_piFinSuccAbove μ 0).symm e
    rw [← he.lintegral_comp_emb e.symm.measurableEmbedding]
    have hes (p : X × (Fin n → X)) :
        (∏ i, f i (e.symm p i)) = f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      rw [Fin.prod_univ_succ]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hes]
    have ht : Measurable (fun x : Fin n → X => ∏ i : Fin n, f i.succ (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (hf 0).aemeasurable ht.aemeasurable, Fin.prod_univ_succ]
    rw [show (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i)) = fun i => μ i.succ by
      funext i; simp]
    rw [ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ)]

private theorem pi_withDensity_fin {n : ℕ} (μ : Measure X) [SigmaFinite μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) [SigmaFinite (μ.withDensity f)] :
    (Measure.pi fun _ : Fin n => μ.withDensity f) =
      (Measure.pi fun _ : Fin n => μ).withDensity (fun x => ∏ i, f (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind (x : Fin n → X) :
      (univ.pi s).indicator (fun x => ∏ i, f (x i)) x =
        ∏ i, (s i).indicator f (x i) := by
    by_cases h : ∀ i, x i ∈ s i
    · rw [indicator_of_mem (mem_univ_pi.mpr h)]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i) f).symm
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [indicator_of_not_mem (mem_univ_pi.not.mpr h),
        Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_not_mem hi f)]
  simp_rw [hind, lintegral_fin_product n _ _ (fun i => hf.indicator (hs i)),
    lintegral_indicator (hs _), withDensity_apply _ (hs _)]

private theorem integral_fin_product {n : ℕ} (μ : Measure X) [SigmaFinite μ]
    {f : X → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) :
    (∫ x : Fin n → X, (∏ i, f (x i)) ∂Measure.pi (fun _ => μ)) = (∫ x, f x ∂μ) ^ n := by
  have hfm : Measurable (fun x : Fin n → X => ∏ i, f (x i)) :=
    Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x =>
      Finset.prod_nonneg fun i _ => hf₀ (x i)) hfm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf₀) hf.aestronglyMeasurable,
    ← ENNReal.toReal_pow]
  have hOf (x : Fin n → X) : ENNReal.ofReal (∏ i, f (x i)) = ∏ i, ENNReal.ofReal (f (x i)) :=
    ENNReal.ofReal_prod_of_nonneg fun i _ => hf₀ (x i)
  simp_rw [hOf]
  rw [lintegral_fin_product n _ _ (fun _ => hf.ennreal_ofReal)]
  simp

/-- A normalized nonnegative density is integrable and has integral one. -/
private theorem probability_density_integral (μ : Measure X) {p : X → ℝ}
    (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x)
    [IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ p))] :
    Integrable p μ ∧ (∫ x, p x ∂μ) = 1 := by
  have h : (∫⁻ x, ENNReal.ofReal (p x) ∂μ) = 1 := by
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Function.comp_apply]
      using (measure_univ (μ := μ.withDensity (ENNReal.ofReal ∘ p)))
  exact ⟨(lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable
      (Filter.Eventually.of_forall hp₀)).mp (h.trans_ne ENNReal.one_ne_top),
    by rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp₀)
      hp.aestronglyMeasurable, h, ENNReal.toReal_one]⟩

private theorem affinity_integrable (μ : Measure X) {p q : X → ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x) :
    Integrable (fun x => √(p x) * √(q x)) μ := by
  refine ((hp.add hq).const_mul (1 / 2)).mono'
    ((hp.aemeasurable.sqrt.mul hq.aemeasurable.sqrt).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  change √(p x) * √(q x) ≤ 1 / 2 * (p x + q x)
  nlinarith [sq_nonneg (√(p x) - √(q x)), Real.sq_sqrt (hp₀ x), Real.sq_sqrt (hq₀ x)]

private theorem hellinger_affinity (μ : Measure X) {p q : X → ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x) :
    Integrable (fun x => (√(p x) - √(q x)) ^ 2) μ ∧
      (∫ x, (√(p x) - √(q x)) ^ 2 ∂μ) =
        (∫ x, p x ∂μ) + (∫ x, q x ∂μ) - 2 * (∫ x, √(p x) * √(q x) ∂μ) := by
  have hA := affinity_integrable μ hp hq hp₀ hq₀
  have hident (x : X) : (√(p x) - √(q x)) ^ 2 = p x + q x - 2 * (√(p x) * √(q x)) := by
    nlinarith [Real.sq_sqrt (hp₀ x), Real.sq_sqrt (hq₀ x)]
  constructor
  · simp_rw [hident]
    exact (hp.add hq).sub (hA.const_mul 2)
  · simp_rw [hident]
    simpa only [Pi.add_apply, integral_add hp hq, integral_const_mul]
      using (integral_sub (hp.add hq) (hA.const_mul 2))

private theorem pi_withDensity_real {n : ℕ} (μ : Measure X) [SigmaFinite μ]
    {p : X → ℝ} (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x)
    [IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ p))] :
    (Measure.pi fun _ : Fin n => μ.withDensity (ENNReal.ofReal ∘ p)) =
      (Measure.pi fun _ : Fin n => μ).withDensity (ENNReal.ofReal ∘ fun x => ∏ i, p (x i)) := by
  have h := pi_withDensity_fin (n := n) μ (f := ENNReal.ofReal ∘ p) hp.ennreal_ofReal
  refine h.trans (withDensity_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => hp₀ (x i))).symm

/-- The product densities are actual densities of the finite product laws, and
their squared Hellinger integral is at most `n` times the one-row integral. -/
theorem fixed_truth_product_hellinger (μ : Measure X) [SigmaFinite μ] {p q : X → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    [IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ p))]
    [IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ q))] (n : ℕ) :
    let ν := Measure.pi fun _ : Fin n => μ
    let P := fun x : Fin n → X => ∏ i, p (x i)
    let Q := fun x : Fin n → X => ∏ i, q (x i)
    (Measure.pi fun _ : Fin n => μ.withDensity (ENNReal.ofReal ∘ p)) =
        ν.withDensity (ENNReal.ofReal ∘ P) ∧
    (Measure.pi fun _ : Fin n => μ.withDensity (ENNReal.ofReal ∘ q)) =
        ν.withDensity (ENNReal.ofReal ∘ Q) ∧
    (∫ x, (√(P x) - √(Q x)) ^ 2 ∂ν) ≤ n * (∫ x, (√(p x) - √(q x)) ^ 2 ∂μ) := by
  refine ⟨pi_withDensity_real μ hp hp₀, pi_withDensity_real μ hq hq₀, ?_⟩
  let ν := Measure.pi fun _ : Fin n => μ
  let P := fun x : Fin n → X => ∏ i, p (x i)
  let Q := fun x : Fin n → X => ∏ i, q (x i)
  have hP₀ x : 0 ≤ P x := Finset.prod_nonneg fun i _ => hp₀ (x i)
  have hQ₀ x : 0 ≤ Q x := Finset.prod_nonneg fun i _ => hq₀ (x i)
  have hPmeas : Measurable P := Finset.measurable_prod _ fun i _ => hp.comp (measurable_pi_apply i)
  have hQmeas : Measurable Q := Finset.measurable_prod _ fun i _ => hq.comp (measurable_pi_apply i)
  letI : IsProbabilityMeasure (ν.withDensity (ENNReal.ofReal ∘ P)) :=
    pi_withDensity_real (n := n) μ hp hp₀ ▸ inferInstance
  letI : IsProbabilityMeasure (ν.withDensity (ENNReal.ofReal ∘ Q)) :=
    pi_withDensity_real (n := n) μ hq hq₀ ▸ inferInstance
  obtain ⟨hpi, hpm⟩ := probability_density_integral μ hp hp₀
  obtain ⟨hqi, hqm⟩ := probability_density_integral μ hq hq₀
  obtain ⟨hPi, hPm⟩ := probability_density_integral ν hPmeas hP₀
  obtain ⟨hQi, hQm⟩ := probability_density_integral ν hQmeas hQ₀
  have hroot (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
      √(∏ i, f i) = ∏ i, √(f i) := by
    classical
    change √(∏ i ∈ (Finset.univ : Finset (Fin n)), f i) = _
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.sqrt_mul (hf i), ih]
  have hApow : (∫ x, √(P x) * √(Q x) ∂ν) = (∫ x, √(p x) * √(q x) ∂μ) ^ n := by
    calc
      _ = ∫ x : Fin n → X, (∏ i, (√(p (x i)) * √(q (x i)))) ∂ν := by
        congr 1
        funext x
        dsimp only [P, Q]
        rw [hroot _ (fun i => hp₀ (x i)), hroot _ (fun i => hq₀ (x i)),
          Finset.prod_mul_distrib]
      _ = _ := integral_fin_product μ (hp.sqrt.mul hq.sqrt) (fun _ => by positivity)
  change (∫ x, (√(P x) - √(Q x)) ^ 2 ∂ν) ≤ _
  rw [(hellinger_affinity ν hPi hQi hP₀ hQ₀).2, (hellinger_affinity μ hpi hqi hp₀ hq₀).2,
    hPm, hQm, hpm, hqm, hApow]
  let A := ∫ x, √(p x) * √(q x) ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => by positivity
  have hBernoulli := one_add_mul_le_pow (show (-2 : ℝ) ≤ A - 1 by linarith) n
  rw [show 1 + (A - 1) = A by ring] at hBernoulli
  change 1 + 1 - 2 * A ^ n ≤ (n : ℝ) * (1 + 1 - 2 * A)
  linarith

/-- The probability discrepancy of every measurable event is controlled
by the square root of the squared Hellinger integral. -/
theorem fixed_truth_hellinger_event_bound (μ : Measure X) {p q : X → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    [IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ p))]
    [IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ q))] {S : Set X}
    (hS : MeasurableSet S) :
    |(μ.withDensity (ENNReal.ofReal ∘ p)).real S - (μ.withDensity (ENNReal.ofReal ∘ q)).real S| ≤
      2 * √(∫ x, (√(p x) - √(q x)) ^ 2 ∂μ) := by
  obtain ⟨hpi, hpm⟩ := probability_density_integral μ hp hp₀
  obtain ⟨hqi, hqm⟩ := probability_density_integral μ hq hq₀
  let f := fun x => |√(p x) - √(q x)|
  let g := fun x => √(p x) + √(q x)
  have hf₀ (x : X) : 0 ≤ f x := abs_nonneg _
  have hg₀ (x : X) : 0 ≤ g x := by dsimp [g]; positivity
  have hf : Measurable f := continuous_abs.measurable.comp (hp.sqrt.sub hq.sqrt)
  have hg : Measurable g := hp.sqrt.add hq.sqrt
  have hfi : Integrable (fun x => f x ^ 2) μ := by
    simpa only [f, sq_abs] using (hellinger_affinity μ hpi hqi hp₀ hq₀).1
  have hg_le (x : X) : g x ^ 2 ≤ 2 * (p x + q x) := by
    dsimp [g]
    nlinarith [sq_nonneg (√(p x) - √(q x)), Real.sq_sqrt (hp₀ x), Real.sq_sqrt (hq₀ x)]
  have hmajor := (hpi.add hqi).const_mul 2
  have hgi : Integrable (fun x => g x ^ 2) μ :=
    hmajor.mono' (hg.pow_const _).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hg_le x)
  have hgI : (∫ x, g x ^ 2 ∂μ) ≤ 4 := by
    calc
      _ ≤ ∫ x, 2 * (p x + q x) ∂μ := integral_mono hgi hmajor hg_le
      _ = _ := by rw [integral_const_mul, integral_add hpi hqi, hpm, hqm]; norm_num
  have hfLp := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hfi
  have hgLp := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hgi
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf₀) (Filter.Eventually.of_forall hg₀)
    (by simpa using hfLp) (by simpa using hgLp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  have hfactor (x : X) : |p x - q x| = f x * g x := by
    rw [← abs_of_nonneg (hg₀ x), ← abs_mul]
    congr 1
    dsimp [f, g]
    nlinarith [Real.sq_sqrt (hp₀ x), Real.sq_sqrt (hq₀ x)]
  have hpmS : (μ.withDensity (ENNReal.ofReal ∘ p)).real S = ∫ x in S, p x ∂μ := by
    rw [measureReal_def, withDensity_apply _ hS, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hp₀) hp.aestronglyMeasurable]
    rfl
  have hqmS : (μ.withDensity (ENNReal.ofReal ∘ q)).real S = ∫ x in S, q x ∂μ := by
    rw [measureReal_def, withDensity_apply _ hS, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hq₀) hq.aestronglyMeasurable]
    rfl
  rw [hpmS, hqmS, ← integral_sub hpi.integrableOn hqi.integrableOn]
  calc
    _ ≤ ∫ x in S, |p x - q x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, |p x - q x| ∂μ :=
      integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hpi.sub hqi).abs
    _ = ∫ x, f x * g x ∂μ := by simp_rw [hfactor]
    _ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := hCS
    _ ≤ _ := by
      simp only [f, sq_abs, mul_comm (2 : ℝ) (√_)]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_sqrt hgI).trans (by norm_num)

#print axioms fixed_truth_product_hellinger
#print axioms fixed_truth_hellinger_event_bound

end GW.LEANFULLB
