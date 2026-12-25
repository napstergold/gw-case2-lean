import GW.KMONL_5.Poisson
import Mathlib.MeasureTheory.Constructions.Pi

/-! The Poisson draw on finite ordered configurations. The count determines
the finite mark space, so a change of law never involves unused iid marks. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GW.KMONL_5B

abbrev Configuration (α : Type*) := Σ n : ℕ, Fin n → α

variable {α : Type*} [MeasurableSpace α]

private theorem measurableSet_configuration {s : Set (Configuration α)} :
    MeasurableSet s ↔ ∀ n, MeasurableSet (Sigma.mk (β := fun j : ℕ => Fin j → α) n ⁻¹' s) := by
  change MeasurableSet[⨅ n, MeasurableSpace.map (Sigma.mk n) inferInstance] s ↔ _
  rw [MeasurableSpace.measurableSet_iInf]
  rfl

theorem measurable_configuration_mk (n : ℕ) :
    Measurable (Sigma.mk (β := fun j : ℕ => Fin j → α) n) :=
  fun _ hs => measurableSet_configuration.mp hs n

theorem measurable_configuration_count : Measurable (Sigma.fst : Configuration α → ℕ) := by
  intro s hs
  exact measurableSet_configuration.mpr fun n => (measurable_const (a := n)) hs

/-- Conditional on the Poisson count, the ordered marks are a finite iid draw. -/
def markedPoisson (rate : ℝ≥0) (P : Measure α) : Measure (Configuration α) :=
  Measure.sum fun n : ℕ =>
    poissonPMF rate n • (Measure.pi fun _ : Fin n => P).map (Sigma.mk n)

theorem markedPoisson_apply (rate : ℝ≥0) (P : Measure α)
    {s : Set (Configuration α)} (hs : MeasurableSet s) :
    markedPoisson rate P s =
      ∑' n : ℕ, poissonPMF rate n * Measure.pi (fun _ : Fin n => P) (Sigma.mk (β := fun j : ℕ => Fin j → α) n ⁻¹' s) := by
  rw [markedPoisson, Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_configuration_mk _) hs]

instance (rate : ℝ≥0) (P : Measure α) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (markedPoisson rate P) :=
  ⟨by rw [markedPoisson_apply rate P MeasurableSet.univ]
      simp only [preimage_univ, measure_univ, mul_one, PMF.tsum_coe]⟩

/-- Exact joint probability on a sample-size stratum. -/
theorem markedPoisson_count_and_event (rate : ℝ≥0) (P : Measure α)
    (n : ℕ) {s : Set (Configuration α)} (hs : MeasurableSet s) :
    markedPoisson rate P (s ∩ {w | w.1 = n}) =
      poissonPMF rate n * Measure.pi (fun _ : Fin n => P) (Sigma.mk (β := fun j : ℕ => Fin j → α) n ⁻¹' s) := by
  classical
  have hcount : MeasurableSet {w : Configuration α | w.1 = n} :=
    measurable_configuration_count (measurableSet_singleton n)
  rw [markedPoisson_apply rate P (hs.inter hcount), tsum_eq_single n]
  · simp
  · intro j hj
    simp [preimage_inter, hj, show Sigma.mk (β := fun j : ℕ => Fin j → α) j ⁻¹'
      {w : Configuration α | w.1 = n} = ∅ by ext z; simp [hj]]

/-- Conditioning on a positive-rate count recovers the ordinary iid sample. -/
theorem markedPoisson_conditioned {rate : ℝ≥0} (hrate : 0 < rate)
    (P : Measure α) [IsProbabilityMeasure P] (n : ℕ)
    {s : Set (Configuration α)} (hs : MeasurableSet s) :
    markedPoisson rate P (s ∩ {w | w.1 = n}) / markedPoisson rate P {w | w.1 = n} =
      Measure.pi (fun _ : Fin n => P) (Sigma.mk (β := fun j : ℕ => Fin j → α) n ⁻¹' s) := by
  have hmass := markedPoisson_count_and_event rate P n
    (s := univ) MeasurableSet.univ
  simp only [univ_inter, preimage_univ, measure_univ, mul_one] at hmass
  rw [markedPoisson_count_and_event rate P n hs, hmass, mul_comm,
    ENNReal.mul_div_cancel_right]
  · exact ne_of_gt (ENNReal.ofReal_pos.mpr (poissonPMFReal_pos hrate))
  · exact ENNReal.ofReal_ne_top

/-- A Poissonized failure has the stated cost when transferred back to the
ordinary iid sample of exactly the parameter size. -/
theorem markedPoisson_fixed_size_failure (P : Measure α) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {s : Set (Configuration α)} (hs : MeasurableSet s) :
    (Measure.pi fun _ : Fin n => P).real
      ((Sigma.mk (β := fun j : ℕ => Fin j → α) n) ⁻¹' s) ≤
      (Real.exp 1 * Real.sqrt (n : ℝ)) * (markedPoisson (n : ℝ≥0) P).real s := by
  let Q := markedPoisson (n : ℝ≥0) P
  let size : Set (Configuration α) := {w | w.1 = n}
  have hcount := markedPoisson_count_and_event (n : ℝ≥0) P n
    (s := univ) MeasurableSet.univ
  have hmass : Q.real size = poissonPMFReal (n : ℝ≥0) n := by
    change (Q size).toReal = _
    simp only [univ_inter, preimage_univ, measure_univ, mul_one] at hcount
    change Q size = _ at hcount
    rw [hcount]
    exact ENNReal.toReal_ofReal poissonPMFReal_nonneg
  have hcond := congrArg ENNReal.toReal (markedPoisson_conditioned
    (show 0 < (n : ℝ≥0) by exact_mod_cast hn) P n hs)
  change (Q (s ∩ size) / Q size).toReal = _ at hcond
  rw [ENNReal.toReal_div] at hcond
  change (Measure.pi (fun _ : Fin n => P)
    ((Sigma.mk (β := fun j : ℕ => Fin j → α) n) ⁻¹' s)).toReal ≤ _
  rw [← hcond]
  exact GW.KMONL_5.condition_failure_on_count Q hn hmass

theorem measurable_configuration_fun {β : Type*} [MeasurableSpace β]
    {f : Configuration α → β} (hf : ∀ n, Measurable (f ∘ Sigma.mk n)) :
    Measurable f :=
  fun _ hs => measurableSet_configuration.mpr fun n => hf n hs

private theorem lintegral_fin_product (n : ℕ) (μ : Fin n → Measure α)
    [∀ i, IsFiniteMeasure (μ i)] (f : Fin n → α → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ a, f i a ∂μ i := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul, Measure.pi_univ]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    let g : α × (Fin n → α) → ℝ≥0∞ := fun z =>
      f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j)
    have hg (x : Fin (n + 1) → α) : g (e x) = ∏ i, f i (x i) := by
      rw [Fin.prod_univ_succAbove (fun i => f i (x i)) (0 : Fin (n + 1))]
      rfl
    simp_rw [← hg]
    rw [(measurePreserving_piFinSuccAbove μ 0).lintegral_comp_emb e.measurableEmbedding g]
    have hprod : Measurable (fun x : Fin n → α =>
        ∏ j, f ((0 : Fin (n + 1)).succAbove j) (x j)) :=
      Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
    unfold g
    rw [lintegral_prod_mul (hf 0).aemeasurable hprod.aemeasurable,
      ih _ _ (fun j => hf ((0 : Fin (n + 1)).succAbove j))]
    exact (Fin.prod_univ_succAbove (fun i => ∫⁻ a, f i a ∂μ i)
      (0 : Fin (n + 1))).symm

/-- Independent marks give a product Radon–Nikodym derivative on each stratum. -/
theorem pi_withDensity_fin (n : ℕ) (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ≥0∞} (hf : Measurable f) [IsFiniteMeasure (μ.withDensity f)] :
    Measure.pi (fun _ : Fin n => μ.withDensity f) =
      (Measure.pi fun _ : Fin n => μ).withDensity (fun x => ∏ i, f (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_fin_product _ _ (fun _ => f) (fun _ => hf)]
  simp_rw [withDensity_apply f (hs _)]

private def fiberWeight (μ : Measure α) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-μ.real univ) / n.factorial)

/-- The same configuration law in unnormalized intensity coordinates. -/
def intensityPoisson (μ : Measure α) : Measure (Configuration α) :=
  Measure.sum fun n : ℕ =>
    fiberWeight μ n • (Measure.pi fun _ : Fin n => μ).map (Sigma.mk n)

private theorem intensityPoisson_setLIntegral (μ : Measure α)
    {s : Set (Configuration α)} (hs : MeasurableSet s)
    {F : Configuration α → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w in s, F w ∂intensityPoisson μ) =
      ∑' n : ℕ, fiberWeight μ n *
        ∫⁻ x in (Sigma.mk (β := fun j : ℕ => Fin j → α) n) ⁻¹' s,
          F ⟨n, x⟩ ∂Measure.pi (fun _ : Fin n => μ) := by
  rw [intensityPoisson, Measure.restrict_sum _ hs, lintegral_sum_measure]
  simp_rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    Measure.restrict_map (measurable_configuration_mk _) hs,
    lintegral_map hF (measurable_configuration_mk _)]

private theorem pi_intensity_scale (n : ℕ) (rate : ℝ≥0) (P : Measure α)
    [IsFiniteMeasure P] :
    Measure.pi (fun _ : Fin n => (rate : ℝ≥0∞) • P) =
      (rate : ℝ≥0∞) ^ n • Measure.pi (fun _ : Fin n => P) := by
  letI : IsFiniteMeasure ((rate : ℝ≥0∞) • P) :=
    P.smul_finite ENNReal.coe_ne_top
  apply Measure.pi_eq
  intro s _
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem intensityPoisson_eq_marked (rate : ℝ≥0) (P : Measure α)
    [IsProbabilityMeasure P] :
    intensityPoisson ((rate : ℝ≥0∞) • P) = markedPoisson rate P := by
  unfold intensityPoisson markedPoisson
  congr 1
  funext n
  rw [pi_intensity_scale, Measure.map_smul, smul_smul]
  congr 1
  simp only [fiberWeight, measureReal_def, Measure.smul_apply, smul_eq_mul, measure_univ,
    mul_one, ENNReal.coe_toReal, poissonPMF, poissonPMFReal]
  rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [NNReal.coe_pow]
  ring

/-- Changing the intensity multiplies the law by the product of the intensity
ratios for the observed marks and one factor for the change in total mass. -/
theorem intensityPoisson_withDensity (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ≥0∞} (hf : Measurable f) [IsFiniteMeasure (μ.withDensity f)] :
    intensityPoisson (μ.withDensity f) =
      (intensityPoisson μ).withDensity (fun w =>
        ENNReal.ofReal (Real.exp (μ.real univ - (μ.withDensity f).real univ)) *
          ∏ i, f (w.2 i)) := by
  let c := ENNReal.ofReal (Real.exp (μ.real univ - (μ.withDensity f).real univ))
  let F : Configuration α → ℝ≥0∞ := fun w => c * ∏ i, f (w.2 i)
  have hp (n : ℕ) : Measurable (fun x : Fin n → α => ∏ i, f (x i)) :=
    Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
  have hF : Measurable F := measurable_configuration_fun fun n =>
    measurable_const.mul (hp n)
  change intensityPoisson (μ.withDensity f) = (intensityPoisson μ).withDensity F
  refine Measure.ext fun s hs => ?_
  rw [withDensity_apply F hs, intensityPoisson_setLIntegral μ hs hF,
    ← setLIntegral_one (μ := intensityPoisson (μ.withDensity f)),
    intensityPoisson_setLIntegral (μ.withDensity f) hs measurable_const]
  simp only [setLIntegral_one]
  apply tsum_congr
  intro n
  rw [pi_withDensity_fin n μ hf, withDensity_apply _ (measurable_configuration_mk n hs)]
  change _ = _ * ∫⁻ x in _, c * (∏ i : Fin n, f (x i)) ∂Measure.pi (fun _ : Fin n => μ)
  rw [lintegral_const_mul c (hp n), ← mul_assoc]
  congr 1
  unfold fiberWeight c
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div, ← Real.exp_add]
  congr 3
  ring

theorem markedPoisson_count_law (rate : ℝ≥0) (P : Measure α) [IsProbabilityMeasure P] :
    (markedPoisson rate P).map (Sigma.fst : Configuration α → ℕ) = poissonMeasure rate := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply measurable_configuration_count (measurableSet_singleton n)]
  change markedPoisson rate P {w | w.1 = n} = (poissonPMF rate).toMeasure {n}
  rw [PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n)]
  simpa using markedPoisson_count_and_event rate P n (s := univ) MeasurableSet.univ

/-- The exact log likelihood ratio for a positive multiplicative change of
intensity, in the orientation used by the successful-window transfer. -/
theorem intensityPoisson_reverse_likelihood {original tilted : Measure α}
    [IsFiniteMeasure original] [IsFiniteMeasure tilted]
    {ℓ : α → ℝ} (hℓ : Measurable ℓ)
    (hintensity : original = tilted.withDensity (fun x => ENNReal.ofReal (Real.exp (-ℓ x)))) :
    intensityPoisson original =
      (intensityPoisson tilted).withDensity (fun w =>
        ENNReal.ofReal (Real.exp (-(∑ i, ℓ (w.2 i)) + (tilted.real univ - original.real univ)))) := by
  let f : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-ℓ x))
  have hf : Measurable f := (Real.continuous_exp.measurable.comp hℓ.neg).ennreal_ofReal
  haveI : IsFiniteMeasure (tilted.withDensity f) := hintensity ▸ inferInstanceAs (IsFiniteMeasure original)
  rw [hintensity, intensityPoisson_withDensity tilted hf]
  congr 1
  funext w
  rw [Real.exp_add, ENNReal.ofReal_mul (by positivity), neg_eq_neg_one_mul]
  rw [Finset.mul_sum]
  simp only [neg_one_mul, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  exact mul_comm _ _

/-- Multiplicative generating functional of a finite Poisson intensity.
The formula applies to any measurable mark factor of finite integral. -/
theorem intensityPoisson_generating (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ≥0∞} (hf : Measurable f) (hfinite : (∫⁻ a, f a ∂μ) ≠ ∞) :
    (∫⁻ w : Configuration α, ∏ i, f (w.2 i) ∂intensityPoisson μ) =
      ENNReal.ofReal (Real.exp ((∫⁻ a, f a ∂μ).toReal - μ.real univ)) := by
  let A := ∫⁻ a, f a ∂μ
  have hF : Measurable (fun w : Configuration α => ∏ i, f (w.2 i)) :=
    measurable_configuration_fun fun n => by
      change Measurable (fun x : Fin n → α => ∏ i, f (x i))
      exact Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
  rw [← setLIntegral_univ, intensityPoisson_setLIntegral μ MeasurableSet.univ hF]
  simp only [preimage_univ, Measure.restrict_univ]
  simp_rw [lintegral_fin_product _ _ _ (fun _ => hf), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  change (∑' n, fiberWeight μ n * A ^ n) =
    ENNReal.ofReal (Real.exp (A.toReal - μ.real univ))
  have hseries := (NormedSpace.expSeries_div_hasSum_exp ℝ A.toReal).mul_left
    (Real.exp (-μ.real univ))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at hseries
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal
        (Real.exp (-μ.real univ) * (A.toReal ^ n / n.factorial)) := by
      apply tsum_congr
      intro n
      have hpow : ENNReal.ofReal (A.toReal ^ n) = A ^ n := by
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfinite]
      rw [← hpow, fiberWeight, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n : ℕ => show 0 ≤ Real.exp (-μ.real univ) * (A.toReal ^ n / n.factorial)
          by positivity) hseries.summable, hseries.tsum_eq]
      congr 2
      ring

instance (μ : Measure α) [IsFiniteMeasure μ] : IsProbabilityMeasure (intensityPoisson μ) := by
  constructor
  have h := intensityPoisson_generating μ (f := fun _ => 1) measurable_const (by
    simp)
  simpa [measureReal_def] using h

#print axioms measurable_configuration_mk
#print axioms measurable_configuration_count
#print axioms measurable_configuration_fun
#print axioms markedPoisson_apply
#print axioms markedPoisson_count_and_event
#print axioms markedPoisson_conditioned
#print axioms markedPoisson_fixed_size_failure
#print axioms pi_withDensity_fin
#print axioms intensityPoisson_eq_marked
#print axioms intensityPoisson_withDensity
#print axioms markedPoisson_count_law
#print axioms intensityPoisson_reverse_likelihood
#print axioms intensityPoisson_generating

end GW.KMONL_5B
