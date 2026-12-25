import GW.LEANFULLB.FixedTruthReplacement

/-! Hellinger comparison for the two sample laws in S15.5. -/

open Function MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

variable {X : Type*} [MeasurableSpace X]

private noncomputable def modifiedDensity (p : X → ℝ) (R Z : Set X)
    (θ rate : ℝ) : X → ℝ := Rᶜ.indicator p +
  R.indicator (fun x => (1 - rate) * p x) + Z.indicator (fun x => θ * p x)

private theorem modifiedDensity_measurable {p : X → ℝ} (hp : Measurable p)
    {R Z : Set X} (hR : MeasurableSet R) (hZ : MeasurableSet Z) (θ rate : ℝ) :
    Measurable (modifiedDensity p R Z θ rate) :=
  ((hp.indicator hR.compl).add ((measurable_const.mul hp).indicator hR)).add
    ((measurable_const.mul hp).indicator hZ)

omit [MeasurableSpace X] in
private theorem modifiedDensity_nonneg {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (R Z : Set X) {θ rate : ℝ} (hθ : 0 ≤ θ) (hrate : rate ≤ 1) :
    ∀ x, 0 ≤ modifiedDensity p R Z θ rate x := fun x =>
  add_nonneg (add_nonneg (indicator_nonneg (fun i _ => hp i) x)
    (indicator_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr hrate) (hp i)) x))
    (indicator_nonneg (fun i _ => mul_nonneg hθ (hp i)) x)

private theorem withDensity_ofReal_weighted_indicator (ν : Measure X) {p : X → ℝ}
    (hp : Measurable p) {S : Set X} (hS : MeasurableSet S) {c : ℝ} (hc : 0 ≤ c) :
    ν.withDensity (ENNReal.ofReal ∘ S.indicator (fun x => c * p x)) =
      ENNReal.ofReal c • (ν.withDensity (ENNReal.ofReal ∘ p)).restrict S := by
  have heq : (ENNReal.ofReal ∘ S.indicator (fun x => c * p x)) =
      S.indicator (ENNReal.ofReal c • (ENNReal.ofReal ∘ p)) := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx, ENNReal.ofReal_mul hc]
  have hm : Measurable (ENNReal.ofReal ∘ p) := hp.ennreal_ofReal
  rw [heq, withDensity_indicator hS, withDensity_smul _ hm, restrict_withDensity hS]

private theorem modifiedDensity_law (ν : Measure X) {p : X → ℝ}
    (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x) {R Z : Set X}
    (hR : MeasurableSet R) (hZ : MeasurableSet Z) {θ rate : ℝ}
    (hθ : 0 ≤ θ) (hrate₀ : 0 ≤ rate) (hrate₁ : rate ≤ 1)
    (hlam : fixedTruthReplacementProbability (ν.withDensity (ENNReal.ofReal ∘ p))
        R Z (ENNReal.ofReal θ) = ENNReal.ofReal rate) :
    fixedTruthModified (ν.withDensity (ENNReal.ofReal ∘ p)) R Z (ENNReal.ofReal θ) =
      ν.withDensity (ENNReal.ofReal ∘ modifiedDensity p R Z θ rate) := by
  have hrate : 0 ≤ 1 - rate := sub_nonneg.mpr hrate₁
  have heq : (ENNReal.ofReal ∘ modifiedDensity p R Z θ rate) =
      (ENNReal.ofReal ∘ Rᶜ.indicator p) +
        (ENNReal.ofReal ∘ R.indicator (fun x => (1 - rate) * p x)) +
        (ENNReal.ofReal ∘ Z.indicator (fun x => θ * p x)) := by
    funext x
    simp only [modifiedDensity, comp_apply, Pi.add_apply]
    rw [ENNReal.ofReal_add, ENNReal.ofReal_add]
    · exact indicator_nonneg (fun y _ => hp₀ y) x
    · exact indicator_nonneg (fun y _ => mul_nonneg hrate (hp₀ y)) x
    · exact add_nonneg (indicator_nonneg (fun y _ => hp₀ y) x)
        (indicator_nonneg (fun y _ => mul_nonneg hrate (hp₀ y)) x)
    · exact indicator_nonneg (fun y _ => mul_nonneg hθ (hp₀ y)) x
  have hkeep := withDensity_ofReal_weighted_indicator ν hp hR.compl (c := 1) zero_le_one
  simp only [one_mul, ENNReal.ofReal_one, one_smul] at hkeep
  have hdm : Measurable (ENNReal.ofReal ∘ R.indicator (fun x => (1 - rate) * p x)) :=
    ((measurable_const.mul hp).indicator hR).ennreal_ofReal
  have hdz : Measurable (ENNReal.ofReal ∘ Z.indicator (fun x => θ * p x)) :=
    ((measurable_const.mul hp).indicator hZ).ennreal_ofReal
  rw [heq, withDensity_add_right _ hdz, withDensity_add_right _ hdm,
    hkeep, withDensity_ofReal_weighted_indicator ν hp hR hrate,
    withDensity_ofReal_weighted_indicator ν hp hZ hθ,
    fixedTruthModified, hlam, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hrate₀]

private theorem root_multiplier_sq {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    (√p - √(t * p)) ^ 2 ≤ (1 - t)^2 * p := by
  have hprod : 1 - t = (1 - √t) * (1 + √t) := by nlinarith [Real.sq_sqrt ht]
  have hroot : |1 - √t| ≤ |1 - t| := by
    rw [hprod, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + √t)]
    exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul ht, ← one_sub_mul, mul_pow, Real.sq_sqrt hp]
  apply mul_le_mul_of_nonneg_right _ hp
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hroot 2

private theorem modifiedDensity_hellinger (ν : Measure X) {p : X → ℝ}
    (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x) {R Z : Set X}
    (hR : MeasurableSet R) (hZ : MeasurableSet Z) (hd : Disjoint R Z) {θ rate : ℝ}
    (hθ : 0 ≤ θ) (hrate : rate ≤ 1) :
    let P := ν.withDensity (ENNReal.ofReal ∘ p)
    (∫⁻ x, ENNReal.ofReal ((√(p x) - √(modifiedDensity p R Z θ rate x))^2) ∂ν) ≤
      ENNReal.ofReal (rate^2) * P R + ENNReal.ofReal (θ^2) * P Z := by
  let a := R.indicator (fun x => ENNReal.ofReal (rate^2) * ENNReal.ofReal (p x))
  let b := Z.indicator (fun x => ENNReal.ofReal (θ^2) * ENNReal.ofReal (p x))
  have ha : Measurable a := (measurable_const.mul hp.ennreal_ofReal).indicator hR
  calc
    _ ≤ ∫⁻ x, (a x + b x) ∂ν := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ R
      · have hz : x ∉ Z := fun hz => Set.disjoint_left.mp hd hx hz
        simp [a, b, modifiedDensity, hx, hz, ← ENNReal.ofReal_mul (sq_nonneg rate)]
        have hh := root_multiplier_sq (hp₀ x) (sub_nonneg.mpr hrate)
        exact ENNReal.ofReal_le_ofReal (by simpa using hh)
      · by_cases hz : x ∈ Z
        · simp [a, b, modifiedDensity, hx, hz, ← ENNReal.ofReal_mul (sq_nonneg θ),
            ← add_mul, add_comm 1 θ]
          apply ENNReal.ofReal_le_ofReal
          convert root_multiplier_sq (hp₀ x) (show 0 ≤ 1 + θ by positivity) using 1 <;> ring
        · simp [a, b, modifiedDensity, hx, hz]
    _ = _ := by
      rw [lintegral_add_left ha]
      dsimp [a, b]
      rw [lintegral_indicator hR, lintegral_indicator hZ,
        lintegral_const_mul _ hp.ennreal_ofReal, lintegral_const_mul _ hp.ennreal_ofReal,
        withDensity_apply _ hR, withDensity_apply _ hZ]
      rfl

/-- The exact one-row budget gives a uniform bound over measurable events
of the original and modified samples. -/
theorem fixed_truth_replacement_event_bound (ν : Measure X) [SigmaFinite ν] {p : X → ℝ}
    (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x)
    [IsProbabilityMeasure (ν.withDensity (ENNReal.ofReal ∘ p))]
    {R Z : Set X} (hR : MeasurableSet R) (hZ : MeasurableSet Z) (hd : Disjoint R Z)
    {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) {S : Set (Fin n → X)} (hS : MeasurableSet S) :
    let P := ν.withDensity (ENNReal.ofReal ∘ p)
    let rate := θ / P.real R * P.real Z
    0 < P.real R → rate ≤ 1 →
    |(Measure.pi fun _ : Fin n => P).real S -
      (Measure.pi fun _ : Fin n => fixedTruthModified P R Z (ENNReal.ofReal θ)).real S| ≤
        2 * √((n : ℝ) * (rate^2 * P.real R + θ^2 * P.real Z)) := by
  dsimp only
  let P := ν.withDensity (ENNReal.ofReal ∘ p)
  let rate := θ / P.real R * P.real Z
  intro hPR hrate
  change 0 < P.real R at hPR
  change rate ≤ 1 at hrate
  have hPR₀ : P R ≠ 0 := fun hz => by simp [measureReal_def, hz] at hPR
  have hrate₀ : 0 ≤ rate := mul_nonneg (div_nonneg hθ hPR.le) ENNReal.toReal_nonneg
  have hlam : fixedTruthReplacementProbability P R Z (ENNReal.ofReal θ) = ENNReal.ofReal rate := by
    rw [fixedTruthReplacementProbability, show rate = θ / P.real R * P.real Z from rfl,
      ENNReal.ofReal_mul (div_nonneg hθ hPR.le), ENNReal.ofReal_div_of_pos hPR,
      measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P R),
      ENNReal.ofReal_toReal (measure_ne_top P Z)]
  have ha : fixedTruthReplacementProbability P R Z (ENNReal.ofReal θ) ≤ 1 := by
    rw [hlam, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hrate
  let q := modifiedDensity p R Z θ rate
  have hq : Measurable q := modifiedDensity_measurable hp hR hZ θ rate
  have hq₀ : ∀ x, 0 ≤ q x := modifiedDensity_nonneg hp₀ R Z hθ hrate
  have hQ : fixedTruthModified P R Z (ENNReal.ofReal θ) = ν.withDensity (ENNReal.ofReal ∘ q) :=
    modifiedDensity_law ν hp hp₀ hR hZ hθ hrate₀ hrate hlam
  let Γ := fixedTruthReplacement P R Z (ENNReal.ofReal θ)
  obtain ⟨hf, hs⟩ := fixed_truth_replacement_marginals P hR hPR₀ ha
  letI : IsProbabilityMeasure Γ := ⟨by
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
      using congrArg (fun P : Measure X => P univ) hf |>.trans (measure_univ (μ := P))⟩
  have hΓq : Γ.map Prod.snd = ν.withDensity (ENNReal.ofReal ∘ q) := hs.trans hQ
  letI : IsProbabilityMeasure (ν.withDensity (ENNReal.ofReal ∘ q)) :=
    hΓq ▸ isProbabilityMeasure_map measurable_snd.aemeasurable
  have hOne : (∫ x, (√(p x) - √(q x))^2 ∂ν) ≤ rate^2 * P.real R + θ^2 * P.real Z := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((hp.sqrt.sub hq.sqrt).pow_const 2).aestronglyMeasurable]
    have hbound := modifiedDensity_hellinger ν hp hp₀ hR hZ hd hθ hrate
    have hfin : ENNReal.ofReal (rate^2) * P R + ENNReal.ofReal (θ^2) * P Z ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P R),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P Z)⟩
    simpa only [q, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P R))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P Z)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), measureReal_def]
      using ENNReal.toReal_mono hfin hbound
  let νn := Measure.pi fun _ : Fin n => ν
  let pn := fun x : Fin n → X => ∏ i, p (x i)
  let qn := fun x : Fin n → X => ∏ i, q (x i)
  obtain ⟨hPn, hQn, hHn⟩ := fixed_truth_product_hellinger ν hp hq hp₀ hq₀ n
  letI : IsProbabilityMeasure (νn.withDensity (ENNReal.ofReal ∘ pn)) := hPn ▸ inferInstance
  letI : IsProbabilityMeasure (νn.withDensity (ENNReal.ofReal ∘ qn)) := hQn ▸ inferInstance
  have he := fixed_truth_hellinger_event_bound νn
    (Finset.measurable_prod _ fun i _ => hp.comp (measurable_pi_apply i) : Measurable pn)
    (Finset.measurable_prod _ fun i _ => hq.comp (measurable_pi_apply i) : Measurable qn)
    (fun x => Finset.prod_nonneg fun i _ => hp₀ (x i))
    (fun x => Finset.prod_nonneg fun i _ => hq₀ (x i)) hS
  rw [← hPn, ← hQn, ← hQ] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hHn.trans
    (mul_le_mul_of_nonneg_left hOne (Nat.cast_nonneg _)))) (by norm_num))

#print axioms fixed_truth_replacement_event_bound

end GW.LEANFULLB
