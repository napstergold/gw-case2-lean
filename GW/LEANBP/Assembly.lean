import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Compact-design proof assembly

The inputs are the probability bounds at the interfaces between the manuscript's
lemmas, together with the Brownian coupling and law used after the uniform switch.
See attack_round4/LEANBP/BLUEPRINT.md for the obligations behind those interfaces.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace GW.LEANBP

variable {Ω Θ Fit : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]

/-- Every fit in the fiber has statistic at most the threshold. -/
def allBelow (fits : ℕ → Ω → Set Fit) (stat : ℕ → Fit → ℝ) (n : ℕ) (z : ℝ) : Set Ω :=
  {ω | ∀ F ∈ fits n ω, stat n F ≤ z}

/-- Some fit in the fiber has statistic at most the threshold. -/
def someBelow (fits : ℕ → Ω → Set Fit) (stat : ℕ → Fit → ℝ) (n : ℕ) (z : ℝ) : Set Ω :=
  {ω | ∃ F ∈ fits n ω, stat n F ≤ z}

/-- The retained cut and the uniform exterior bound give a 2ξ-oracle minimizer. -/
theorem oracle_near_minimizer {fitted oracle : ℝ → ℝ} {window : Set ℝ} {cut ξ : ℝ}
    (hcut : cut ∈ window)
    (lem_switch : ∀ s ∈ window, fitted cut ≤ fitted s)
    (prop_exterior : ∀ s ∈ window, |fitted s - oracle s| ≤ ξ) :
    ∀ s ∈ window, oracle cut ≤ oracle s + 2 * ξ := by
  intro s hs
  have hc := (abs_le.mp (prop_exterior cut hcut)).1
  have ht := (abs_le.mp (prop_exterior s hs)).2
  linarith [lem_switch s hs]

/-- Either oracle gap in Lemma 17 excludes a fitted cut from its comparison
interval. The oracle infima need not be attained. -/
theorem oracle_gap_excludes {fitted oracle : ℝ → ℝ} {window side : Set ℝ} {cut ξ : ℝ}
    (hcut : cut ∈ window)
    (lem_switch : ∀ s ∈ window, fitted cut ≤ fitted s)
    (prop_exterior : ∀ s ∈ window, |fitted s - oracle s| ≤ ξ)
    (hsubset : side ⊆ window)
    (hgap : 2 * ξ < sInf (oracle '' side) - sInf (oracle '' window)) :
    cut ∉ side := by
  intro hside
  have hside_bounded : BddBelow (oracle '' side) := by
    refine ⟨oracle cut - 2 * ξ, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    linarith [oracle_near_minimizer hcut lem_switch prop_exterior s (hsubset hs)]
  have hside_le := csInf_le hside_bounded (mem_image_of_mem oracle hside)
  have hwindow_le : oracle cut - 2 * ξ ≤ sInf (oracle '' window) := by
    refine le_csInf ⟨oracle cut, mem_image_of_mem oracle hcut⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    linarith [oracle_near_minimizer hcut lem_switch prop_exterior s hs]
  linarith

/-- Probability bookkeeping in the proof of the uniform switch, at a fixed threshold.
The two sign events are the positive oracle gap events with tolerances chosen
before the sample-size limit. The exceptional event combines the fitting balls,
strict window boundaries, separation, exterior transfer and nearby-coordinate tests. -/
theorem uniform_switch
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (fits : ℕ → Ω → Set Fit) (stat : ℕ → Fit → ℝ) (z : ℝ)
    (windowProb : ℕ → ℝ)
    (posGap negGap bad : ℝ → ℕ → ℕ → Set Ω)
    (some_measurable : ∀ n, MeasurableSet (someBelow fits stat n z))
    (lem_switch : ∀ ε R n, posGap ε R n \ bad ε R n ⊆ allBelow fits stat n z)
    (lem_switch_reflected : ∀ ε R n, negGap ε R n \ bad ε R n ⊆ (someBelow fits stat n z)ᶜ)
    (prop_oracle : ∀ ε > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      windowProb R - ε ≤ (P n).real (posGap ε R n) ∧
        1 - windowProb R - ε ≤ (P n).real (negGap ε R n))
    (prop_boundary_and_exceptions : ∀ ε > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      (P n).real (bad ε R n) ≤ ε) :
    ∀ ε > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      windowProb R - ε ≤ (P n).real (allBelow fits stat n z) ∧
        (P n).real (someBelow fits stat n z) ≤ windowProb R + ε := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [prop_oracle (ε / 2) hhalf, prop_boundary_and_exceptions (ε / 2) hhalf]
    with R hgap hbad
  filter_upwards [hgap, hbad] with n hnGap hnBad
  have hp := (le_measureReal_diff (μ := P n) (s₁ := posGap (ε / 2) R n)
    (s₂ := bad (ε / 2) R n)).trans (measureReal_mono (lem_switch (ε / 2) R n))
  have hm := (le_measureReal_diff (μ := P n) (s₁ := negGap (ε / 2) R n)
    (s₂ := bad (ε / 2) R n)).trans (measureReal_mono (lem_switch_reflected (ε / 2) R n))
  rw [measureReal_compl (some_measurable n), measureReal_univ_eq_one] at hm
  exact ⟨by linarith [hnGap.1], by linarith [hnGap.2]⟩

/-- Fix the window using its limiting sign probability and only then take n large. -/
theorem selected_cdf_limit
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (fits : ℕ → Ω → Set Fit) (stat : ℕ → Fit → ℝ) (chooseFit : ℕ → Ω → Fit)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, chooseFit n ω ∈ fits n ω)
    {z limit : ℝ} {windowProb : ℕ → ℝ}
    (lem_uniform : ∀ ε > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      windowProb R - ε ≤ (P n).real (allBelow fits stat n z) ∧
        (P n).real (someBelow fits stat n z) ≤ windowProb R + ε)
    (hwindow : Tendsto windowProb atTop (𝓝 limit)) :
    Tendsto (fun n => (P n).real {ω | stat n (chooseFit n ω) ≤ z}) atTop (𝓝 limit) := by
  have sandwich (n : ℕ) :
      (P n).real (allBelow fits stat n z) ≤ (P n).real {ω | stat n (chooseFit n ω) ≤ z} ∧
      (P n).real {ω | stat n (chooseFit n ω) ≤ z} ≤ (P n).real (someBelow fits stat n z) := by
    constructor
    · apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [hfit n] with ω hω hall
      exact hall _ hω
    · apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [hfit n] with ω hω hle
      exact ⟨_, hω, hle⟩
  rw [Metric.tendsto_atTop] at hwindow ⊢
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (lem_uniform (ε / 3) hthird)
  obtain ⟨R₁, hR₁⟩ := hwindow (ε / 3) hthird
  let R := max R₀ R₁
  have habs : |windowProb R - limit| < ε / 3 := by
    simpa only [Real.dist_eq] using hR₁ R (le_max_right _ _)
  have hclose := abs_lt.mp habs
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hR₀ R (le_max_left _ _))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hN n hn).1, (sandwich n).1, hclose.1],
    by linarith [(hN n hn).2, (sandwich n).2, hclose.2]⟩

/-- A whole-line unique minimizer belongs to every sufficiently large integer
window. On those windows it is also the only minimizer. -/
theorem eventually_eq_whole_argmin {score : ℝ → ℝ} {whole : ℝ} {window : ℕ → ℝ}
    (unique : ∀ s, score s ≤ score whole → s = whole)
    (hwindow : ∀ R : ℕ, ∀ s ∈ Icc (-(R : ℝ)) (R : ℝ), score (window R) ≤ score s) :
    ∀ᶠ R in atTop, window R = whole := by
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge |whole|
  refine eventually_atTop.mpr ⟨R₀, fun R hR => unique _ (hwindow R _ ?_)⟩
  have h : |whole| ≤ (R : ℝ) := hR₀.trans (by exact_mod_cast hR)
  exact ⟨(abs_le.mp h).1, (abs_le.mp h).2⟩

/-- Eventual agreement on coupled paths implies convergence of sign probabilities. -/
theorem window_sign_limit
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    {window : ℕ → Θ → ℝ} {whole : Θ → ℝ}
    (window_measurable : ∀ R, Measurable (window R)) (whole_measurable : Measurable whole)
    (localization : ∀ᵐ ω ∂Q, ∀ᶠ R in atTop, window R ω = whole ω) :
    Tendsto (fun R => Q.real {ω | 0 < window R ω}) atTop (𝓝 (Q.real {ω | 0 < whole ω})) := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (whole_measurable ((measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))))
    (fun R => window_measurable R ((measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))))
    (localization.mono fun _ hω => hω.mono fun _ hR => by simp only [mem_preimage, mem_Ioi, hR])
  exact (ENNReal.continuousAt_toReal (measure_ne_top Q _)).tendsto.comp h

/-- The manuscript's test level is the threshold for the normalized statistic.
The asymptotic proof uses n ≥ 2, so the normalization is positive. -/
theorem normalized_le_iff {n : ℕ} (hn : 2 ≤ n) (fit y₀ z : ℝ) :
    ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) * (fit - y₀) ≤ z ↔
      fit ≤ y₀ + (((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ))⁻¹ * z := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hnorm : 0 < ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hn') (Real.log_pos hn')) _
  rw [← le_div_iff₀' hnorm, sub_le_iff_le_add]
  simp only [div_eq_mul_inv, mul_comm, add_comm]

/-- Brownian scaling fixes the coefficient via its cube. -/
theorem chernoff_scale {σ j : ℝ} (hσ : 0 < σ) (hj : 0 < j) (variance : σ ^ 2 = 2 * j / 3) :
    (2 / σ) ^ (2 / 3 : ℝ) = (6 / j) ^ (1 / 3 : ℝ) := by
  have h : (2 / σ) ^ (2 : ℕ) = 6 / j := by
    rw [div_pow, variance]
    field_simp
    ring
  conv_lhs => rw [show (2 / 3 : ℝ) = (2 : ℕ) * (1 / 3 : ℝ) by norm_num,
    Real.rpow_mul (by positivity), Real.rpow_natCast, h]

/-- Quantile-to-original-time coefficient, using the diagonal change of density. -/
theorem original_scale {σ j f₀ k : ℝ} (hσ : 0 < σ) (hf₀ : 0 < f₀) (hk : 0 < k)
    (variance : σ ^ 2 = 2 * j / 3) (occupied_cell_reduction : j = k / f₀ ^ 2) :
    (2 / σ) ^ (2 / 3 : ℝ) = (6 * f₀ ^ 2 / k) ^ (1 / 3 : ℝ) := by
  rw [chernoff_scale hσ (by rw [occupied_cell_reduction]; positivity) variance,
    occupied_cell_reduction]
  apply congrArg (fun x : ℝ => x ^ (1 / 3 : ℝ))
  field_simp

/-- Brownian translation, scaling and reflection give the law of the whole-line
argmin as z minus the scaled Chernoff variable. Its positive sign is the
Chernoff CDF at z, using absence of an atom at the threshold. -/
theorem chernoff_sign
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    {whole : Θ → ℝ} {z c : ℝ} (hc : 0 < c) (whole_measurable : Measurable whole)
    (brownian_argmin_law : Q.map whole = ν.map (fun x => z - c * x)) :
    Q.real {ω | 0 < whole ω} = (ν.map (fun x => c * x)).real (Iic z) := by
  have hlt : ν (Iio (z / c)) = ν (Iic (z / c)) := by
    have hdisj : Disjoint (Iio (z / c)) {z / c} := by
      rw [Set.disjoint_left]
      intro a ha heq
      exact (ne_of_lt (show a < z / c from ha)) (mem_singleton_iff.mp heq)
    rw [← Iio_union_right, measure_union hdisj (measurableSet_singleton _),
      measure_singleton, add_zero]
  have affine : Measurable (fun x : ℝ => z - c * x) := by fun_prop
  have dilation : Measurable (fun x : ℝ => c * x) := by fun_prop
  unfold Measure.real
  change (Q (whole ⁻¹' Ioi 0)).toReal = _
  rw [← Measure.map_apply whole_measurable measurableSet_Ioi, brownian_argmin_law,
    Measure.map_apply affine measurableSet_Ioi, Measure.map_apply dilation measurableSet_Iic]
  have hpos : (fun x : ℝ => z - c * x) ⁻¹' Ioi 0 = Iio (z / c) := by
    ext x
    simp [lt_div_iff₀ hc, mul_comm x c, sub_pos]
  have hle : (fun x : ℝ => c * x) ⁻¹' Iic z = Iic (z / c) := by
    ext x
    simp [le_div_iff₀ hc, mul_comm x c]
  rw [hpos, hle, hlt]

/-- Theorem 1 (and the same assembly with k = k_adj for Theorem 2).
CDF convergence at every threshold for every measurable maximizing selection,
conditional on the manuscript interfaces and the law of the Brownian argmin.
The statistic uses the original time target and the original-scale coefficient. -/
theorem compact_design
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    (fits : ℕ → Ω → Set Fit) (fitValue : Fit → ℝ)
    (chooseFit : ℕ → Ω → Fit) (y₀ : ℝ)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, chooseFit n ω ∈ fits n ω)
    (hvalue : ∀ n, Measurable (fun ω => fitValue (chooseFit n ω)))
    {σ j f₀ k : ℝ} (hσ : 0 < σ) (hf₀ : 0 < f₀) (hk : 0 < k)
    (variance : σ ^ 2 = 2 * j / 3) (occupied_cell_reduction : j = k / f₀ ^ 2)
    (windowMin : ℝ → ℕ → Θ → ℝ) (wholeMin : ℝ → Θ → ℝ)
    (window_measurable : ∀ z R, Measurable (windowMin z R))
    (whole_measurable : ∀ z, Measurable (wholeMin z))
    (score : ℝ → Θ → ℝ → ℝ)
    (brownian_minimizers : ∀ z, ∀ᵐ ω ∂Q,
      (∀ s, score z ω s ≤ score z ω (wholeMin z ω) → s = wholeMin z ω) ∧
      (∀ R : ℕ, ∀ s ∈ Icc (-(R : ℝ)) (R : ℝ), score z ω (windowMin z R ω) ≤ score z ω s))
    (brownian_argmin_law : ∀ z,
      Q.map (wholeMin z) = ν.map (fun x => z - (2 / σ) ^ (2 / 3 : ℝ) * x))
    (lem_uniform :
      ∀ z ε, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop,
        let x := y₀ + (((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ))⁻¹ * z
        Q.real {ω | 0 < windowMin z R ω} - ε ≤ (P n).real (allBelow fits (fun _ => fitValue) n x) ∧
        (P n).real (someBelow fits (fun _ => fitValue) n x) ≤ Q.real {ω | 0 < windowMin z R ω} + ε) :
    let scaled := fun (n : ℕ) ω => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (fitValue (chooseFit n ω) - y₀)
    ∀ z, Tendsto (fun n => ((P n).map (scaled n)).real (Iic z)) atTop
      (𝓝 ((ν.map (fun x => (6 * f₀ ^ 2 / k) ^ (1 / 3 : ℝ) * x)).real (Iic z))) := by
  dsimp only
  intro z
  have hscale := original_scale hσ hf₀ hk variance occupied_cell_reduction
  have hsign := chernoff_sign Q ν (Real.rpow_pos_of_pos (by positivity) _)
    (whole_measurable z) (brownian_argmin_law z)
  rw [hscale] at hsign
  have localization : ∀ᵐ ω ∂Q, ∀ᶠ R in atTop, windowMin z R ω = wholeMin z ω :=
    (brownian_minimizers z).mono fun _ hs => eventually_eq_whole_argmin hs.1 hs.2
  have hwindow := window_sign_limit Q (window_measurable z) (whole_measurable z) localization
  rw [hsign] at hwindow
  let stat := fun (n : ℕ) (F : Fit) => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) * (fitValue F - y₀)
  have hnormalized : ∀ ε > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      Q.real {ω | 0 < windowMin z R ω} - ε ≤ (P n).real (allBelow fits stat n z) ∧
      (P n).real (someBelow fits stat n z) ≤ Q.real {ω | 0 < windowMin z R ω} + ε := by
    intro ε hε
    filter_upwards [lem_uniform z ε hε] with R hR
    filter_upwards [hR, eventually_ge_atTop (2 : ℕ)] with n hn h₂
    simpa only [allBelow, someBelow, stat, normalized_le_iff h₂] using hn
  refine (selected_cdf_limit P fits stat chooseFit hfit hnormalized hwindow).congr ?_
  intro n
  have hmeas : Measurable (fun ω => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (fitValue (chooseFit n ω) - y₀)) := measurable_const.mul ((hvalue n).sub measurable_const)
  simp only [Measure.real, Measure.map_apply hmeas measurableSet_Iic, preimage, mem_Iic, stat]

#print axioms oracle_near_minimizer
#print axioms oracle_gap_excludes
#print axioms uniform_switch
#print axioms selected_cdf_limit
#print axioms eventually_eq_whole_argmin
#print axioms window_sign_limit
#print axioms normalized_le_iff
#print axioms chernoff_scale
#print axioms original_scale
#print axioms chernoff_sign
#print axioms compact_design

end GW.LEANBP
