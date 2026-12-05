import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-window exterior transfer from the three data-only prefix envelopes. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANP13

/-- The three rate powers appearing in the fixed-window expectation bound vanish. -/
theorem exterior_rate_tendsto {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {α A B C : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun n => A * L n ^ (-(1 / 3 + α)) +
      B * L n ^ (-(1 / 3 + α / 2)) + C * L n ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  have h₁ := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 3 + α)).comp hL
  have h₂ := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 3 + α / 2)).comp hL
  have h₃ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hL
  have hA : Tendsto (fun _ : ℕ => A) atTop (𝓝 A) := tendsto_const_nhds
  have hB : Tendsto (fun _ : ℕ => B) atTop (𝓝 B) := tendsto_const_nhds
  have hC : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
  simpa only [mul_zero, add_zero] using ((hA.mul h₁).add (hB.mul h₂)).add (hC.mul h₃)

/-- The raw prefix expectation scales in Proposition 13, after substituting
`h = r L^(1/3)` and `b = r L^α`. Fixed fitting-ball multipliers can be
included in the corresponding constants. -/
theorem exterior_rate_scaling {n r L q α : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hq : 0 ≤ q) (hnorm : n * r ^ 3 * L = 1) :
    let h := r * L ^ (1 / 3 : ℝ)
    let b := r * L ^ α
    n * r * (q * r) * h ^ 2 / b = q * L ^ (-(1 / 3 + α)) ∧
    r * Real.sqrt (n * (q * r) * h / b) = Real.sqrt q * L ^ (-(1 / 3 + α / 2)) ∧
    r * Real.sqrt (n * (q * r)) = Real.sqrt q * L ^ (-(1 / 2 : ℝ)) := by
  dsimp only
  have hn : n * r ^ 3 = 1 / L := (eq_div_iff hL.ne').mpr hnorm
  have hb : 0 < L ^ α := Real.rpow_pos_of_pos hL _
  have square_root_scale (z : ℝ) : r * Real.sqrt z = Real.sqrt (r ^ 2 * z) := by
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hpow (u : ℝ) : L ^ u / L = L ^ (u - 1) := by
    rw [Real.rpow_sub hL, Real.rpow_one]
  have hroot (u : ℝ) : Real.sqrt (q * L ^ u) = Real.sqrt q * L ^ (u / 2) := by
    rw [Real.sqrt_mul hq, Real.sqrt_eq_rpow (L ^ u), ← Real.rpow_mul hL.le]
    ring
  constructor
  · calc
      _ = q * ((n * r ^ 3) * ((L ^ (1 / 3 : ℝ)) ^ (2 : ℕ) / L ^ α)) := by
        field_simp [hr.ne', hb.ne']; ring_nf
      _ = q * (L ^ ((1 / 3 : ℝ) * 2 - α) / L) := by
        rw [hn, ← Real.rpow_mul_natCast hL.le, ← Real.rpow_sub hL]
        ring
      _ = _ := by
        rw [hpow, show (1 / 3 : ℝ) * 2 - α - 1 = -(1 / 3 + α) by ring]
  constructor
  · rw [square_root_scale]
    calc
      _ = Real.sqrt (q * ((L ^ (1 / 3 : ℝ) / L ^ α) / L)) := by
        congr 1
        calc
          _ = q * ((n * r ^ 3) * (L ^ (1 / 3 : ℝ) / L ^ α)) := by
            field_simp [hr.ne', hb.ne']; ring_nf
          _ = _ := by rw [hn]; ring
      _ = _ := by
        rw [← Real.rpow_sub hL, hpow, hroot,
          show ((1 / 3 : ℝ) - α - 1) / 2 = -(1 / 3 + α / 2) by ring]
  · rw [square_root_scale]
    calc
      _ = Real.sqrt (q * (1 / L)) := by
        congr 1
        calc
          _ = q * (n * r ^ 3) := by ring
          _ = _ := by rw [hn]
      _ = _ := by rw [one_div, ← Real.rpow_neg_one, hroot]; norm_num

/-- A single measurable, fit-independent envelope controls all admissible
fits and all cuts in the fixed window. The three random terms are the near
quadratic, near centered linear and fixed-remote centered envelopes. -/
theorem fixed_window_exterior_majorant {Ω Fit : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (admissible : ℕ → Ω → Fit → Prop) (window : Set ℝ)
    (fitted : ℕ → Ω → Fit → ℝ → ℝ) (oracle : ℕ → Ω → ℝ → ℝ)
    (D : ℕ → ℝ≥0∞) (Q N R : ℕ → Ω → ℝ≥0∞)
    (hQ : ∀ n, Measurable (Q n)) (hN : ∀ n, Measurable (N n))
    (hR : ∀ n, Measurable (R n))
    (hle : ∀ n ω f, admissible n ω f → ∀ s ∈ window,
      ENNReal.ofReal |fitted n ω f s - oracle n ω s| ≤ D n + Q n ω + N n ω + R n ω)
    (budget : ℕ → ℝ≥0∞)
    (hbudget : ∀ n, D n + (∫⁻ ω, Q n ω ∂μ) + (∫⁻ ω, N n ω ∂μ) +
      (∫⁻ ω, R n ω ∂μ) ≤ budget n)
    (hlim : Tendsto budget atTop (𝓝 0)) :
    ∃ M : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (M n)) ∧
      (∀ n ω f, admissible n ω f → ∀ s ∈ window,
        ENNReal.ofReal |fitted n ω f s - oracle n ω s| ≤ M n ω) ∧
      (∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ∞ →
        Tendsto (fun n => μ {ω | ε ≤ M n ω}) atTop (𝓝 0)) := by
  let M : ℕ → Ω → ℝ≥0∞ := fun n ω => D n + Q n ω + N n ω + R n ω
  have hM (n : ℕ) : Measurable (M n) :=
    ((measurable_const.add (hQ n)).add (hN n)).add (hR n)
  have hmean (n : ℕ) : ∫⁻ ω, M n ω ∂μ ≤ budget n := by
    change (∫⁻ ω, ((D n + Q n ω) + N n ω) + R n ω ∂μ) ≤ budget n
    rw [lintegral_add_left ((measurable_const.add (hQ n)).add (hN n)),
      lintegral_add_left (measurable_const.add (hQ n)), lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one]
    exact hbudget n
  refine ⟨M, hM, hle, ?_⟩
  intro ε hε hεtop
  have hbound n : μ {ω | ε ≤ M n ω} ≤ budget n / ε :=
    (meas_ge_le_lintegral_div (hM n).aemeasurable hε hεtop).trans
      (ENNReal.div_le_div_right (hmean n) ε)
  have hdiv : Tendsto (fun n => budget n / ε) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using ENNReal.Tendsto.mul_const hlim (Or.inr (ENNReal.inv_ne_top.mpr hε))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
    (fun _ => zero_le _) hbound

/-- Fixed-window assembly with the manuscript's rate budget. The bounds
on the deterministic tilt and the three envelopes are inputs. -/
theorem fixed_window_exterior_majorant_of_rates {Ω Fit : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (admissible : ℕ → Ω → Fit → Prop) (window : Set ℝ)
    (fitted : ℕ → Ω → Fit → ℝ → ℝ) (oracle : ℕ → Ω → ℝ → ℝ)
    (D : ℕ → ℝ≥0∞) (Q N R : ℕ → Ω → ℝ≥0∞)
    (hQ : ∀ n, Measurable (Q n)) (hN : ∀ n, Measurable (N n))
    (hR : ∀ n, Measurable (R n))
    (hle : ∀ n ω f, admissible n ω f → ∀ s ∈ window,
      ENNReal.ofReal |fitted n ω f s - oracle n ω s| ≤ D n + Q n ω + N n ω + R n ω)
    {L : ℕ → ℝ} {α A B C : ℝ} (hL : Tendsto L atTop atTop) (hα : 0 ≤ α)
    (hbudget : ∀ n, D n + (∫⁻ ω, Q n ω ∂μ) + (∫⁻ ω, N n ω ∂μ) + (∫⁻ ω, R n ω ∂μ) ≤
      ENNReal.ofReal (A * L n ^ (-(1 / 3 + α)) +
        B * L n ^ (-(1 / 3 + α / 2)) + C * L n ^ (-(1 / 2 : ℝ)))) :
    ∃ M : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (M n)) ∧
      (∀ n ω f, admissible n ω f → ∀ s ∈ window,
        ENNReal.ofReal |fitted n ω f s - oracle n ω s| ≤ M n ω) ∧
      (∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ∞ →
        Tendsto (fun n => μ {ω | ε ≤ M n ω}) atTop (𝓝 0)) := by
  apply fixed_window_exterior_majorant μ admissible window fitted oracle D Q N R hQ hN hR
    hle _ hbudget
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (exterior_rate_tendsto hL hα)

#print axioms exterior_rate_tendsto
#print axioms exterior_rate_scaling
#print axioms fixed_window_exterior_majorant
#print axioms fixed_window_exterior_majorant_of_rates

end GW.LEANP13
