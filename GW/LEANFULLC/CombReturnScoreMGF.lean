import GW.LEANFULLC.CombReturnKernelMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Moments.SubGaussian

/-! The exponential bound for one oracle score in (S10.10). -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GW.LEANFULLC

private theorem exp_below_chord {c x : ℝ} (hc : 0 < c) (hx : |x| ≤ c) (a : ℝ) :
    Real.exp (a*x) ≤ Real.cosh (a*c) + ((Real.exp (a*c)-Real.exp (-(a*c)))/(2*c))*x := by
  let l := (c-x)/(2*c)
  let r := (c+x)/(2*c)
  have hl : 0 ≤ l := div_nonneg (by linarith only [(abs_le.1 hx).2]) (by positivity)
  have hr : 0 ≤ r := div_nonneg (by linarith only [(abs_le.1 hx).1]) (by positivity)
  have hs : l+r = 1 := by dsimp [l, r]; field_simp; ring
  have hc₁ : l * (-(a*c)) + r * (a*c) = a*x := by dsimp [l, r]; field_simp; ring
  have hc₂ : l * Real.exp (-(a*c)) + r * Real.exp (a*c) =
      Real.cosh (a*c) + ((Real.exp (a*c)-Real.exp (-(a*c)))/(2*c))*x := by
    rw [Real.cosh_eq]
    dsimp [l, r]
    field_simp
    ring
  simpa only [smul_eq_mul, hc₁, hc₂] using
    convexOn_exp.2 (mem_univ (-(a*c))) (mem_univ (a*c)) hl hr hs

private theorem subgaussian_of_centered_envelope {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {c : ℝ≥0} (hc : 0 < c) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ (c : ℝ))
    (h0 : (∫ ω, X ω ∂μ) = 0) : HasSubgaussianMGF X (c^2) μ := by
  have hcr : 0 < (c : ℝ) := by exact_mod_cast hc
  have hi : Integrable X μ := (integrable_const (c : ℝ)).mono' hX.aestronglyMeasurable
    (hb.mono fun _ hx => by simpa [Real.norm_eq_abs] using hx)
  have hE (a : ℝ) : Integrable (fun ω => Real.exp (a*X ω)) μ := by
    apply (integrable_const (Real.exp (|a| * c))).mono'
      (Real.measurable_exp.comp (measurable_const.mul hX)).aestronglyMeasurable
    filter_upwards [hb] with ω hω
    change ‖Real.exp (a*X ω)‖ ≤ Real.exp (|a| * c)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    calc
      a*X ω ≤ |a| * |X ω| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |a| * c := mul_le_mul_of_nonneg_left hω (abs_nonneg _)
  refine ⟨hE, fun a => ?_⟩
  let b := (Real.exp (a*c)-Real.exp (-(a*c)))/(2*c)
  calc
    mgf X μ a ≤ ∫ ω, Real.cosh (a*c) + b*X ω ∂μ :=
      integral_mono_ae (hE a) ((integrable_const _).add (hi.const_mul b))
        (hb.mono fun _ hω => exp_below_chord hcr hω a)
    _ = Real.cosh (a*c) := by
      rw [integral_add (integrable_const _) (hi.const_mul b), integral_const_mul, h0]
      simp
    _ ≤ Real.exp (((c^2 : ℝ≥0) : ℝ)*a^2/2) := by
      convert Real.cosh_le_exp_half_sq (a*c) using 2
      push_cast
      ring

/-- The oracle score has exponential moment at most
`exp (14^2*a^2/2)` under its conditional row law. -/
theorem comb_return_row_score_subgaussian {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {u : ℝ} (hu : u ∈ combCheckpointBand) :
    HasSubgaussianMGF (fun z : ℝ × Bool => combReturnScore z.2 u z.1)
      (14^2) (combReturnRowKernel D i u) := by
  letI := comb_return_row_markov h i
  apply subgaussian_of_centered_envelope (measurable_combReturnScore u)
    (by norm_num : (0 : ℝ≥0) < 14)
  · simpa using comb_return_row_score_bound h i hu
  · exact comb_return_row_score_centered h i hu

#print axioms comb_return_row_score_subgaussian

end GW.LEANFULLC
