import GW.LEANANN3.Bump
import GW.LEANUNIF.Annular
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Support

/-! A single smooth, normalized bump works at every annular radius. -/

open Set MeasureTheory
open scoped ContDiff

namespace GW.LEANINT9

/-- Normalize a one-sided bump on (1,2) and reflect it. The smooth even
extension agrees with the absolute-value parametrization in LEANUNIF. -/
theorem smooth_radial_bump :
    ∃ φ : ℝ → ℝ, LEANANN.RadialBump φ ∧
      ContDiff ℝ ∞ (fun x => φ |x|) ∧ (∫ x, φ |x|) = 1 := by
  let b : ContDiffBump (3/2 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let φ (x : ℝ) := b.normed volume x / 2
  have hz (x : ℝ) (hx : x ≤ 1 ∨ 2 ≤ x) : φ x = 0 := by
    have hd : b.rOut ≤ dist x (3/2 : ℝ) := by
      change (1/2 : ℝ) ≤ dist x (3/2)
      rw [Real.dist_eq, le_abs]
      rcases hx with h | h
      · right; linarith
      · left; linarith
    simp [φ, ContDiffBump.normed_def, b.zero_of_le_dist hd]
  have hc : ContDiff ℝ ∞ φ := b.contDiff_normed.div_const _
  have hφ : (∫ x, φ x) = 1/2 := by
    rw [show (∫ x, φ x) = (∫ x, b.normed volume x)/2 from integral_div _ _,
      b.integral_normed]
  have he (x : ℝ) : φ |x| = φ x + φ (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, hz (-x) (Or.inl (by linarith)), add_zero]
    · rw [abs_of_nonpos hx, hz x (Or.inl (by linarith)), zero_add]
  refine ⟨φ, ⟨hc.continuous, fun x => div_nonneg (b.nonneg_normed x) (by norm_num), hz, ?_⟩, ?_, ?_⟩
  · rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      hz x (by
        by_cases hl : x ≤ 1
        · exact Or.inl hl
        · exact Or.inr (le_of_not_ge (fun hr => hx ⟨lt_of_not_ge hl, hr⟩))))).trans hφ
  · simp_rw [he]
    exact hc.add (hc.comp contDiff_id.neg)
  · have hi : Integrable φ := b.integrable_normed.div_const _
    have hin := (Measure.measurePreserving_neg (volume : Measure ℝ))
    simp_rw [he]
    have hiNeg : Integrable (fun x => φ (-x)) := (hin.integrable_comp hi.aestronglyMeasurable).mpr hi
    calc
      _ = (∫ x, φ x) + ∫ x, φ (-x) := integral_add hi hiNeg
      _ = 1 := by rw [integral_neg_eq_self, hφ]; norm_num

#print axioms smooth_radial_bump

end GW.LEANINT9
