import GW.LEANC3.Score
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The middle-mark weight is a divided difference when the fitted
first and second visits lie in their separated ranges. -/

open MeasureTheory Set
open GW.LEANK1B (dividedDifference dividedDifference_secant)

namespace GW.LEANFULLC

noncomputable section

private def earlyScoreProfile (x : ℝ) : ℝ :=
  (1-x)*Real.smoothTransition (4*x-2)

private theorem earlyScoreProfile_smooth : ContDiff ℝ 3 earlyScoreProfile := by
  unfold earlyScoreProfile
  exact (contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

private theorem earlyScoreProfile_secant {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hx' : x ≤ 1/2) (hy' : 3/4 ≤ y) :
    dividedDifference (deriv earlyScoreProfile) x y = (1-y)/(y-x) := by
  have hh := earlyScoreProfile_smooth
  have hg : Continuous (deriv earlyScoreProfile) := by
    simpa only [iteratedDeriv_one] using hh.continuous_iteratedDeriv 1 (by decide)
  have hs := dividedDifference_secant hg
    (fun z _ => (hh.differentiable (by decide) z).hasDerivAt) hx hy
  have h₀ : earlyScoreProfile x = 0 := by
    rw [earlyScoreProfile, Real.smoothTransition.zero_of_nonpos (by linarith only [hx']), mul_zero]
  have h₁ : earlyScoreProfile y = 1-y := by
    rw [earlyScoreProfile, Real.smoothTransition.one_of_one_le (by linarith only [hy']), mul_one]
  rw [h₀,h₁,sub_zero] at hs
  have hd : 0 < y-x := by linarith only [hx',hy']
  exact (eq_div_iff hd.ne').2 (by simpa only [mul_comm] using hs.symm)

/-- A uniform bound on the fitted middle-mark integrals using only
joint threshold discrepancies on the two separated ranges. -/
theorem comb_early_score_discrepancy :
    ∃ A > (0:ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      {X Y : Ω → ℝ}, Measurable X → Measurable Y →
      (∀ w, X w ∈ Icc 0 1) → (∀ w, Y w ∈ Icc 0 1) →
      (∀ᵐ w ∂μ, X w ≤ 1/2 ∧ 3/4 ≤ Y w) →
      (∀ᵐ w ∂ν, X w ≤ 1/2 ∧ 3/4 ≤ Y w) →
      ∀ {B : ℝ}, 0 ≤ B →
      (∀ t u : ℝ, |μ.real {w | t ≤ X w ∧ u ≤ Y w} -
        ν.real {w | t ≤ X w ∧ u ≤ Y w}| ≤ B) →
      |(∫ w, (1-Y w)/(Y w-X w) ∂μ) - (∫ w, (1-Y w)/(Y w-X w) ∂ν)| ≤ A*B := by
  let φ := earlyScoreProfile
  let g := iteratedDeriv 1 φ
  let g' := iteratedDeriv 2 φ
  let g'' := iteratedDeriv 3 φ
  have hφ := earlyScoreProfile_smooth
  have hg : Continuous g := hφ.continuous_iteratedDeriv 1 (by decide)
  have hg' : Continuous g' := hφ.continuous_iteratedDeriv 2 (by decide)
  have hg'' : Continuous g'' := hφ.continuous_iteratedDeriv 3 (by decide)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hg'.continuousOn
  obtain ⟨E,hE⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hg''.continuousOn
  let M := 1+max 0 (max C (max D E))
  have hM : 0 < M := by dsimp only [M]; linarith only [le_max_left 0 (max C (max D E))]
  have hmax : max C (max D E) ≤ M := by
    dsimp only [M]
    linarith only [le_max_right 0 (max C (max D E))]
  have hCM : C ≤ M := (le_max_left _ _).trans hmax
  have hDM : D ≤ M := (le_max_left D E).trans ((le_max_right C _).trans hmax)
  have hEM : E ≤ M := (le_max_right D E).trans ((le_max_right C _).trans hmax)
  have hd (x : ℝ) : HasDerivAt g (g' x) x := by
    simpa only [g, g', iteratedDeriv_succ (n := 1)] using
      (hφ.differentiable_iteratedDeriv 1 (by decide) x).hasDerivAt
  have hd' (x : ℝ) : HasDerivAt g' (g'' x) x := by
    simpa only [g', g'', iteratedDeriv_succ (n := 2)] using
      (hφ.differentiable_iteratedDeriv 2 (by decide) x).hasDerivAt
  refine ⟨4*M, by positivity, ?_⟩
  intro Ω _ μ ν _ _ X Y hX hY hxr hyr hsμ hsν B hB hxy
  have h0 : |μ.real univ-ν.real univ| ≤ B := by
    simpa only [show ∀ w, 0 ≤ X w from fun w => (hxr w).1,
      show ∀ w, 0 ≤ Y w from fun w => (hyr w).1, and_self, Set.setOf_true] using hxy 0 0
  have hx (t : ℝ) : |μ.real {w | t ≤ X w}-ν.real {w | t ≤ X w}| ≤ B := by
    simpa only [show ∀ w, 0 ≤ Y w from fun w => (hyr w).1, and_true] using hxy t 0
  have hy (u : ℝ) : |μ.real {w | u ≤ Y w}-ν.real {w | u ≤ Y w}| ≤ B := by
    simpa only [show ∀ w, 0 ≤ X w from fun w => (hxr w).1, true_and] using hxy 0 u
  have ha {κ : Measure Ω} (hs : ∀ᵐ w ∂κ, X w ≤ 1/2 ∧ 3/4 ≤ Y w) :
      (∫ w, dividedDifference g (X w) (Y w) ∂κ) = ∫ w, (1-Y w)/(Y w-X w) ∂κ := by
    apply integral_congr_ae
    filter_upwards [hs] with w hw
    simpa only [g, φ, iteratedDeriv_one] using earlyScoreProfile_secant (hxr w) (hyr w) hw.1 hw.2
  have h := LEANC3.divided_difference_of_threshold_rectangles μ ν hX hY hxr hyr
    hg hg' hg'' (fun x _ => hd x) (fun x _ => hd' x) hM.le hB
    (fun x hx => (by simpa only [Real.norm_eq_abs] using hC x hx : |g x| ≤ C).trans hCM)
    (fun x hx => (by simpa only [Real.norm_eq_abs] using hD x hx : |g' x| ≤ D).trans hDM)
    (fun x hx => (by simpa only [Real.norm_eq_abs] using hE x hx : |g'' x| ≤ E).trans hEM)
    h0 hx hy (fun t => hxy t.1 t.2)
  rw [ha hsμ, ha hsν] at h
  exact h.trans_eq (by ring)

#print axioms comb_early_score_discrepancy

end

end GW.LEANFULLC
