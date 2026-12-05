import GW.LEANPRE2.Model
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth transport of the original compact inspection law. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace GW.LEANINT10

open LEANG1 LEANUNIF

noncomputable section

/-- Extend the positive event density without changing it on its support.
A global primitive then has a smooth inverse across both endpoints of the
unit quantile interval. -/
theorem smooth_compact_clock {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f)) :
    ∃ (e : ℝ ≃o ℝ) (g : ℝ → ℝ), ContDiff ℝ 2 e ∧ ContDiff ℝ 2 e.symm ∧
      EqOn e (cdf ν) (Icc a b) ∧ e a = 0 ∧ e b = 1 ∧
      ContDiff ℝ 2 g ∧ (∀ x, 0 < g x) ∧ EqOn g f (Icc a b) := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨a, left_mem_Icc.mpr hab.le⟩ hf.continuous.continuousOn
  let c := f t / 2
  have hc : 0 < c := half_pos (hpos t ht)
  let g (x : ℝ) := c + Real.smoothTransition ((f x - c) / c) * (f x - c)
  have hg : ContDiff ℝ 2 g := by
    apply contDiff_const.add
    exact (Real.smoothTransition.contDiff.comp ((hf.sub contDiff_const).div_const c)).mul
      (hf.sub contDiff_const)
  have hg_lower (x : ℝ) : c ≤ g x := by
    by_cases hx : c ≤ f x
    · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr hx))
    · dsimp [g]
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (le_of_not_ge hx)) hc.le), zero_mul, add_zero]
  have hgf : EqOn g f (Icc a b) := by
    intro x hx
    have hbnd : f t ≤ f x := hmin hx
    have hx' : 1 ≤ (f x - c) / c := (le_div_iff₀ hc).mpr (by dsimp [c]; linarith)
    simp [g, Real.smoothTransition.one_of_one_le hx']
  let F (s : ℝ) := ∫ x in a..s, g x
  have hF' (x : ℝ) : HasDerivAt F (g x) x := (hg.continuous.integral_hasStrictDerivAt a x).hasDerivAt
  have hF : ContDiff ℝ 2 F := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hF' x).differentiableAt, by simp, ?_⟩
    rw [show deriv F = g from funext fun x => (hF' x).deriv]
    exact hg.of_le (by decide)
  have hmono : StrictMono F := strictMono_of_hasDerivAt_pos hF' (fun x => hc.trans_le (hg_lower x))
  have hlinear : Monotone (fun x => F x - c*x) :=
    monotone_of_hasDerivAt_nonneg
      (fun x => (hF' x).sub ((hasDerivAt_id x).const_mul c))
      (fun x => by simpa using sub_nonneg.mpr (hg_lower x))
  have hsurj : Surjective F := by
    intro y
    let d := (|y - F 0| + 1) / c
    have hd : 0 < d := div_pos (by positivity) hc
    have hcd : c*d = |y - F 0| + 1 := by
      dsimp [d]
      field_simp
    have hleft := hlinear (show -d ≤ 0 by linarith)
    have hright := hlinear hd.le
    have hmem : y ∈ Icc (F (-d)) (F d) := by
      dsimp at hleft hright
      rw [mul_neg, hcd] at hleft
      rw [hcd] at hright
      exact ⟨by linarith [neg_abs_le (y - F 0)], by linarith [le_abs_self (y - F 0)]⟩
    obtain ⟨x, _, hxy⟩ := intermediate_value_Icc (show -d ≤ d by linarith)
      hF.continuous.continuousOn hmem
    exact ⟨x, hxy⟩
  let e := StrictMono.orderIsoOfSurjective F hmono hsurj
  have he : (e : ℝ → ℝ) = F := rfl
  have hQ' (y : ℝ) : HasDerivAt e.symm (g (e.symm y))⁻¹ y :=
    HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hF' (e.symm y))
      (hc.trans_le (hg_lower _)).ne' (Eventually.of_forall e.apply_symm_apply)
  have hQ₁ : ContDiff ℝ 1 e.symm := by
    apply contDiff_one_iff_deriv.2
    refine ⟨fun y => (hQ' y).differentiableAt, ?_⟩
    have h := (hg.continuous.comp e.symm.continuous).inv₀
      (fun y => (hc.trans_le (hg_lower (e.symm y))).ne')
    exact h.congr (fun y => (hQ' y).deriv.symm)
  have hQ : ContDiff ℝ 2 e.symm := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hQ' y).differentiableAt, by simp, ?_⟩
    have h := ((hg.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp hQ₁).inv
      (fun y => (hc.trans_le (hg_lower (e.symm y))).ne')
    rw [show deriv (e.symm : ℝ → ℝ) = (fun x => ((g ∘ e.symm) x)⁻¹) from
      funext fun y => (hQ' y).deriv]
    exact h
  obtain ⟨hFc, hFa, hFb, hFd⟩ := compact_event_cdf hab hf.continuous.continuousOn
    (fun x hx => (hpos x hx).le) ν hν
  have hzero : EqOn (fun x => F x - cdf ν x) (fun _ => 0) (Icc a b) := by
    have hcont : ContinuousOn (fun x => F x - cdf ν x) (Icc a b) :=
      hF.continuous.continuousOn.sub hFc
    have hderiv (x : ℝ) (hx : x ∈ interior (Icc a b)) :
        HasDerivWithinAt (fun x => F x - cdf ν x) 0 (interior (Icc a b)) x := by
      have hx' : x ∈ Ioo a b := by rwa [interior_Icc] at hx
      simpa [hgf (Ioo_subset_Icc_self hx')] using
        ((hF' x).sub (hFd x hx')).hasDerivWithinAt (s := interior (Icc a b))
    have hinc := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hcont hderiv
      (fun _ _ => le_rfl)
    have hdec := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont hderiv
      (fun _ _ => le_rfl)
    intro x hx
    have ha := left_mem_Icc.mpr hab.le
    have hax := le_antisymm (hdec ha hx hx.1) (hinc ha hx hx.1)
    simpa [F, hFa] using hax
  have hEq : EqOn e (cdf ν) (Icc a b) := fun x hx => sub_eq_zero.mp (hzero hx)
  exact ⟨e, g, he ▸ hF, hQ, hEq, (hEq (left_mem_Icc.mpr hab.le)).trans hFa,
    (hEq (right_mem_Icc.mpr hab.le)).trans hFb, hg, fun x => hc.trans_le (hg_lower x), hgf⟩

#print axioms smooth_compact_clock

end
end GW.LEANINT10
