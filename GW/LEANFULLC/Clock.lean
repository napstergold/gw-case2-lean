import GW.LEANG1.Design
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! A positive continuous density gives a bi-Lipschitz probability clock. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLC

/-- Extend the density by its endpoint values. The primitive then has a
continuously differentiable inverse even at the two endpoints of the support. -/
theorem continuous_compact_clock {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {c : ℝ≥0} (hc : 0 < c)
    (hfloor : ∀ x ∈ Icc a b, (c : ℝ) ≤ f x)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f)) :
    ∃ (e : ℝ ≃o ℝ) (g : ℝ → ℝ) (K : ℝ≥0),
      EqOn e (cdf ν) (Icc a b) ∧ e a = 0 ∧ e b = 1 ∧
      Continuous g ∧ EqOn g f (Icc a b) ∧ (∀ x, (c : ℝ) ≤ g x ∧ g x ≤ K) ∧
      (∀ x, HasDerivAt e (g x) x) ∧
      (∀ y, HasDerivAt e.symm (g (e.symm y))⁻¹ y) ∧
      LipschitzWith K e ∧ LipschitzWith c⁻¹ e.symm := by
  have hc' : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  let g (x : ℝ) := f (projIcc a b hab.le x)
  have hg : Continuous g := hf.restrict.comp continuous_projIcc
  have hgf : EqOn g f (Icc a b) := by
    intro x hx
    simp [g, projIcc_of_mem hab.le hx]
  have hg_floor (x : ℝ) : (c : ℝ) ≤ g x := hfloor _ (projIcc a b hab.le x).property
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let K : ℝ≥0 := ⟨max 0 B, le_max_left _ _⟩
  have hg_cap (x : ℝ) : g x ≤ (K : ℝ) := by
    have h := hB _ (projIcc a b hab.le x).property
    change ‖g x‖ ≤ B at h
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_right _ _))
  let F (t : ℝ) := ∫ x in a..t, g x
  have hF' (x : ℝ) : HasDerivAt F (g x) x := (hg.integral_hasStrictDerivAt a x).hasDerivAt
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF' x).continuousAt
  have hmono : StrictMono F := strictMono_of_hasDerivAt_pos hF' (fun x => hc'.trans_le (hg_floor x))
  have hlinear : Monotone (fun x => F x - (c : ℝ) * x) :=
    monotone_of_hasDerivAt_nonneg
      (fun x => (hF' x).sub ((hasDerivAt_id x).const_mul (c : ℝ)))
      (fun x => by simpa using sub_nonneg.mpr (hg_floor x))
  have hsurj : Surjective F := by
    intro y
    let d := (|y - F 0| + 1) / (c : ℝ)
    have hd : 0 < d := div_pos (by positivity) hc'
    have hcd : (c : ℝ) * d = |y - F 0| + 1 := by
      dsimp [d]
      field_simp
    have hleft := hlinear (show -d ≤ 0 by linarith)
    have hright := hlinear hd.le
    dsimp at hleft hright
    rw [mul_neg, hcd] at hleft
    rw [hcd] at hright
    have hmem : y ∈ Icc (F (-d)) (F d) :=
      ⟨by linarith [neg_abs_le (y - F 0)], by linarith [le_abs_self (y - F 0)]⟩
    obtain ⟨x, _, hxy⟩ := intermediate_value_Icc (show -d ≤ d by linarith)
      hF.continuousOn hmem
    exact ⟨x, hxy⟩
  let e := hmono.orderIsoOfSurjective F hsurj
  have he' (x : ℝ) : HasDerivAt e (g x) x := hF' x
  have hQ' (y : ℝ) : HasDerivAt e.symm (g (e.symm y))⁻¹ y :=
    HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (he' (e.symm y))
      (hc'.trans_le (hg_floor _)).ne' (Eventually.of_forall e.apply_symm_apply)
  obtain ⟨hFc, hFa, hFb, hFd⟩ := LEANG1.compact_event_cdf hab hf
    (fun x hx => hc'.le.trans (hfloor x hx)) ν hν
  have hzero : EqOn (fun x => F x - cdf ν x) (fun _ => 0) (Icc a b) := by
    have hcont := hF.continuousOn.sub hFc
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
  refine ⟨e, g, K, hEq, (hEq (left_mem_Icc.mpr hab.le)).trans hFa,
    (hEq (right_mem_Icc.mpr hab.le)).trans hFb, hg, hgf,
    fun x => ⟨hg_floor x, hg_cap x⟩, he', hQ', ?_, ?_⟩
  · apply lipschitzWith_of_nnnorm_deriv_le (fun x => (he' x).differentiableAt)
    intro x
    rw [(he' x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
      abs_of_nonneg (hc'.le.trans (hg_floor x))]
    exact hg_cap x
  · apply lipschitzWith_of_nnnorm_deriv_le (fun y => (hQ' y).differentiableAt)
    intro y
    rw [(hQ' y).deriv, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_inv, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (hc'.le.trans (hg_floor _)))]
    exact (inv_le_inv₀ (hc'.trans_le (hg_floor _)) hc').mpr (hg_floor _)

#print axioms continuous_compact_clock

end GW.LEANFULLC
