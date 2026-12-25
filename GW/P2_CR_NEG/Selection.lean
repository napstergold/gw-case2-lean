import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

namespace GW.P2_CR_NEG

open scoped BigOperators

/-- A genuinely different positive occupied probability gives a strict log gain
at the midpoint, the termwise step in comparing two maximizing fits. -/
theorem log_midpoint_strict_of_ne {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hne : p ≠ q) :
    (Real.log p + Real.log q) / 2 < Real.log ((p + q) / 2) := by
  have h := strictConcaveOn_log_Ioi.2 hp hq hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * q = (p + q) / 2 by ring] at h
  linarith

/-- Equal maximum log sums and feasible averaging force equality in every
occupied probability. -/
theorem occupied_probabilities_agree {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (heq : (∑ i, Real.log (p i)) = ∑ i, Real.log (q i))
    (hmax : (∑ i, Real.log ((p i + q i) / 2)) ≤ ∑ i, Real.log (p i)) :
    p = q := by
  classical
  by_contra hne
  have hdiff : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hdiff
  have hle (j : ι) (_ : j ∈ Finset.univ) :
      (Real.log (p j) + Real.log (q j)) / 2 ≤ Real.log ((p j + q j) / 2) := by
    by_cases hpq : p j = q j
    · rw [hpq, show (q j + q j) / 2 = q j by ring]
      linarith
    · exact (log_midpoint_strict_of_ne (hp j) (hq j) hpq).le
  have hlt := Finset.sum_lt_sum hle
    ⟨i, Finset.mem_univ i, log_midpoint_strict_of_ne (hp i) (hq i) hi⟩
  rw [← Finset.sum_div, Finset.sum_add_distrib] at hlt
  linarith only [hlt, hmax, heq]

/-- Common levels at two marked anchors sandwich all monotone interpolations. -/
theorem abs_sub_le_anchor_increment {α : Type*} [Preorder α] {f g : α → ℝ}
    (hf : Monotone f) (hg : Monotone g) {u x v : α} (hux : u ≤ x) (hxv : x ≤ v)
    (hu : f u = g u) (hv : f v = g v) :
    |f x - g x| ≤ f v - f u := by
  have hfxl := hf hux
  have hfxr := hf hxv
  have hgxl := hg hux
  have hgxr := hg hxv
  rw [← hu] at hgxl
  rw [← hv] at hgxr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms log_midpoint_strict_of_ne
#print axioms occupied_probabilities_agree
#print axioms abs_sub_le_anchor_increment

end GW.P2_CR_NEG
