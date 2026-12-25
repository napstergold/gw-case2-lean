import GW.LEANFULLA.ProfileLevels

/-! Integrate the derivative of an additive objective on a contracted level band. -/

open Set MeasureTheory
open scoped BigOperators Interval

noncomputable section

namespace GW.LEANFULLA

/-- Sum the fundamental-theorem-of-calculus identity across the fitted
coordinates. The indicators limit each derivative to its own fitted level. -/
theorem profile_sum_eq_integral {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    (obj score : Fin N → ℝ → ℝ) (fit : Fin N → ℝ)
    (hfit : ∀ i, fit i ∈ Icc a b)
    (hderiv : ∀ i x, x ∈ Icc a b → HasDerivAt (obj i) (score i x) x)
    (hcont : ∀ i, ContinuousOn (score i) (Icc a b)) :
    (∑ i, (obj i (fit i) - obj i a)) =
      ∫ x in a..b, ∑ i : Fin N, (Iic (fit i)).indicator (score i) x := by
  have hi (i : Fin N) : IntervalIntegrable (score i) volume a b :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ((hcont i).integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self))
  rw [intervalIntegral.integral_finset_sum (fun i _ =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hi i) |>.indicator measurableSet_Iic))]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Iic (fit i) = {x | x ≤ fit i} from rfl, intervalIntegral.integral_indicator (hfit i)]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [uIcc_of_le (hfit i).1] at hx
    exact hderiv i x ⟨hx.1,hx.2.trans (hfit i).2⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hfit i).1]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hi i)).mono_set
      (Ioc_subset_Ioc_right (hfit i).2)

#print axioms profile_sum_eq_integral

end GW.LEANFULLA
