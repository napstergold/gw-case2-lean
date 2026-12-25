import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar Hellinger comparison in ESM (R8). -/

namespace GW.LEANFULLC

/-- The middle cell has true mass d and midpoint mass d + w/2.
Its squared Hellinger contribution controls the weighted error difference. -/
theorem midpoint_middle_energy_le {d w : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ d + w / 2) :
    w ^ 2 / (d + |w|) ≤ 16 * (Real.sqrt (d + w / 2) - Real.sqrt d) ^ 2 := by
  by_cases hzero : d + |w| = 0
  · rw [hzero, div_zero]
    positivity
  · have hden : 0 < d + |w| := lt_of_le_of_ne (add_nonneg hd (abs_nonneg w)) (Ne.symm hzero)
    have hsp := Real.sq_sqrt hp
    have hsd := Real.sq_sqrt hd
    let a := Real.sqrt (d + w / 2)
    let b := Real.sqrt d
    change a ^ 2 = _ at hsp
    change b ^ 2 = _ at hsd
    change _ ≤ 16 * (a - b) ^ 2
    have hsum : (a + b) ^ 2 ≤ 4 * (d + |w|) := by
      nlinarith [sq_nonneg (a - b), le_abs_self w, abs_nonneg w]
    have hdiff : (a - b) * (a + b) = w / 2 := by nlinarith
    apply (div_le_iff₀ hden).2
    calc
      w ^ 2 = 4 * ((a - b) * (a + b)) ^ 2 := by rw [hdiff]; ring
      _ = (4 * (a - b) ^ 2) * (a + b) ^ 2 := by ring
      _ ≤ (4 * (a - b) ^ 2) * (4 * (d + |w|)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring

#print axioms midpoint_middle_energy_le

end GW.LEANFULLC
