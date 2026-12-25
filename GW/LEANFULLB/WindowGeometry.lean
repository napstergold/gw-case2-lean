import GW.LEANFULLB.WindowScales

/-! A separated finite grid of window centers inside a fixed interval. -/

open Filter Set
open scoped Topology

namespace GW.LEANFULLB

noncomputable def windowCount (l u : ℝ) (n : ℕ) : ℕ :=
  ⌊((u-l)/3) * (n : ℝ) ^ (1/12 : ℝ)⌋₊

noncomputable def windowCenter (l : ℝ) (n : ℕ) (j : ℕ) : ℝ :=
  l + (3 * (n : ℝ) ^ (-(1/12) : ℝ)) * j

/-- The evenly spaced centers stay inside the chosen interval, their
number grows at the required power, and their separation makes the
retained mark regions disjoint. -/
theorem eventually_window_geometry {l u ε : ℝ} (hlu : l < u) :
    ∀ᶠ n : ℕ in atTop,
      let h := ε * cubeRate n
      let D := (n : ℝ) ^ (-(1/12) : ℝ)
      let m := windowCount l u n
      let a := fun j : Fin m => windowCenter l n j
      ((u-l)/6) * (n : ℝ) ^ (1/12 : ℝ) ≤ (m : ℝ) ∧
      (∀ j, a j ∈ Icc l u) ∧ Pairwise fun i j => D + 4*h < |a i - a j| := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hx := (tendsto_rpow_atTop (by norm_num : 0 < (1/12 : ℝ))).comp hNat
  have hlu₀ : 0 < u-l := sub_pos.mpr hlu
  have hsize := (Tendsto.const_mul_atTop (by positivity : 0 < (u-l)/3) hx).eventually_ge_atTop 2
  have hratio := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4 : ℝ))).comp hNat).const_mul ε
  simp only [mul_zero] at hratio
  filter_upwards [hNat.eventually_gt_atTop 0, hsize,
    hratio.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)] with n hn hlarge hsmall
  dsimp only [Function.comp_apply] at hn hlarge hsmall
  let D := (n : ℝ) ^ (-(1/12) : ℝ)
  let x := (n : ℝ) ^ (1/12 : ℝ)
  let R := ((u-l)/3) * x
  have hD : 0 < D := Real.rpow_pos_of_pos hn _
  have hR : 0 ≤ R := by positivity
  have hDx : D * x = 1 := by
    dsimp only [D, x]
    rw [← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero]
  have hfloor := Nat.floor_le hR
  have habove := Nat.lt_floor_add_one R
  have hwidth : (3*D) * R = u-l := by
    change (3*D) * (((u-l)/3) * x) = u-l
    calc
      _ = (u-l) * (D*x) := by ring
      _ = u-l := by rw [hDx, mul_one]
  have hscale : ε * cubeRate n = D * (ε * (n : ℝ) ^ (-(1/4) : ℝ)) := by
    unfold cubeRate D
    rw [mul_left_comm, ← Real.rpow_add hn]
    congr 2
    norm_num
  have hmargin : D + 4 * (ε * cubeRate n) < 3*D := by
    rw [hscale]
    have hmul := mul_lt_mul_of_pos_left hsmall hD
    linarith
  refine ⟨?_, ?_, ?_⟩
  · change ((u-l)/6) * x ≤ (⌊R⌋₊ : ℝ)
    change 2 ≤ R at hlarge
    linarith only [show ((u-l)/6)*x = R/2 by dsimp [R]; ring, hlarge, habove]
  · intro j
    change l + (3*D) * j.val ∈ Icc l u
    have hj : (j.val : ℝ) ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast j.isLt.le
    have hjR := mul_le_mul_of_nonneg_left (hj.trans hfloor) (by positivity : 0 ≤ 3*D)
    exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩
  · intro i j hij
    change D + 4 * (ε * cubeRate n) <
      |(l + (3*D) * i.val) - (l + (3*D) * j.val)|
    apply hmargin.trans_le
    have hv : i.val ≠ j.val := fun he => hij (Fin.ext he)
    rcases lt_or_gt_of_ne hv with h | h
    · have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt h)
      have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3*D)
      rw [abs_sub_comm]
      exact (show 3*D ≤ (l + (3*D) * j.val) - (l + (3*D) * i.val) by linarith).trans (le_abs_self _)
    · have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt h)
      have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3*D)
      exact (show 3*D ≤ (l + (3*D) * i.val) - (l + (3*D) * j.val) by linarith).trans (le_abs_self _)

#print axioms eventually_window_geometry

end GW.LEANFULLB
