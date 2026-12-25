import GW.LEANHALV.Comparison

/-! The one-sided raising direction can preserve the true pin in
both nontrivial cases of the adverse lower comparison. -/

namespace GW.LEANFULLA

open LeanHalv (direction psi psi_zero_of_cutoff)

private theorem short_cutoff_eq (y Δ ε : ℝ) (hε : 0 < ε) :
    (y-Δ/4) - (ε*Δ)*Real.log (Real.exp (-1/(4*ε))) = y := by
  rw [Real.log_exp]
  field_simp [hε.ne']
  ring

/-- When the center is left of the pin the cutoff is exactly the
center's level. Otherwise the adverse event forces the pin to lie
strictly before the direction's start. -/
theorem pinned_raising_direction_zero {F : ℝ → ℝ} {y y₀ Δ ε : ℝ}
    (hF : Monotone F) (hpin : F y₀ = y₀) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hadverse : F y ≤ y-Δ/4) :
    let η := if y < y₀ then Real.exp (-1/(4*ε)) else Real.exp (-1/ε)
    direction F (y-Δ/8) (y-Δ/4) (ε*Δ) η y₀ = 0 := by
  dsimp only
  split_ifs with hy
  · have hη : Real.exp (-1/(4*ε)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    have hv : (y-Δ/4) - (ε*Δ)*Real.log (Real.exp (-1/(4*ε))) ≤ F y₀ := by
      rw [short_cutoff_eq y Δ ε hε, hpin]
      exact hy.le
    simp [direction, psi_zero_of_cutoff (mul_pos hε hΔ) (Real.exp_pos _) hη hv]
  · have hp : F y₀ ≤ F y := hF (le_of_not_gt hy)
    rw [hpin] at hp
    have hlo : y₀ ≤ y-Δ/4 := hp.trans hadverse
    have hstart : ¬y-Δ/8 ≤ y₀ := by linarith
    simp [direction, hstart]

/-- The same shortened cutoff also ends the perturbation at the
right boundary whenever the boundary's fitted level reaches the center. -/
theorem pinned_left_raising_direction_zero_right {F : ℝ → ℝ} {y Δ ε tR t : ℝ}
    (hF : Monotone F) (hΔ : 0 < Δ) (hε : 0 < ε) (ht : tR ≤ t) (hR : y ≤ F tR) :
    direction F (y-Δ/8) (y-Δ/4) (ε*Δ) (Real.exp (-1/(4*ε))) t = 0 := by
  have hη : Real.exp (-1/(4*ε)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hv : (y-Δ/4) - (ε*Δ)*Real.log (Real.exp (-1/(4*ε))) ≤ F tR := by
    simpa only [short_cutoff_eq y Δ ε hε] using hR
  exact LeanHalv.direction_zero_right hF (mul_pos hε hΔ) ht
    (psi_zero_of_cutoff (mul_pos hε hΔ) (Real.exp_pos _) hη hv)

#print axioms pinned_raising_direction_zero
#print axioms pinned_left_raising_direction_zero_right

end GW.LEANFULLA
