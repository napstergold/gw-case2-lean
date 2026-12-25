import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The peak bound used for (R2) in the Lipschitz case of Theorem 9. -/

open MeasureTheory Set

namespace GW.LEANFULLC

/-- A Lipschitz row of height at most K has squared peak at most
4K times its mass. The bound also applies to a peak at an endpoint. -/
theorem lipschitz_row_peak_sq_le_integral {g : ℝ → ℝ} {x K : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hK : 0 < K)
    (hg : IntegrableOn g (Icc (0 : ℝ) 1))
    (hnonneg : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ g y)
    (hbound : g x ≤ K)
    (hlip : ∀ y ∈ Icc (0 : ℝ) 1, |g y - g x| ≤ K * |y - x|) :
    g x ^ 2 ≤ 4 * K * (∫ y in Icc (0 : ℝ) 1, g y) := by
  let radius := g x / (2 * K)
  have hr₀ : 0 ≤ radius := div_nonneg (hnonneg x hx) (by positivity)
  have hr₁ : radius ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hKr : K * radius = g x / 2 := by
    dsimp [radius]
    field_simp [hK.ne']
    ring
  let left := min x (1 - radius)
  let interval := Icc left (left + radius)
  have hleft : 0 ≤ left := le_min hx.1 (by linarith)
  have hleftx : left ≤ x := min_le_left _ _
  have hxright : x ≤ left + radius := by
    change x ≤ min x (1 - radius) + radius
    rw [← min_add_add_right]
    exact le_min (by linarith) (by linarith [hx.2])
  have hright : left + radius ≤ 1 := by
    have h := min_le_right x (1 - radius)
    linarith
  have hsubset : interval ⊆ Icc 0 1 := fun _ hy =>
    ⟨hleft.trans hy.1, hy.2.trans hright⟩
  have hhalf (y : ℝ) (hy : y ∈ interval) : g x / 2 ≤ g y := by
    have hdist : |y - x| ≤ radius := abs_le.mpr
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hinc := (hlip y (hsubset hy)).trans
      (mul_le_mul_of_nonneg_left hdist hK.le)
    rw [hKr] at hinc
    linarith [neg_abs_le (g y - g x)]
  have hlen : volume.real interval = radius := by
    rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right hr₀)]
    ring
  have hmass : (g x / 2) * radius ≤ ∫ y in Icc (0 : ℝ) 1, g y := by
    rw [← hlen]
    exact (setIntegral_ge_of_const_le measurableSet_Icc measure_Icc_lt_top.ne hhalf
      (hg.mono_set hsubset)).trans
      (setIntegral_mono_set hg
        ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hnonneg))
        (ae_of_all _ hsubset))
  calc
    g x ^ 2 = 4 * (K * radius) * (g x / 2) := by rw [hKr]; ring
    _ = (4 * K) * ((g x / 2) * radius) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

/-- The row's contribution to (R2) is bounded by 2K after dividing by
twice the row mass. The conclusion holds with real division at a zero row. -/
theorem lipschitz_row_R2_integrand_le {g : ℝ → ℝ} {x K : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hK : 0 < K)
    (hg : IntegrableOn g (Icc (0 : ℝ) 1))
    (hnonneg : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ g y)
    (hbound : g x ≤ K)
    (hlip : ∀ y ∈ Icc (0 : ℝ) 1, |g y - g x| ≤ K * |y - x|) :
    g x ^ 2 / (2 * ∫ y in Icc (0 : ℝ) 1, g y) ≤ 2 * K := by
  have hm := setIntegral_nonneg (μ := volume) measurableSet_Icc hnonneg
  rcases hm.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero, div_zero]
    positivity
  · apply (div_le_iff₀ (mul_pos (by norm_num) hpos)).2
    calc
      _ ≤ _ := lipschitz_row_peak_sq_le_integral hx hK hg hnonneg hbound hlip
      _ = _ := by ring

#print axioms lipschitz_row_peak_sq_le_integral
#print axioms lipschitz_row_R2_integrand_le

end GW.LEANFULLC
