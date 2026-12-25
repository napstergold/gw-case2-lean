import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Square-root estimates used to compare the marked densities in S15.4. -/

open Filter Set
open scoped Topology

namespace GW.LEANFULLB

private theorem abs_sub_le_of_mem_uIcc_left {x y t : ℝ} (ht : t ∈ uIcc x y) :
    |t - x| ≤ |y - x| := by
  rcases le_total x y with hxy | hyx
  · rw [uIcc_of_le hxy] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact sub_le_sub_right ht.2 x
  · rw [uIcc_of_ge hyx] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hyx)]
    linarith [ht.1]

private theorem quadratic_upper {f : ℝ → ℝ} (hf : Differentiable ℝ f) {M : ℝ}
    (hLip : ∀ x y, |deriv f y - deriv f x| ≤ M * |y - x|) (hM : 0 ≤ M) (x y : ℝ) :
    f y ≤ f x + deriv f x * (y - x) + M * (y - x)^2 := by
  let g (z : ℝ) := f z - deriv f x * z
  have hg z : HasDerivAt g (deriv f z - deriv f x) z := by
    simpa only [mul_one] using (hf z).hasDerivAt.sub ((hasDerivAt_id z).const_mul (deriv f x))
  have hnorm : ‖g y - g x‖ ≤ (M * |y - x|) * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hg t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact (hLip x t).trans (mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_uIcc_left ht) hM))
      (convex_uIcc x y) (left_mem_uIcc) (right_mem_uIcc)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] at hnorm
  have h := (le_abs_self _).trans hnorm
  dsimp [g] at h
  linarith

/-- The quadratic upper bound on a nonnegative density controls its
squared first derivative even where the density is zero. -/
theorem fixed_truth_translation_density_deriv_sq {f : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ f x) (hf : Differentiable ℝ f) {M : ℝ} (hM : 0 < M)
    (hLip : ∀ x y, |deriv f y - deriv f x| ≤ M * |y - x|) (x : ℝ) :
    (deriv f x)^2 ≤ 4 * M * f x := by
  let y := x - deriv f x / (2 * M)
  have h := (hn y).trans (quadratic_upper hf hLip hM.le x y)
  rw [show y - x = -(deriv f x / (2 * M)) by dsimp [y]; ring] at h
  have he : 4 * M * (f x + deriv f x * -(deriv f x / (2 * M)) +
      M * (-(deriv f x / (2 * M)))^2) = 4 * M * f x - (deriv f x)^2 := by
    field_simp [hM.ne']; ring
  have hm := mul_nonneg (show 0 ≤ 4 * M by positivity) h
  rw [he] at hm
  exact sub_nonneg.mp hm

/-- A nonnegative density with Lipschitz first derivative has a Lipschitz
square root. Regularization lets the argument include zeros. -/
theorem fixed_truth_translation_density_root {f : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ f x) (hf : Differentiable ℝ f) {M : ℝ} (hM : 0 < M)
    (hLip : ∀ x y, |deriv f y - deriv f x| ≤ M * |y - x|) (x y : ℝ) :
    |√(f y) - √(f x)| ≤ √M * |y - x| := by
  have hreg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
      HasDerivAt (fun z => √(f z + ε))
        (deriv f t / (2 * √(f t + ε))) t :=
    ((hf t).hasDerivAt.add_const ε).sqrt (by linarith [hn t])
  have hb {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
      ‖deriv (fun z => √(f z + ε)) t‖ ≤ √M := by
    have hpos : 0 < f t + ε := by linarith [hn t]
    have hden : 0 < 2 * √(f t + ε) := mul_pos (by norm_num) (Real.sqrt_pos.2 hpos)
    rw [(hreg hε t).deriv, Real.norm_eq_abs, abs_div, abs_of_pos hden,
      div_le_iff₀ hden]
    apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hden.le)
    calc
      _ ≤ 4 * M * f t := fixed_truth_translation_density_deriv_sq hn hf hM hLip t
      _ ≤ 4 * M * (f t + ε) := by nlinarith only [mul_nonneg hM.le hε.le]
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hM.le, Real.sq_sqrt hpos.le]
        ring
  have hεbound {ε : ℝ} (hε : 0 < ε) :
      |√(f y + ε) - √(f x + ε)| ≤ √M * |y - x| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ => (hreg hε t).differentiableAt) (fun t _ => hb hε t)
        (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ x) (mem_univ y)
  let G (ε : ℝ) := |√(f y + ε) - √(f x + ε)|
  have hcont : Continuous G := ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).sub
    (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).abs
  have hlim : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) :=
    hcont.continuousAt.continuousWithinAt
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have h := le_of_tendsto hlim (hsmall.mono fun _ hε => hεbound hε)
  simpa [G] using h

/-- The square-root estimate in its bounded second derivative form. -/
theorem fixed_truth_translation_density_root_of_second {f : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ f x) (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    {M : ℝ} (hM : 0 < M) (h₂ : ∀ x, |deriv (deriv f) x| ≤ M) (x y : ℝ) :
    |√(f y) - √(f x)| ≤ √M * |y - x| := by
  apply fixed_truth_translation_density_root hn hf hM _ x y
  intro a b
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hf' z)
      (fun z _ => by simpa only [Real.norm_eq_abs] using h₂ z)
      (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ a) (mem_univ b)

#print axioms fixed_truth_translation_density_deriv_sq
#print axioms fixed_truth_translation_density_root
#print axioms fixed_truth_translation_density_root_of_second

end GW.LEANFULLB
