import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Symmetrization of the removed-pair term in ESM (R9). -/

open MeasureTheory Set

namespace GW.LEANFULLC

/-- A bounded kernel and bounded endpoint factors give an integrable
pairing as soon as the smoothed test has a Lipschitz bound. -/
theorem removed_pair_integrable_of_bounds {J : ℝ × ℝ → ℝ} {e q f : ℝ → ℝ}
    (hJ : Measurable J) (he : Measurable e) (hq : Measurable q) (hf : Measurable f)
    {M C E Q : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hJb : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |J p| ≤ M)
    (heb : ∀ x ∈ Icc (0 : ℝ) 1, |e x| ≤ E)
    (hqb : ∀ x ∈ Icc (0 : ℝ) 1, |q x| ≤ Q)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, |f x - f u| ≤ C * |x-u|) :
    IntegrableOn (fun p : ℝ × ℝ =>
      J p * ((f p.1 - f p.2) / |p.1 - p.2|) * (e p.1 * q p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  let square := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let D (p : ℝ × ℝ) := (f p.1 - f p.2) / |p.1 - p.2|
  let g (p : ℝ × ℝ) := J p * D p * (e p.1 * q p.2)
  have hD : Measurable D := ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).div
    (continuous_fst.sub continuous_snd).abs.measurable
  have hg : Measurable g := (hJ.mul hD).mul ((he.comp measurable_fst).mul (hq.comp measurable_snd))
  letI : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict square) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  refine (integrable_const (M * C * (E * Q))).mono' hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc.prod measurableSet_Icc :
    MeasurableSet square)] with p hp
  have hDb : |D p| ≤ C := by
    by_cases h : p.1 = p.2
    · simpa [D, h] using hC
    · rw [show |D p| = |f p.1 - f p.2| / |p.1 - p.2| by simp [D, abs_div]]
      exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mpr (hL p.1 hp.1 p.2 hp.2)
  change ‖g p‖ ≤ _
  rw [Real.norm_eq_abs]
  simp only [g, abs_mul]
  have hM := (abs_nonneg _).trans (hJb p hp)
  exact mul_le_mul (mul_le_mul (hJb p hp) hDb (abs_nonneg _) hM)
    (mul_le_mul (heb p.1 hp.1) (hqb p.2 hp.2) (abs_nonneg _) hE) (by positivity) (mul_nonneg hM hC)

/-- The same pair cutoff at both endpoints exposes the difference of the
two fitted errors in the residual. -/
theorem removed_pair_symmetrization {J : ℝ × ℝ → ℝ} {e q f : ℝ → ℝ}
    (hsym : ∀ x u, J (x,u) = J (u,x))
    (hI : IntegrableOn (fun p : ℝ × ℝ =>
      J p * ((f p.1 - f p.2) / |p.1 - p.2|) * (e p.1 * q p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    let square := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    let D := fun x u => (f x - f u) / |x - u|
    (∫ p in square, J p * D p.1 p.2 * (e p.1 * q p.2)) =
      (1 / 2 : ℝ) * ∫ p in square, J p * D p.1 p.2 *
        (q p.2 * (e p.1 - e p.2) + e p.2 * (q p.2 - q p.1)) := by
  intro square D
  let I := Icc (0 : ℝ) 1
  let G (p : ℝ × ℝ) := J p * D p.1 p.2 * (e p.1 * q p.2)
  have hswap : (∫ p in square, G p.swap) = ∫ p in square, G p := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod_swap I I G
  have hG : IntegrableOn G square := hI
  have hGswap : IntegrableOn (fun p => G p.swap) square := by
    change Integrable (fun p => G p.swap) ((volume : Measure (ℝ × ℝ)).restrict (I ×ˢ I))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    change Integrable G ((volume : Measure (ℝ × ℝ)).restrict (I ×ˢ I)) at hG
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hG
    exact hG.swap
  have hD (x u : ℝ) : D u x = - D x u := by
    simp only [D]
    rw [abs_sub_comm u x, ← neg_div, neg_sub]
  have heq (p : ℝ × ℝ) : J p * D p.1 p.2 *
        (q p.2 * (e p.1 - e p.2) + e p.2 * (q p.2 - q p.1)) = G p + G p.swap := by
    rcases p with ⟨x,u⟩
    simp only [G, Prod.swap_prod_mk, hsym u x, hD x u]
    ring
  change (∫ p in square, G p) = _
  simp_rw [heq]
  rw [integral_add hG hGswap, hswap]
  ring

#print axioms removed_pair_integrable_of_bounds
#print axioms removed_pair_symmetrization

end GW.LEANFULLC
