import Mathlib

open Set MeasureTheory
open scoped Interval

namespace GW

/-- The reciprocal-kernel comparison, in the log-radius variable. -/
theorem volterra_comparison {a b C : ℝ} {K : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hK : ContinuousOn K (Icc a b))
    (h : ∀ t ∈ Icc a b,
      |K t| ≤ C * (1 + Real.log (t / a)) + ∫ v in a..t, |K v| / v) :
    ∀ t ∈ Icc a b, |K t| ≤ C * (2 * t / a - 1) := by
  let k : ℝ → ℝ := fun v => (C + |K v|) / v
  let W : ℝ → ℝ := fun t => C + ∫ v in a..t, k v
  have hn : ∀ t ∈ Icc a b, t ≠ 0 := fun t ht => (ha.trans_le ht.1).ne'
  have hk : ContinuousOn k (Icc a b) :=
    (continuousOn_const.add hK.abs).div continuousOn_id hn
  have hi : ∀ t ∈ Icc a b, IntervalIntegrable k volume a t := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hk.mono (Icc_subset_Icc_right ht.2)
  have hKW : ∀ t ∈ Icc a b, |K t| ≤ W t := by
    intro t ht
    have hinv : ContinuousOn (fun v : ℝ => 1 / v) (Icc a t) :=
      continuousOn_const.div continuousOn_id (fun v hv => (ha.trans_le hv.1).ne')
    have hKt : ContinuousOn (fun v => |K v| / v) (Icc a t) :=
      ((hK.mono (Icc_subset_Icc_right ht.2)).abs).div continuousOn_id
        (fun v hv => (ha.trans_le hv.1).ne')
    have h1 : IntervalIntegrable (fun v : ℝ => C * (1 / v)) volume a t :=
      (continuousOn_const.mul hinv).intervalIntegrable_of_Icc ht.1
    have h2 : IntervalIntegrable (fun v => |K v| / v) volume a t :=
      hKt.intervalIntegrable_of_Icc ht.1
    have hadd : (∫ v in a..t, k v) =
        (∫ v in a..t, C * (1 / v)) + ∫ v in a..t, |K v| / v := by
      rw [← intervalIntegral.integral_add h1 h2]
      apply intervalIntegral.integral_congr
      intro v _
      simp only [k, add_div, mul_one_div]
    rw [intervalIntegral.integral_const_mul] at hadd
    simp only [one_div, integral_inv_of_pos ha (ha.trans_le ht.1)] at hadd
    dsimp [W]
    linarith [h t ht]
  have hW : ContinuousOn W (Icc a b) := by
    apply continuousOn_const.add
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval' (hi b ⟨hab, le_rfl⟩)
      left_mem_uIcc
  let U : ℝ → ℝ := fun t => (W t + C) / t
  have hU : ContinuousOn U (Icc a b) :=
    (hW.add continuousOn_const).div continuousOn_id hn
  have hDeriv : ∀ t ∈ interior (Icc a b),
      HasDerivAt U ((k t * t - (W t + C)) / t ^ 2) t := by
    intro t ht
    have hmem := interior_subset ht
    have hkc := hk.continuousAt (mem_interior_iff_mem_nhds.mp ht)
    have hp := intervalIntegral.integral_hasDerivAt_right (hi t hmem)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_interior (hk.mono interior_subset) t ht) hkc
    simpa [U, W] using ((hp.const_add C).add_const C).div (hasDerivAt_id t) (hn t hmem)
  have hanti : AntitoneOn U (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hU
      (fun t ht => (hDeriv t ht).differentiableAt.differentiableWithinAt)
    intro t ht
    have hmem := interior_subset ht
    rw [(hDeriv t ht).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have heq : k t * t = C + |K t| := div_mul_cancel₀ _ (hn t hmem)
    rw [heq]
    linarith [hKW t hmem]
  intro t ht
  have hu := hanti ⟨le_rfl, hab⟩ ht ht.1
  have hwa : W a = C := by simp [W]
  change (W t + C) / t ≤ (W a + C) / a at hu
  rw [hwa] at hu
  have hu' := (div_le_iff₀ (ha.trans_le ht.1)).mp hu
  calc
    |K t| ≤ W t := hKW t ht
    _ ≤ C * (2 * t / a - 1) := by
      calc
        W t ≤ ((C + C) / a) * t - C := by linarith
        _ = C * (2 * t / a - 1) := by ring

#print axioms volterra_comparison

end GW
