import GW.LEANFULLC.TrimmedResidual
import GW.LEANFULLC.DistantRows

/-! The small-row part of (R7) uses the original weighted error. -/

open Set MeasureTheory

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval)
private abbrev I := LEANANC.unitInterval
open private mul_integral_l2 from GW.LEANFULLC.DistantRows

/-- The low-mass residual costs the weighted error times the square root
of the cutoff. This bound never divides by a small row mass. -/
theorem small_row_multiplier_pairing
    {m β e f : ℝ → ℝ} (hm : Measurable m) (hβm : Measurable β)
    (hem : Measurable e) (hfm : Measurable f) {F E τ : ℝ}
    (hF : 0 ≤ F) (hτ : 0 ≤ τ)
    (hβ : ∀ x ∈ I, β x ∈ Icc 0 (m x))
    (hf : ∀ x ∈ I, |f x| ≤ F)
    (he : MemLp (fun x => e x * Real.sqrt (m x)) 2 rowMeasure)
    (hE : Real.sqrt (∫ x, (e x * Real.sqrt (m x))^2 ∂rowMeasure) ≤ E) :
    let s := {x | m x ≤ τ}
    IntegrableOn (fun x => e x * β x * f x) s rowMeasure ∧
      |∫ x in s, e x * β x * f x ∂rowMeasure| ≤ F * E * Real.sqrt τ := by
  intro s
  let a (x : ℝ) := |e x| * Real.sqrt (m x)
  let b : ℝ → ℝ := s.indicator (fun x => Real.sqrt (m x))
  have hs : MeasurableSet s := measurableSet_le hm measurable_const
  have hna (x) : 0 ≤ a x := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hnb (x) : 0 ≤ b x := indicator_nonneg (fun y _ => Real.sqrt_nonneg (m y)) x
  have hba (x : ℝ) : a x = |e x * Real.sqrt (m x)| := by
    dsimp [a]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hLa : MemLp a 2 rowMeasure :=
    he.norm.ae_eq (ae_of_all _ fun x => (Real.norm_eq_abs _).trans (hba x).symm)
  have hb_le (x) (hx : x ∈ I) : b x ^ 2 ≤ τ := by
    dsimp only [b]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, Real.sq_sqrt ((hβ x hx).1.trans (hβ x hx).2)]
      exact hxs
    · rw [indicator_of_not_mem hxs, zero_pow (by decide)]
      exact hτ
  have hiB : Integrable (fun x => b x ^ 2) rowMeasure := by
    refine (integrable_const τ).mono'
      (((Real.continuous_sqrt.measurable.comp hm).indicator hs).pow_const 2).aestronglyMeasurable
      (ae_mem_interval.mono fun x hx => ?_)
    change ‖b x ^ 2‖ ≤ τ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb_le x hx
  have hLb : MemLp b 2 rowMeasure :=
    (memLp_two_iff_integrable_sq
      ((Real.continuous_sqrt.measurable.comp hm).indicator hs).aestronglyMeasurable).2 hiB
  have hbsq : (∫ x, b x ^ 2 ∂rowMeasure) ≤ τ := by
    have hconst : (∫ _ : ℝ, τ ∂rowMeasure) = τ := by
      simp [rowMeasure, LEANANC.unitInterval, Real.volume_Icc]
    rw [← hconst]
    exact integral_mono_ae hiB (integrable_const τ) (ae_mem_interval.mono hb_le)
  have hasq : Real.sqrt (∫ x, a x ^ 2 ∂rowMeasure) ≤ E := by
    simp_rw [hba, sq_abs]
    exact hE
  obtain ⟨hab_i,hab_le⟩ := mul_integral_l2 hLa hLb (ae_of_all _ hna) (ae_of_all _ hnb)
  let r : ℝ → ℝ := s.indicator (fun x => e x * β x * f x)
  have hdom : ∀ᵐ x ∂rowMeasure, ‖r x‖ ≤ F * (a x * b x) := by
    filter_upwards [ae_mem_interval] with x hx
    by_cases hxs : x ∈ s
    · have hm₀ := (hβ x hx).1.trans (hβ x hx).2
      dsimp only [r,a,b]
      rw [Real.norm_eq_abs, indicator_of_mem hxs, abs_mul, abs_mul,
        abs_of_nonneg (hβ x hx).1, indicator_of_mem hxs,
        mul_assoc (|e x|) (Real.sqrt (m x)) (Real.sqrt (m x)),
        ← pow_two (Real.sqrt (m x)), Real.sq_sqrt hm₀]
      calc
        _ ≤ (|e x| * m x) * F :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hβ x hx).2 (abs_nonneg _))
            (hf x hx) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hm₀)
        _ = _ := by ring
    · dsimp only [r,b]
      rw [indicator_of_not_mem hxs, indicator_of_not_mem hxs, norm_zero, mul_zero, mul_zero]
  have hri : Integrable r rowMeasure := (hab_i.const_mul F).mono'
    ((((hem.mul hβm).mul hfm).indicator hs).aestronglyMeasurable) hdom
  -- The integral of the majorant is controlled by the same weighted energy.
  refine ⟨(integrable_indicator_iff hs).mp hri, ?_⟩
  rw [← integral_indicator hs, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, F * (a x * b x) ∂rowMeasure :=
      norm_integral_le_of_norm_le (hab_i.const_mul F) hdom
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hab_le.trans (mul_le_mul hasq (Real.sqrt_le_sqrt hbsq)
          (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hasq))) hF

#print axioms small_row_multiplier_pairing

end GW.LEANFULLC
