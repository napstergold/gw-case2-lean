import GW.KMONL_5B.Moments

/-! Change of measure for the exponential intensity tilt in ESM S8. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open GW.KMONL_5B

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- A bounded exponential tilt has likelihood mean and variance bounded
by the squared log tilt integrated against the original intensity. -/
theorem exponential_tilt_loglikelihood_bounds (μ : Measure α) [IsFiniteMeasure μ]
    {ℓ : α → ℝ} (hm : Measurable ℓ) (hsmall : ∀ x, |ℓ x| ≤ 1/4) :
    let ν := μ.withDensity (fun x => ENNReal.ofReal (Real.exp (ℓ x)))
    let L := fun w => markSum ℓ w - (ν.real univ - μ.real univ)
    let S := ∫ x, ℓ x ^ 2 ∂μ
    MemLp L 2 (intensityPoisson ν) ∧
      intensityPoisson μ =
        (intensityPoisson ν).withDensity (fun w => ENNReal.ofReal (Real.exp (-L w))) ∧
      (∫ w, L w ∂intensityPoisson ν) ≤ 4*S ∧ variance L (intensityPoisson ν) ≤ 24*S := by
  dsimp only
  let ν := μ.withDensity (fun x => ENNReal.ofReal (Real.exp (ℓ x)))
  let u (x : α) := Real.exp (ℓ x) - 1
  have hu : Measurable u := (Real.continuous_exp.measurable.comp hm).sub_const _
  have hbound (x : α) : |u x| ≤ 2*|ℓ x| :=
    Real.abs_exp_sub_one_le ((hsmall x).trans (by norm_num))
  have husmall (x : α) : |u x| ≤ 1/2 := by linarith [hbound x, hsmall x]
  have htilt : ν = μ.withDensity (fun x => ENNReal.ofReal (1 + u x)) := by
    apply withDensity_congr_ae
    exact ae_of_all _ fun x => by
      apply congrArg ENNReal.ofReal
      dsimp [u]
      ring
  have hνle : ν ≤ ENNReal.ofReal (3/2) • μ := by
    rw [htilt, ← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x =>
      ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (husmall x)).2]))
  letI : IsFiniteMeasure (ENNReal.ofReal (3/2) • μ) := μ.smul_finite ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hνle
  have hlog : (fun x => Real.log (1 + u x)) = ℓ := by
    funext x
    have heq : 1 + u x = Real.exp (ℓ x) := by dsimp [u]; ring
    rw [heq, Real.log_exp]
  obtain ⟨hLp, hmean, hvar, hchange⟩ := intensityPoisson_relative_tilt hu husmall htilt
  dsimp only at hLp hmean hvar hchange
  rw [hlog] at hLp hmean hvar hchange
  have huInt : Integrable (fun x => u x ^ 2) μ := by
    apply Integrable.of_mem_Icc 0 ((1/2 : ℝ)^2) (hu.pow_const 2).aemeasurable
    refine ae_of_all _ fun x => ⟨sq_nonneg _, ?_⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (husmall x) 2
  have hℓInt : Integrable (fun x => ℓ x ^ 2) μ := by
    apply Integrable.of_mem_Icc 0 ((1/4 : ℝ)^2) (hm.pow_const 2).aemeasurable
    refine ae_of_all _ fun x => ⟨sq_nonneg _, ?_⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hsmall x) 2
  have hbudget : (∫ x, u x ^ 2 ∂μ) ≤ 4 * ∫ x, ℓ x ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono huInt (hℓInt.const_mul 4) fun x => ?_
    have hx := pow_le_pow_left₀ (abs_nonneg _) (hbound x) 2
    rw [sq_abs, mul_pow, sq_abs] at hx
    norm_num at hx
    exact hx
  obtain ⟨ha, hb⟩ := GW.KMONL_5.poisson_log_moment_bounds μ
    (ae_of_all _ husmall) huInt hbudget
  refine ⟨hLp, hchange, hmean.le.trans ha, hvar.le.trans ?_⟩
  calc
    _ ≤ 6 * (4 * ∫ x, ℓ x ^ 2 ∂μ) := hb
    _ = _ := by ring

#print axioms exponential_tilt_loglikelihood_bounds

end
end GW.LEANFULLB
