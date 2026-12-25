import GW.LEANFULLB.PoissonTilt

/-! Transfer a retained-window event from the exponentially tilted law
back to the original Poisson law. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open GW.KMONL_5B

variable {α : Type*} [MeasurableSpace α]

/-- If the tilted failure probability and the likelihood cutoff each
cost at most one quarter, at least half the tilted mass transfers at
the stated exponential price. -/
theorem exponential_tilt_window_success (μ : Measure α) [IsFiniteMeasure μ]
    {ℓ : α → ℝ} (hm : Measurable ℓ) (hsmall : ∀ x, |ℓ x| ≤ 1/4)
    {G : Set (Configuration α)} (hG : MeasurableSet G) {S A : ℝ}
    (hS : (∫ x, ℓ x ^ 2 ∂μ) ≤ S) (hA : 0 < A)
    (hcut : ENNReal.ofReal (24*S / A^2) ≤ 1/4)
    (hgood : intensityPoisson (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (ℓ x))))
      Gᶜ ≤ 1/4) :
    ENNReal.ofReal (Real.exp (-(4*S + A))) * (1/2) ≤ intensityPoisson μ G := by
  let ν := μ.withDensity (fun x => ENNReal.ofReal (Real.exp (ℓ x)))
  have hν : ν ≤ ENNReal.ofReal (Real.exp (1/4)) • μ := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hsmall x))))
  letI : IsFiniteMeasure (ENNReal.ofReal (Real.exp (1/4)) • μ) :=
    μ.smul_finite ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
  let L (w : Configuration α) := markSum ℓ w - (ν.real univ - μ.real univ)
  let Q := intensityPoisson ν
  obtain ⟨hLp, hchange, hmean, hvar⟩ := exponential_tilt_loglikelihood_bounds μ hm hsmall
  change MemLp L 2 Q at hLp
  change intensityPoisson μ = Q.withDensity (fun w => ENNReal.ofReal (Real.exp (-L w))) at hchange
  change (∫ w, L w ∂Q) ≤ _ at hmean
  change variance L Q ≤ _ at hvar
  let C : Set (Configuration α) := {w | 4*S + A < L w}
  have hC : MeasurableSet C := measurableSet_lt measurable_const
    ((measurable_markSum hm).sub_const _)
  have hfail : Q C ≤ 1/4 :=
    (GW.KMONL_5.likelihood_cutoff_budget hLp hA
      (hmean.trans (mul_le_mul_of_nonneg_left hS (by norm_num)))
      (hvar.trans (mul_le_mul_of_nonneg_left hS (by norm_num)))).trans hcut
  have hbad : Q (Gᶜ ∪ C) ≤ 1/2 := by
    calc
      _ ≤ Q Gᶜ + Q C := measure_union_le _ _
      _ ≤ (1/4 : ℝ≥0∞) + 1/4 := add_le_add hgood hfail
      _ = _ := by
        have hfour : ENNReal.ofReal (1/4 : ℝ) = (1/4 : ℝ≥0∞) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
          norm_num
        have htwo : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
          norm_num
        rw [← hfour, ← htwo, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  have hmass : (1/2 : ℝ≥0∞) ≤ Q (Gᶜ ∪ C)ᶜ := by
    rw [measure_compl ((hG.compl).union hC) (measure_ne_top Q _), measure_univ]
    calc
      (1/2 : ℝ≥0∞) = 1 - 1/2 := by norm_num
      _ ≤ _ := tsub_le_tsub_left hbad _
  have hsub : (Gᶜ ∪ C)ᶜ ⊆ G := fun w hw =>
    Classical.byContradiction fun h => hw (Or.inl h)
  have hbounded : ∀ w ∈ (Gᶜ ∪ C)ᶜ, L w ≤ 4*S + A :=
    fun w hw => le_of_not_gt fun h => hw (Or.inr (show w ∈ C from h))
  exact GW.KMONL_5.likelihood_transfer hchange ((hG.compl).union hC).compl
    hsub hmass hbounded

#print axioms exponential_tilt_window_success

end GW.LEANFULLB
