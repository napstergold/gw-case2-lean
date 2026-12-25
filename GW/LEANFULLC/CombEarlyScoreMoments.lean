import GW.LEANFULLC.CombReturnKernelMoments
import Mathlib.Probability.Variance

/-! Bounds on the variance and fourth moment of a single conditional
score in either of the two teeth. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open private markWeight returnMark returnMark_markov conditionalWeight returnMark_weights
  from GW.LEANFULLC.CombReturnKernel

noncomputable section

theorem comb_early_row_score_moments {D : CombDesign} (hD : D.allowed) (i : Fin 3)
    {u : ℝ} (hu : u ∈ combCheckpointBand) :
    let μ := combReturnRowKernel D i u
    let X (z : ℝ × Bool) := combReturnScore z.2 u z.1
    let v := ∫ z, X z ^ 2 ∂μ
    MemLp X 4 μ ∧ (∫ z, X z ∂μ) = 0 ∧
      3 ≤ v ∧ v ≤ 196 ∧ (∫ z, X z ^ 4 ∂μ) ≤ 196*v := by
  intro μ X v
  letI := comb_return_row_markov hD i
  letI := comb_non_left_first_probability hD i
  letI := returnMark_markov
  have hX : Measurable X := measurable_combReturnScore _
  have hb := comb_return_row_score_bound hD i hu
  have hm : MemLp X 4 μ := memLp_of_bounded
    (hb.mono fun _ hz => abs_le.1 hz) hX.aestronglyMeasurable 4
  have hs : Integrable (fun z => X z ^ 2) μ :=
    (hm.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)).integrable_sq
  have hp : Integrable (fun z => X z ^ 4) μ :=
    (integrable_const (14^4:ℝ)).mono' (hX.pow_const 4).aestronglyMeasurable (hb.mono (fun z hz => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hz _))
  have hb2 : ∀ᵐ z ∂μ, X z ^ 2 ≤ 196 := hb.mono fun z hz => by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans_eq (by norm_num)
  refine ⟨hm,comb_return_row_score_centered hD i hu,?_,?_,?_⟩
  · change 3 ≤ ∫ z, X z ^ 2 ∂μ
    have hs' := hs
    dsimp only [μ,X] at hs' ⊢
    unfold combReturnRowKernel at hs' ⊢
    rw [ProbabilityTheory.integral_compProd hs', Kernel.const_apply]
    have hI := hs'.integral_compProd
    simp only [Kernel.const_apply] at hI
    have haux : ∀ᵐ x ∂combNonLeftFirst D i, 3 ≤
        ∫ b, combReturnScore b u x ^ 2 ∂returnMark (u,x) := by
      filter_upwards [comb_non_left_first_ae_peak hD i] with x hx
      have hr := comb_peak_interval_range hD i hx
      have H := returnMark_weights hr hu
      have hp₁ : markWeight (u,x) ≤ 1 := min_le_left _ _
      have hq₁ : 1-markWeight (u,x) ≤ 1 := tsub_le_self
      have hI' (b : Bool) (c : ℝ≥0∞) (hc : c ≤ 1) :
          Integrable (fun m => combReturnScore m u x ^ 2) (c • Measure.dirac b) :=
        integrable_dirac.smul_measure (ne_top_of_le_ne_top ENNReal.one_ne_top hc)
      unfold returnMark
      rw [Kernel.coe_mk, integral_add_measure (hI' true _ hp₁) (hI' false _ hq₁)]
      simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
      rw [H.2,H.1]
      have hp' := (comb_non_left_weights
        (show x ≤ u by linarith only [hr.2,hu.1]) (show u < 1 by linarith only [hu.2])).1
      simp only [conditionalWeight,if_true,Bool.false_eq_true,if_false,
        ENNReal.toReal_ofReal hp'.1,ENNReal.toReal_ofReal (sub_nonneg.2 hp'.2)]
      rw [(comb_return_score_moments hr hu).2.1]
      exact (comb_return_score_moments hr hu).2.2.1
    simpa only [integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul] using
      (integral_mono_ae (integrable_const (3:ℝ)) hI haux)
  · simpa only [v,integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul] using
      (integral_mono_ae hs (integrable_const (196:ℝ)) hb2)
  · rw [← integral_const_mul]
    apply integral_mono_ae hp (hs.const_mul _)
    filter_upwards [hb2] with z hz
    nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg (X z))]

#print axioms comb_early_row_score_moments

end

end GW.LEANFULLC
