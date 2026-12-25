import GW.LEANFULLC.RoughCrossingBoth
import GW.LEANFULLC.Statement
import GW.LEANFULLC.Transport

/-! The Chernoff limit on the probability clock and its likelihood transport. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANINT2 LEANINT3 LEANINT7 LEANINT10

open private compact_limit_of_gap_signs from GW.LEANINT7.Main
open private padding from GW.LEANINT6.Main

private abbrev I := Icc (0 : ℝ) 1

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The full probability-clock limit for every measurable maximizing
selection, with the two-visit law specified by the rough density. -/
theorem rough_probability_clock_limit
    (μ : Measure (Schedule 1)) [hprob : IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {y width v K C M : ℝ} {A γ : ℝ≥0} (hy : y ∈ Ioo 0 1) (hj : 0 < J (y,y))
    (hwidth : 0 < width) (hv : 0 < v)
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K)
    (hreg : HolderOnWith A γ J (diagonalStrip width)) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hshift : ∀ s : ℝ, 0 < s → s < 1 →
      (∫ x in Icc 0 (1-s), visitRowIncrement J (x+s,x)) ≤ M*s^(γ : ℝ))
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (y-v) (y+v) → RowIntegralBound J x C)
    (chooseFit : (n : ℕ) → Sample n → ℝ → ℝ)
    (hvalue : ∀ n, Measurable (fun s => chooseFit n s y))
    (hfit : ∀ n, ∀ᵐ s ∂sampleLaw μ id n, chooseFit n s ∈ fits s) :
    let scaled := fun (n : ℕ) s => scaledError y n (chooseFit n s y)
    let dilation := fun x : ℝ => (6 / J (y,y)) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨sampleLaw μ id n, sampleLaw_probability μ validCDF_id n⟩ : ProbabilityMeasure (Sample n))
      (measurable_const.mul ((hvalue n).sub measurable_const) : Measurable (scaled n)).aemeasurable)
      atTop (𝓝 (chernoffLaw.map (measurable_const.mul measurable_id :
        Measurable dilation).aemeasurable)) := by
  intro scaled dilation
  let P := rowProbability padding μ hprob
  have hcont := continuousAt_holder_diagonal hy hwidth hγ₀ hreg
  have hbudgets := rough_cut_budgets_of_probability_design μ padding hJ hμ hsym hy hj
    hwidth hv hcap hreg hγ₀ hγ₁ hshift hR2
  have hwindow (z : ℝ) (R : ℕ) (hR : 0 < R) :
      WindowLimit P LEANI1.brownianProbability R
        (LEANG5.oracleScore (B := LEANH3.continuousDyadic) (Real.sqrt (2*J (y,y)/3)) z)
        (retainedOracle y (5/12) z R) :=
    rough_retained_oracle_window padding μ hJ hμ hy hwidth hγ₀ hcap hreg
      (by norm_num) (by norm_num) hR
  have hpadFit (n : ℕ) :
      ∀ᵐ ω ∂(P n : Measure Outcomes), chooseFit n (samplePrefix n ω) ∈ fits (samplePrefix n ω) := by
    apply ae_of_ae_map (μ := (P n : Measure Outcomes)) (p := fun s => chooseFit n s ∈ fits s)
      (measurable_prefix n).aemeasurable
    change ∀ᵐ s ∂(rowProbability padding μ hprob n : Measure Outcomes).map (samplePrefix n),
      chooseFit n s ∈ fits s
    rw [rowProbability_prefix]
    exact hfit n
  have hσ : 0 < 2*J (y,y)/3 := by positivity
  have hvar : (Real.sqrt (2*J (y,y)/3))^2 = 2*(J (y,y)/(1:ℝ)^2)/3 := by
    rw [Real.sq_sqrt hσ.le,one_pow,div_one]
  have hlim := compact_limit_of_gap_signs P y hy chooseFit hpadFit
    (fun n => (hvalue n).comp (measurable_prefix n)) one_pos hj
    (Real.sqrt_pos.2 hσ) hvar hwindow
    (gap_signs_of_cut_budgets padding μ hprob hJ hμ hy hcont hj hbudgets)
  simp only [one_pow,mul_one] at hlim
  convert hlim using 2 with n
  apply ProbabilityMeasure.toMeasure_injective
  change (sampleLaw μ id n).map (scaled n) =
    (P n : Measure Outcomes).map (scaled n ∘ samplePrefix n)
  have hm : Measurable (scaled n) := measurable_const.mul ((hvalue n).sub measurable_const)
  rw [← Measure.map_map hm (measurable_prefix n), rowProbability_prefix]

#print axioms rough_probability_clock_limit

end
end GW.LEANFULLC
