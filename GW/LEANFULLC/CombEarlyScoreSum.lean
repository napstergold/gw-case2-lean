import GW.LEANFULLC.CombEarlyScoreMoments
import GW.LEANFULLC.CombEarlyProduct
import GW.LEANFULLC.CombEarlyFourthMoment

/-! Conditional score sums are centered and their variances add.
This gives the gap estimate and the variance lower bound for each tooth. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

theorem comb_early_score_sum_moments {D : CombDesign} (hD : D.allowed) {n : ℕ}
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ i, u i ∈ combCheckpointBand)
    (J : Finset (Fin n)) :
    let μ := Measure.pi fun i => combReturnRowKernel D (label i) (u i)
    let X (w : Fin n → ℝ × Bool) := ∑ i ∈ J, combReturnScore (w i).2 (u i) (w i).1
    let v := ∫ w, X w ^ 2 ∂μ
    MemLp X 4 μ ∧ (∫ w, X w ∂μ) = 0 ∧
      3*(J.card:ℝ) ≤ v ∧ v ≤ 196*(J.card:ℝ) ∧
      (∫ w, X w ^ 4 ∂μ) ≤ 3*v^2 + 196*v := by
  classical
  intro μ X v
  let ν (i : Fin n) := combReturnRowKernel D (label i) (u i)
  letI (i : Fin n) := comb_return_row_markov hD (label i)
  letI (i : Fin n) : IsProbabilityMeasure (ν i) := by dsimp only [ν]; infer_instance
  letI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let f (i : Fin n) (w : ℝ × Bool) := combReturnScore w.2 (u i) w.1
  let Y (i : Fin n) (w : Fin n → ℝ × Bool) := f i (w i)
  have hF i : Measurable (f i) := measurable_combReturnScore _
  have hpres (i : Fin n) : MeasurePreserving (fun (w : Fin n → ℝ × Bool) => w i) μ (ν i) := by
    let e : Unit ↪ Fin n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
    exact (measurePreserving_piUnique (fun _ : Unit => ν i)).comp
      (comb_early_product_projection ν e)
  have hrow (i : Fin n) := comb_early_row_score_moments hD (label i) (hu i)
  have hY (i : Fin n) : MemLp (Y i) 4 μ := (hrow i).1.comp_measurePreserving (hpres i)
  have hY2 (i : Fin n) : MemLp (Y i) 2 μ := (hY i).mono_exponent (by norm_num)
  have hpow (i : Fin n) (p : ℕ) :
      (∫ w, Y i w ^ p ∂μ) = ∫ w, f i w ^ p ∂ν i := by
    rw [← (hpres i).map_eq]
    exact (integral_map (hpres i).measurable.aemeasurable
      ((hF i).pow_const p).aestronglyMeasurable).symm
  have hzero (i : Fin n) : (∫ w, Y i w ∂μ) = 0 := by
    have h := hpow i 1
    simp only [pow_one] at h
    exact h.trans (hrow i).2.1
  have hv i : variance (Y i) μ = ∫ w, f i w ^ 2 ∂ν i := by
    rw [variance_def' (hY2 i), hzero i, zero_pow (by norm_num : (2:ℕ) ≠ 0), sub_zero]
    exact hpow i 2
  have hmY (i : Fin n) : Measurable (Y i) := (hF i).comp (measurable_pi_apply i)
  have hind : iIndepFun Y μ := (comb_early_indep_coordinates ν).comp f hF
  have hX : MemLp X 4 μ := memLp_finset_sum _ fun i _ => hY i
  have hX0 : (∫ w, X w ∂μ) = 0 := by
    change (∫ w, ∑ i ∈ J, Y i w ∂μ) = _
    rw [integral_finset_sum _ (fun i _ => (hY2 i).integrable one_le_two)]
    simp only [hzero,sum_const_zero]
  have hXm : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have hvar := IndepFun.variance_sum (μ := μ) (s := J)
    (fun i _ => hY2 i) (fun i _ k _ hik => hind.indepFun hik)
  have heq : (∑ i ∈ J, Y i) = X := by
    funext w
    exact sum_apply w J Y
  rw [heq,variance_def' hXm,hX0,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero] at hvar
  have hs : (∫ w, X w ^ 2 ∂μ) = ∑ i ∈ J, ∫ w, f i w ^ 2 ∂ν i := by
    change (∫ w, (X^2) w ∂μ) = _
    rw [hvar]
    simp only [hv]
  have hl : 3*(J.card:ℝ) ≤ v := by
    change 3*(J.card:ℝ) ≤ ∫ w, X w ^ 2 ∂μ
    rw [hs]
    calc
      _ = ∑ _i ∈ J, (3:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := sum_le_sum fun i _ => (hrow i).2.2.1
  have hu' : v ≤ 196*(J.card:ℝ) := by
    change (∫ w, X w ^ 2 ∂μ) ≤ _
    rw [hs]
    calc
      _ ≤ ∑ _i ∈ J, (196:ℝ) := sum_le_sum fun i _ => (hrow i).2.2.2.1
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  have hfour (i : Fin n) : (∫ w, Y i w ^ 4 ∂μ) ≤ 196 * (∫ w, Y i w ^ 2 ∂μ) := by
    rw [hpow i 4, hpow i 2]
    exact (hrow i).2.2.2.2
  exact ⟨hX, hX0, hl, hu', comb_centered_sum_fourth_le hind hmY hY hzero hfour J⟩

theorem comb_early_score_sum_variance {D : CombDesign} (hD : D.allowed) {n : ℕ}
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ i, u i ∈ combCheckpointBand)
    (J : Finset (Fin n)) :
    let μ := Measure.pi fun i => combReturnRowKernel D (label i) (u i)
    let X (w : Fin n → ℝ × Bool) := ∑ i ∈ J, combReturnScore (w i).2 (u i) (w i).1
    MemLp X 4 μ ∧ (∫ w, X w ∂μ) = 0 ∧
      3*(J.card:ℝ) ≤ (∫ w, X w ^ 2 ∂μ) ∧ (∫ w, X w ^ 2 ∂μ) ≤ 196*(J.card:ℝ) := by
  obtain ⟨hX,h0,hlo,hhi,_⟩ := comb_early_score_sum_moments hD label u hu J
  exact ⟨hX,h0,hlo,hhi⟩

#print axioms comb_early_score_sum_moments
#print axioms comb_early_score_sum_variance

end

end GW.LEANFULLC
