import GW.LEANFULLC.CombEarlyPositiveMin
import GW.LEANFULLC.CombEarlyScoreSum

/-! Conditional moments of the positive minimum in (S10.13). -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

private theorem tooth_scale {N v q : ℝ} (hN : 1568/3 ≤ N) (hv : 3*N/8 ≤ v)
    (hq : q ≤ 3*v^2 + 196*v) :
    0 < Real.sqrt v ∧ v = (Real.sqrt v)^2 ∧ q ≤ 4*(Real.sqrt v)^4 ∧
      (1/2:ℝ)*Real.sqrt N ≤ Real.sqrt v := by
  have hN₀ : 0 ≤ N := by linarith only [hN]
  have hv₁ : 196 ≤ v := by linarith only [hN,hv]
  have hv₀ : 0 < v := by linarith only [hv₁]
  have hs := Real.sq_sqrt hv₀.le
  refine ⟨Real.sqrt_pos.2 hv₀,hs.symm,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right hv₁ hv₀.le
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, hs]
    nlinarith only [h,hq]
  · rw [← sq_le_sq₀ (by positivity : 0 ≤ (1/2:ℝ)*Real.sqrt N) (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hN₀, hs]
    linarith only [hv,hN₀]

set_option maxHeartbeats 800000 in
private theorem tooth_min_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hXY : IndepFun X Y μ) (hmX : Measurable X) (hmY : Measurable Y)
    (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ)
    (hX0 : (∫ w, X w ∂μ) = 0) (hY0 : (∫ w, Y w ∂μ) = 0)
    {N : ℝ} (hN : 1568/3 ≤ N)
    (hvX : 3*N/8 ≤ (∫ w, X w ^ 2 ∂μ)) (hvY : 3*N/8 ≤ (∫ w, Y w ^ 2 ∂μ))
    (hvX' : (∫ w, X w ^ 2 ∂μ) ≤ 196*N)
    (hX4 : (∫ w, X w ^ 4 ∂μ) ≤ 3*(∫ w, X w ^ 2 ∂μ)^2 + 196*(∫ w, X w ^ 2 ∂μ))
    (hY4 : (∫ w, Y w ^ 4 ∂μ) ≤ 3*(∫ w, Y w ^ 2 ∂μ)^2 + 196*(∫ w, Y w ^ 2 ∂μ)) :
    let Z (w : Ω) := max 0 (min (X w) (Y w))
    MemLp Z 2 μ ∧ (1/1000:ℝ)*Real.sqrt N ≤ (∫ w, Z w ∂μ) ∧
      (∫ w, Z w^2 ∂μ) ≤ 196*N := by
  intro Z
  obtain ⟨hσ,hσ2,hσ4,hσN⟩ := tooth_scale hN hvX hX4
  obtain ⟨hτ,hτ2,hτ4,hτN⟩ := tooth_scale hN hvY hY4
  have hMean := comb_early_positive_min_mean hσ hτ hXY hmX hmY hX hY hX0 hY0 hσ2 hτ2 hσ4 hτ4
  have hZeq (w : Ω) : min (max (X w) 0) (max (Y w) 0) = Z w := by
    dsimp only [Z]
    rw [max_min_distrib_left, max_comm 0 (X w), max_comm 0 (Y w)]
  have hMeanZ : min (Real.sqrt (∫ w, X w ^ 2 ∂μ)) (Real.sqrt (∫ w, Y w ^ 2 ∂μ))/128 ≤
      ∫ w, Z w ∂μ := hMean.trans_eq (integral_congr_ae (ae_of_all _ hZeq))
  have hX2 : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have hnn (w : Ω) : 0 ≤ Z w := le_max_left _ _
  have hdom (w : Ω) : Z w ≤ |X w| := by
    rw [← hZeq w]
    exact (min_le_left _ _).trans (max_le (le_abs_self _) (abs_nonneg _))
  have hZm : Measurable Z := measurable_const.max (hmX.min hmY)
  have hZ : MemLp Z 2 μ := hX2.abs.mono' hZm.aestronglyMeasurable
    (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hnn w)] using hdom w)
  have hmin := le_min hσN hτN
  have hconst : (1/1000:ℝ)*Real.sqrt N ≤
      min (Real.sqrt (∫ w, X w ^ 2 ∂μ)) (Real.sqrt (∫ w, Y w ^ 2 ∂μ))/128 := by
    linarith only [hmin,Real.sqrt_nonneg N]
  refine ⟨hZ, hconst.trans hMeanZ, ?_⟩
  refine (integral_mono hZ.integrable_sq hX2.integrable_sq ?_).trans hvX'
  intro w
  simpa only [sq_abs] using pow_le_pow_left₀ (hnn w) (hdom w) 2

set_option maxHeartbeats 700000 in
theorem comb_early_tooth_moments {D : CombDesign} (hD : D.allowed) {n : ℕ}
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ i, u i ∈ combCheckpointBand)
    (E L : Finset (Fin n)) (hEL : Disjoint E L) {N : ℝ}
    (hN : 1568/3 ≤ N) (hElo : N/8 ≤ (E.card:ℝ)) (hEhi : (E.card:ℝ) ≤ N)
    (hLlo : N/8 ≤ (L.card:ℝ)) :
    let μ := Measure.pi fun i => combReturnRowKernel D (label i) (u i)
    let X (J : Finset (Fin n)) (w : Fin n → ℝ × Bool) :=
      ∑ i ∈ J, combReturnScore (w i).2 (u i) (w i).1
    let Y (w : Fin n → ℝ × Bool) := max 0 (min (X E w) (-X L w))
    MemLp Y 2 μ ∧ (1/1000:ℝ)*Real.sqrt N ≤ (∫ w, Y w ∂μ) ∧
      (∫ w, Y w^2 ∂μ) ≤ 196*N := by
  classical
  intro μ X Y
  let ν (i : Fin n) := combReturnRowKernel D (label i) (u i)
  letI (i : Fin n) := comb_return_row_markov hD (label i)
  letI (i : Fin n) : IsProbabilityMeasure (ν i) := by dsimp only [ν]; infer_instance
  letI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let f (i : Fin n) (w : ℝ × Bool) := combReturnScore w.2 (u i) w.1
  let Z (i : Fin n) (w : Fin n → ℝ × Bool) := f i (w i)
  have hf (i : Fin n) : Measurable (f i) := measurable_combReturnScore _
  have hm (i : Fin n) : Measurable (Z i) := (hf i).comp (measurable_pi_apply i)
  have hmX (J : Finset (Fin n)) : Measurable (X J) := Finset.measurable_sum _ fun i _ => hm i
  have hagree (J : Finset (Fin n)) (w z : Fin n → ℝ × Bool)
      (h : ∀ i ∈ J, w i = z i) : X J w = X J z :=
    sum_congr rfl (fun i hi => by rw [h i hi])
  have hXY : IndepFun (X E) (X L) μ :=
    comb_early_indep_of_agree ν hEL (hmX E) (hmX L) (hagree E) (hagree L)
  let v (J : Finset (Fin n)) := ∫ w, X J w ^ 2 ∂μ
  have hmom (J : Finset (Fin n)) :
      MemLp (X J) 4 μ ∧ (∫ w, X J w ∂μ) = 0 ∧
      3*(J.card:ℝ) ≤ v J ∧ v J ≤ 196*(J.card:ℝ) ∧
      (∫ w, X J w ^ 4 ∂μ) ≤ 3*(v J)^2 + 196*(v J) :=
    comb_early_score_sum_moments hD label u hu J
  obtain ⟨hE4,hE0,hEv,hEv',hEq⟩ := hmom E
  obtain ⟨hL4,hL0,hLv,_,hLq⟩ := hmom L
  have hvE : 3*N/8 ≤ v E := by linarith only [hEv,hElo]
  have hvL : 3*N/8 ≤ (∫ w, (-X L w)^2 ∂μ) := by
    simp only [neg_sq]
    change 3*N/8 ≤ v L
    linarith only [hLv,hLlo]
  have hvE' : v E ≤ 196*N := hEv'.trans (mul_le_mul_of_nonneg_left hEhi (by norm_num))
  have hτ0 : (∫ w, -X L w ∂μ) = 0 := by rw [integral_neg,hL0,neg_zero]
  have hτ4 : (∫ w, (-X L w) ^ 4 ∂μ) ≤
      3*(∫ w, (-X L w)^2 ∂μ)^2 + 196*(∫ w, (-X L w)^2 ∂μ) := by
    simpa only [Even.neg_pow (show Even (4:ℕ) by decide),neg_sq] using hLq
  exact tooth_min_moments hXY.neg_right (hmX E) (hmX L).neg hE4 hL4.neg
    hE0 hτ0 hN hvE hvL hvE' hEq hτ4

#print axioms comb_early_tooth_moments

end

end GW.LEANFULLC
