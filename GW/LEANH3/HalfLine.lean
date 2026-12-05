import GW.LEANH3.ContinuousPath
import GW.LEANH3.BlockLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing the dyadic Gaussian laws to the continuous half-line process. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BigOperators RealInnerProductSpace

namespace GW.LEANH3

open GW.LEANG5

private noncomputable def floorIndex (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(2 : ℝ) ^ n * t⌋₊

private noncomputable def floorTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (floorIndex n t : ℝ≥0) / 2 ^ n

private theorem gridVariance_real (n : ℕ) : (gridVariance n : ℝ) = 1 / 2 ^ n := by
  simp [gridVariance, div_pow]

private theorem tendsto_floorTime (t : ℝ≥0) : Tendsto (fun n => floorTime n t) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h (n : ℕ) : dist (floorTime n t : ℝ) (t : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    have hlo := Nat.floor_le (a := (2 : ℝ) ^ n * t) (by positivity)
    have hhi := Nat.lt_floor_add_one ((2 : ℝ) ^ n * t)
    have hle : (floorTime n t : ℝ) ≤ (t : ℝ) := by
      push_cast [floorTime, floorIndex]
      exact (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using hlo)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, div_pow]
    push_cast [floorTime, floorIndex]
    have hh : (t : ℝ) < ((⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) + 1) / 2 ^ n :=
      (lt_div_iff₀ hpos).mpr ((mul_comm (t : ℝ) (2 ^ n)).trans_lt hhi)
    rw [add_div] at hh
    simp only [one_pow]
    linarith
  exact squeeze_zero (fun _ => dist_nonneg) h
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

private theorem char_at_one_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n => charFun (P.map (X n)) 1) atTop (𝓝 (charFun (P.map Y) 1)) := by
  let phase (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)
  have hp : Continuous phase := by unfold phase; fun_prop
  simp only [charFun_apply_real, Complex.ofReal_one, one_mul, phase,
    integral_map (hX _).aemeasurable hp.measurable.aestronglyMeasurable,
    integral_map hY.aemeasurable hp.measurable.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hp.measurable.comp (hX n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    exact ae_of_all _ fun ω => by simp [Complex.norm_exp]
  · filter_upwards [hlim] with ω hω
    exact (hp.tendsto _).comp hω

private theorem increment_char (r : ℕ) (t : Fin (r + 1) → ℝ≥0) (ht : Monotone t)
    (a : Fin r → ℝ) :
    charFun (dyadicNoiseMeasure.map (fun ω => ∑ i, a i *
      (continuousDyadic (t i.succ) ω - continuousDyadic (t i.castSucc) ω))) 1 =
      Complex.exp (-(↑(∑ i, a i ^ 2 * ((t i.succ : ℝ) - t i.castSucc)) : ℂ) / 2) := by
  let X n (ω : DyadicNoise) := ∑ i, a i *
    (dyadicValue n (floorIndex n (t i.succ)) ω - dyadicValue n (floorIndex n (t i.castSucc)) ω)
  let Y (ω : DyadicNoise) := ∑ i, a i *
    (continuousDyadic (t i.succ) ω - continuousDyadic (t i.castSucc) ω)
  have hX n : Measurable (X n) := Finset.measurable_sum _ fun i _ =>
    ((dyadicValue_measurable _ _).sub (dyadicValue_measurable _ _)).const_mul _
  have hY : Measurable Y := Finset.measurable_sum _ fun i _ =>
    ((measurable_continuousDyadic _).sub (measurable_continuousDyadic _)).const_mul _
  have hm (n : ℕ) : Monotone (fun i => floorIndex n (t i)) := by
    intro i j hij
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (ht hij) (by positivity))
  have hpoint : ∀ᵐ ω ∂dyadicNoiseMeasure, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [ae_continuousDyadic_at_vertex] with ω hω
    have hsingle (s : ℝ≥0) :
        Tendsto (fun n => dyadicValue n (floorIndex n s) ω) atTop (𝓝 (continuousDyadic s ω)) := by
      simp_rw [← hω]
      exact ((continuous_continuousDyadic ω).tendsto _).comp (tendsto_floorTime s)
    exact tendsto_finset_sum _ fun i _ =>
      ((hsingle (t i.succ)).sub (hsingle (t i.castSucc))).const_mul (a i)
  have hformula (n : ℕ) :
      charFun (dyadicNoiseMeasure.map (X n)) 1 =
        Complex.exp (-(↑(∑ i, a i ^ 2 *
          ((floorTime n (t i.succ) : ℝ) - floorTime n (t i.castSucc))) : ℂ) / 2) := by
    rw [show charFun (dyadicNoiseMeasure.map (X n)) 1 = _ from
      dyadic_block_char n r _ (hm n) a]
    congr 4
    apply Finset.sum_congr rfl
    intro i _
    push_cast [floorTime]
    rw [gridVariance_real n]
    ring
  apply tendsto_nhds_unique (char_at_one_tendsto hX hY hpoint)
  simp_rw [hformula]
  have hs : Tendsto (fun n => ∑ i, a i ^ 2 *
      ((floorTime n (t i.succ) : ℝ) - floorTime n (t i.castSucc))) atTop
      (𝓝 (∑ i, a i ^ 2 * ((t i.succ : ℝ) - t i.castSucc))) :=
    tendsto_finset_sum _ fun i _ =>
      ((NNReal.tendsto_coe.mpr (tendsto_floorTime _)).sub
        (NNReal.tendsto_coe.mpr (tendsto_floorTime _))).const_mul _
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (((Complex.continuous_ofReal.continuousAt.tendsto.comp hs).neg).div_const 2)

private theorem product_eval {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) (i : ι) :
    (Measure.pi (fun j => gaussianReal 0 (v j))).map (Function.eval i) =
      gaussianReal 0 (v i) := by
  classical
  ext s hs
  let A (j : ι) := if j = i then s else univ
  rw [Measure.map_apply (measurable_pi_apply i) hs,
    show Function.eval i ⁻¹' s = univ.pi A by
      ext x
      simp only [mem_preimage, mem_univ_pi, Function.eval]
      exact ⟨fun h j => by by_cases hj : j = i <;> simp_all [A],
        fun h => by simpa [A] using h i⟩,
    Measure.pi_pi, Finset.prod_eq_single i]
  · simp [A]
  · intro j _ hj
    simp [A, hj]
  · simp

/-- Every nondecreasing finite chain has the joint product law of Brownian increments. -/
theorem continuousDyadic_joint (r : ℕ) (t : Fin (r + 1) → ℝ≥0) (ht : Monotone t) :
    dyadicNoiseMeasure.map (fun ω (i : Fin r) =>
      continuousDyadic (t i.succ) ω - continuousDyadic (t i.castSucc) ω) =
      Measure.pi (fun i => gaussianReal 0 (t i.succ - t i.castSucc)) := by
  let D (i : Fin r) (ω : DyadicNoise) := continuousDyadic (t i.succ) ω -
    continuousDyadic (t i.castSucc) ω
  let v (i : Fin r) : ℝ≥0 := t i.succ - t i.castSucc
  let ν := Measure.pi (fun i => gaussianReal 0 (v i))
  let e := WithLp.equiv 2 (Fin r → ℝ)
  have hD (i : Fin r) : Measurable (D i) :=
    (measurable_continuousDyadic _).sub (measurable_continuousDyadic _)
  have hV : Measurable (fun ω i => D i ω) := measurable_pi_lambda _ hD
  have he : Measurable e := (PiLp.continuous_equiv 2 _).measurable
  have he' : Measurable e.symm := (PiLp.continuous_equiv_symm 2 _).measurable
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  haveI : IsProbabilityMeasure (dyadicNoiseMeasure.map (e.symm ∘ fun ω i => D i ω)) :=
    isProbabilityMeasure_map (he'.comp hV).aemeasurable
  haveI : IsProbabilityMeasure (ν.map e.symm) := isProbabilityMeasure_map he'.aemeasurable
  have hl : dyadicNoiseMeasure.map (e.symm ∘ fun ω i => D i ω) = ν.map e.symm := by
    apply Measure.ext_of_charFun
    funext a
    have phase : Continuous (fun x : EuclideanSpace ℝ (Fin r) =>
        Complex.exp ((↑(inner x a : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (by fun_prop)
    have phaseR : Continuous (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (by fun_prop)
    have hm (i : Fin r) : (v i : ℝ) = (t i.succ : ℝ) - t i.castSucc :=
      NNReal.coe_sub (ht (Fin.castSucc_le_succ i))
    have hsum (x : Fin r → ℝ) : (inner (e.symm x) a : ℝ) = ∑ i, a i * x i := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, e]
    have hv : Measurable (fun ω => ∑ i, a i * D i ω) :=
      Finset.measurable_sum _ fun i _ => (hD i).const_mul _
    have hw : Measurable (fun (x : Fin r → ℝ) => ∑ i, a i * x i) :=
      Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _
    calc
      _ = charFun (dyadicNoiseMeasure.map (fun ω => ∑ i, a i * D i ω)) 1 := by
        rw [charFun_apply, integral_map (he'.comp hV).aemeasurable phase.measurable.aestronglyMeasurable,
          charFun_apply_real]
        simp only [Complex.ofReal_one, one_mul]
        rw [integral_map hv.aemeasurable phaseR.measurable.aestronglyMeasurable]
        simp only [Function.comp_apply, hsum]
      _ = charFun (ν.map (fun (x : Fin r → ℝ) => ∑ i, a i * x i)) 1 := by
        have hp := weighted_product_char (P := ν) (fun i => measurable_pi_apply i)
          (show ν.map id = _ by rw [Measure.map_id]) (fun i => a i)
        rw [increment_char r t ht, hp]
        simp only [hm]
      _ = _ := by
        rw [charFun_apply_real, charFun_apply (μ := ν.map e.symm),
          integral_map he'.aemeasurable phase.measurable.aestronglyMeasurable]
        simp only [Complex.ofReal_one, one_mul]
        rw [integral_map hw.aemeasurable phaseR.measurable.aestronglyMeasurable]
        simp only [hsum]
  have h := congrArg (Measure.map e) hl
  rw [Measure.map_map he (he'.comp hV), Measure.map_map he he'] at h
  simpa [Function.comp_def, e, D, ν, v, Measure.map_id] using h

private theorem continuousDyadic_marginal (r : ℕ) (t : Fin (r + 1) → ℝ≥0)
    (ht : Monotone t) (i : Fin r) :
    dyadicNoiseMeasure.map (fun ω => continuousDyadic (t i.succ) ω -
      continuousDyadic (t i.castSucc) ω) = gaussianReal 0 (t i.succ - t i.castSucc) := by
  have h := congrArg (Measure.map (Function.eval i)) (continuousDyadic_joint r t ht)
  rwa [Measure.map_map (measurable_pi_apply i)
      (measurable_pi_lambda _ fun j =>
        (measurable_continuousDyadic (t j.succ)).sub (measurable_continuousDyadic (t j.castSucc))),
    product_eval] at h

theorem continuousDyadic_finiteIndependentIncrements :
    GW.LEANBM2.FiniteIndependentIncrements continuousDyadic dyadicNoiseMeasure := by
  intro r t ht
  let D (i : Fin r) (ω : DyadicNoise) :=
    continuousDyadic (t i.succ) ω - continuousDyadic (t i.castSucc) ω
  have hm (i : Fin r) : Measurable (D i) :=
    (measurable_continuousDyadic _).sub (measurable_continuousDyadic _)
  change iIndepFun D dyadicNoiseMeasure
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mpr
  have h (i : Fin r) : dyadicNoiseMeasure.map (D i) = gaussianReal 0 (t i.succ - t i.castSucc) :=
    continuousDyadic_marginal r t ht i
  simp only [h]
  exact continuousDyadic_joint r t ht

theorem continuousDyadic_independentIncrements :
    GW.LEANBM2.IndependentIncrements continuousDyadic dyadicNoiseMeasure :=
  GW.LEANBM2.independentIncrements_of_finite continuousDyadic_finiteIndependentIncrements

theorem continuousDyadic_increment_law {s t : ℝ≥0} (hst : s ≤ t) :
    dyadicNoiseMeasure.map (fun ω => continuousDyadic t ω - continuousDyadic s ω) =
      gaussianReal 0 (t - s) := by
  have hm : Monotone (![s, t] : Fin 2 → ℝ≥0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  exact continuousDyadic_marginal 1 ![s, t] hm 0

theorem ae_continuous_continuousDyadic :
    ∀ᵐ ω ∂dyadicNoiseMeasure, Continuous (continuousDyadic · ω) :=
  ae_of_all _ continuous_continuousDyadic

#print axioms continuousDyadic_joint
#print axioms continuousDyadic_finiteIndependentIncrements
#print axioms continuousDyadic_independentIncrements
#print axioms continuousDyadic_increment_law
#print axioms ae_continuous_continuousDyadic

end GW.LEANH3
