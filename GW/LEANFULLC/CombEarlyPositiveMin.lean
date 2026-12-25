import GW.LEANFULLC.CombEarlyFourthMoment

/-! A lower mean for the smaller of two independent signed tooth sums. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GW.LEANFULLC

open private integrable_pow_of_memLp_four from GW.LEANFULLC.CombEarlyFourthMoment

noncomputable section

private theorem positive_part_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : Integrable X μ) :
    Integrable (fun w => max (X w) 0) μ :=
  hX.sup (integrable_zero Ω ℝ μ)

private theorem positive_part_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hX : MemLp X 4 μ) (h0 : ∫ w, X w ∂μ = 0)
    (h2 : ∫ w, X w ^ 2 ∂μ = σ^2) (h4 : (∫ w, X w ^ 4 ∂μ) ≤ 4*σ^4) :
    σ/4 ≤ ∫ w, max (X w) 0 ∂μ := by
  have hI := hX.integrable (by norm_num)
  have hI2 := integrable_pow_of_memLp_four hX (by decide : 2 ≤ 4)
  have hI4 := integrable_pow_of_memLp_four hX (by decide : 4 ≤ 4)
  have hA : 12*σ^2 * (∫ w, X w ^ 2 ∂μ) - (∫ w, X w ^ 4 ∂μ) ≤
      16*σ^3 * (∫ w, |X w| ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hI2.const_mul _) hI4]
    apply integral_mono ((hI2.const_mul _).sub hI4) (hI.abs.const_mul _)
    intro w
    have hp := mul_nonneg (mul_nonneg (abs_nonneg (X w)) (sq_nonneg (|X w|-2*σ)))
      (show 0 ≤ |X w|+4*σ by positivity)
    have hsq := sq_abs (X w)
    have hpow : |X w|^4 = X w^4 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, ← pow_mul]
    calc
       _ = 12*σ^2 * |X w|^2 - |X w|^4 := by simp only [Pi.sub_apply, hsq, hpow]
       _ ≤ 16*σ^3 * |X w| := by nlinarith only [hp]
  have hm : σ/2 ≤ ∫ w, |X w| ∂μ := by
    apply le_of_mul_le_mul_left _ (show 0 < 16 * σ^3 by positivity)
    rw [h2] at hA
    linarith only [show 16*σ^3*(σ/2) = 12*σ^2*σ^2 - 4*σ^4 by ring, hA, h4]
  have he : 2 * (∫ w, max (X w) 0 ∂μ) = ∫ w, |X w| ∂μ := by
    rw [← integral_const_mul]
    calc
      _ = ∫ w, |X w| + X w ∂μ := by
        apply integral_congr_ae
        filter_upwards with w
        rcases le_total 0 (X w) with hx | hx
        · rw [abs_of_nonneg hx, max_eq_left hx]
          ring
        · rw [abs_of_nonpos hx, max_eq_right hx]
          ring
      _ = _ := by rw [integral_add hI.abs hI, h0, add_zero]
  linarith only [he, hm]

private def toothTest (σ x : ℝ) : ℝ :=
  max (max x 0/(2*σ) - (max x 0)^2/(16*σ^2)) 0

private theorem tooth_test_bounds {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 ≤ toothTest σ x ∧ toothTest σ x ≤ 1 ∧ 2*σ*toothTest σ x ≤ max x 0 := by
  let u := max x 0
  have hσ₂ : 0 < 16*σ^2 := by positivity
  have hσ₁ : 0 < 2*σ := by positivity
  change 0 ≤ max (u/(2*σ)-u^2/(16*σ^2)) 0 ∧ _ ∧ _
  refine ⟨le_max_right _ _, ?_, ?_⟩ <;> unfold toothTest
  · change max (u/(2*σ)-u^2/(16*σ^2)) 0 ≤ 1
    apply max_le _ (by norm_num)
    have he : u/(2*σ)-u^2/(16*σ^2) = (8*σ*u-u^2)/(16*σ^2) := by
      field_simp
      ring
    rw [he]
    apply (div_le_iff₀ hσ₂).2
    nlinarith only [sq_nonneg (u-4*σ)]
  · calc
      _ ≤ 2*σ*(u/(2*σ)) :=
        mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (by positivity)) (by dsimp [u]; positivity))
          hσ₁.le
      _ = _ := by change 2*σ*(u/(2*σ)) = u; field_simp

private theorem measurable_toothTest (σ : ℝ) : Measurable (toothTest σ) := by
  unfold toothTest
  fun_prop

private theorem tooth_test_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hX : MemLp X 4 μ) (hXm : Measurable X)
    (h0 : ∫ w, X w ∂μ = 0) (h2 : ∫ w, X w ^ 2 ∂μ = σ^2)
    (h4 : (∫ w, X w ^ 4 ∂μ) ≤ 4*σ^4) :
    (1/16:ℝ) ≤ ∫ w, toothTest σ (X w) ∂μ := by
  let U (w : Ω) := max (X w) 0
  have hU : Integrable U μ := positive_part_integrable (hX.integrable (by norm_num))
  have hI2 := integrable_pow_of_memLp_four hX (by decide : 2 ≤ 4)
  have hdom (w : Ω) : U w ^ 2 ≤ X w ^ 2 := by
    dsimp only [U]
    rcases le_total 0 (X w) with hx | hx
    · rw [max_eq_left hx]
    · rw [max_eq_right hx, zero_pow (by decide)]
      exact sq_nonneg _
  have hU2 : Integrable (fun w => U w ^ 2) μ := hI2.mono'
    ((hXm.max measurable_const).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hdom w)
  have hSq := (integral_mono hU2 hI2 hdom).trans_eq h2
  have hM : σ/4 ≤ ∫ w, U w ∂μ := positive_part_mean hσ hX h0 h2 h4
  have hIt : Integrable (fun w => toothTest σ (X w)) μ := (integrable_const (1:ℝ)).mono'
    ((measurable_toothTest σ).comp hXm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      have h := tooth_test_bounds hσ (X w)
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2.1)
  have hL : (1/8:ℝ) ≤ (∫ w, U w ∂μ)/(2*σ) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hR : (∫ w, U w ^ 2 ∂μ)/(16*σ^2) ≤ (1/16:ℝ) :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  calc
    _ ≤ (∫ w, U w ∂μ)/(2*σ) - (∫ w, U w ^ 2 ∂μ)/(16*σ^2) := by linarith only [hL,hR]
    _ = ∫ w, U w/(2*σ) - U w ^ 2/(16*σ^2) ∂μ := by
      rw [integral_sub (hU.div_const _) (hU2.div_const _), integral_div, integral_div]
    _ ≤ _ := integral_mono ((hU.div_const _).sub (hU2.div_const _)) hIt
      (fun w => le_max_left _ _)

/-- The bound follows from two bounded tests. The product of the tests
is small enough pointwise to fit below both positive parts. -/
theorem comb_early_positive_min_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (hXY : IndepFun X Y μ)
    (hx : Measurable X) (hy : Measurable Y) (hxL : MemLp X 4 μ) (hyL : MemLp Y 4 μ)
    (hx0 : ∫ w, X w ∂μ = 0) (hy0 : ∫ w, Y w ∂μ = 0)
    (hx2 : ∫ w, X w ^ 2 ∂μ = σ^2) (hy2 : ∫ w, Y w ^ 2 ∂μ = τ^2)
    (hx4 : (∫ w, X w ^ 4 ∂μ) ≤ 4*σ^4) (hy4 : (∫ w, Y w ^ 4 ∂μ) ≤ 4*τ^4) :
    min σ τ/128 ≤ ∫ w, min (max (X w) 0) (max (Y w) 0) ∂μ := by
  let A (w : Ω) := toothTest σ (X w)
  let B (w : Ω) := toothTest τ (Y w)
  let c := min σ τ
  have hc : 0 ≤ c := le_min hσ.le hτ.le
  have hA := (measurable_toothTest σ).comp hx
  have hB := (measurable_toothTest τ).comp hy
  have hEA : (1/16:ℝ) ≤ ∫ w, A w ∂μ := tooth_test_mean hσ hxL hx hx0 hx2 hx4
  have hEB : (1/16:ℝ) ≤ ∫ w, B w ∂μ := tooth_test_mean hτ hyL hy hy0 hy2 hy4
  have hAB : IndepFun A B μ := hXY.comp (measurable_toothTest σ) (measurable_toothTest τ)
  have hb (w : Ω) := tooth_test_bounds hσ (X w)
  have hd (w : Ω) := tooth_test_bounds hτ (Y w)
  have hp (w : Ω) : 2*c*(A w*B w) ≤ min (max (X w) 0) (max (Y w) 0) := by
    have ha : 0 ≤ A w := (hb w).1
    have hb' : 0 ≤ B w := (hd w).1
    refine le_min ?_ ?_
    · calc
        _ ≤ 2*σ*(A w*1) := by
          gcongr
          · exact min_le_left _ _
          · exact (hd w).2.1
        _ ≤ _ := by simpa only [mul_one] using (hb w).2.2
    · calc
        _ = 2*c*(B w*A w) := by ring
        _ ≤ 2*τ*(B w*1) := by
          gcongr
          · exact min_le_right _ _
          · exact (hb w).2.1
        _ ≤ _ := by simpa only [mul_one] using (hd w).2.2
  have hMin : Integrable (fun w => min (max (X w) 0) (max (Y w) 0)) μ :=
    (positive_part_integrable (hxL.integrable (by norm_num))).inf
      (positive_part_integrable (hyL.integrable (by norm_num)))
  have hProd : Integrable (fun w => 2*c*(A w*B w)) μ := hMin.mono'
    ((hA.mul hB).const_mul _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hc) (mul_nonneg (hb w).1 (hd w).1))]
      exact hp w)
  calc
    _ = 2*c*((1/16:ℝ)*(1/16)) := by ring
    _ ≤ 2*c*((∫ w, A w ∂μ)*(∫ w, B w ∂μ)) := by gcongr
    _ = ∫ w, 2*c*(A w*B w) ∂μ := by
      rw [integral_const_mul]
      exact congrArg (fun r : ℝ => 2*c*r)
        (hAB.integral_mul hA.aestronglyMeasurable hB.aestronglyMeasurable).symm
    _ ≤ _ := integral_mono hProd hMin hp

#print axioms comb_early_positive_min_mean

end

end GW.LEANFULLC
