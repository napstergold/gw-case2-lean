import GW.LEANFULLC.CombReturnSlabTail
import GW.LEANEMP.Bernstein

/-! Integrating the slab tail on the scale of (S10.11). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

/-- Above the local scale `h`, the cubic tail is bounded by the
linear exponential with the same value at `h`. It costs at most
`h * exp(-c) / c` to integrate this bound. -/
theorem comb_return_slab_tail_integral {c n h : ℝ} (hc : 0 < c) (hn : 0 < n)
    (hh : 0 < h) (hscale : n*h^3 = 1) :
    (∫⁻ x in Ioi h, ENNReal.ofReal (Real.exp (-(c*n*x^3)))) ≤
      ENNReal.ofReal (h*Real.exp (-c)/c) := by
  let a := -(c*n*h^2)
  have ha : a < 0 := neg_neg_of_pos (by positivity)
  have hah : a*h = -c := by dsimp [a]; linear_combination -c*hscale
  have hh' : a = -c/h := (eq_div_iff hh.ne').2 hah
  calc
    _ ≤ ∫⁻ x in Ioi h, ENNReal.ofReal (Real.exp (a*x)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx₀ : 0 < x := hh.trans hx
      have hsq : h^2 ≤ x^2 := pow_le_pow_left₀ hh.le hx.le 2
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      dsimp [a]
      have hsq' := mul_le_mul_of_nonneg_right hsq (show 0 ≤ c*n*x by positivity)
      nlinarith only [hsq']
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi ha h)
        (ae_of_all _ fun _ => Real.exp_nonneg _), integral_exp_mul_Ioi ha, hah, hh']
      congr 1
      field_simp [ne_of_gt hc, ne_of_gt hh]; ring

/-- A slab with expected count `n p` has at least half that many rows
outside an event of measure at most `2 exp (-n p / 100)`. -/
theorem comb_return_low_slab_count {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) {A : Set α} (hA : MeasurableSet A)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hp : ∀ i, μ.real (X i ⁻¹' A) = p)
    (hn : 0 < n) :
    μ {w | (∑ i, A.indicator (fun _ => (1 : ℝ)) (X i w)) ≤ (n : ℝ)*p/2} ≤
      ENNReal.ofReal (2*Real.exp (-((n : ℝ)*p/100))) := by
  let b := (n : ℝ)*p
  have hb : 0 < b := by dsimp [b]; positivity
  have hbern := GW.LEANEMP.bernstein_count (μ := μ) Finset.univ hX hi hA p hp₀.le hp₁
    (fun i _ => hp i) (show 0 < b/100 by positivity)
  simp only [Finset.card_univ, Fintype.card_fin] at hbern
  let L : Set Ω := {w | (∑ i, A.indicator (fun _ => (1 : ℝ)) (X i w)) ≤ b/2}
  change μ L ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ L)]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono (μ := μ) ?_ (measure_ne_top _ _)).trans hbern
  intro w hw
  have hh : Real.sqrt (b*(b/100)) = b/10 := by
    rw [show b*(b/100) = (b/10)^2 by ring, Real.sqrt_sq (by positivity)]
  change _ ≤ |(∑ i, A.indicator (fun _ => (1 : ℝ)) (X i w))-b|
  rw [hh]
  have hcount : (∑ i, A.indicator (fun _ => (1 : ℝ)) (X i w)) ≤ b/2 := hw
  exact (show 2*(b/10)+2*(b/100) ≤ b/2 by linarith only [hb]).trans
    ((show b/2 ≤ -((∑ i, A.indicator (fun _ => (1 : ℝ)) (X i w))-b) by linarith only [hcount]).trans
      (neg_le_abs _))

#print axioms comb_return_slab_tail_integral
#print axioms comb_return_low_slab_count

end GW.LEANFULLC
