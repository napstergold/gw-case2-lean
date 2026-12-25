import GW.LEANANN3.Chart
import GW.LEANHALV.Scales

/-! Split the first radial moment at the local fitting buffer. -/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace GW.LEANFULLC

/-- The local sup norm controls the inner band, and the integrated
squared error controls the outer band. -/
theorem prefix_buffered_first_moment {e : ℝ → ℝ} {a b D Δ m E : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbD : b ≤ D) (hΔ : 0 ≤ Δ) (hm : 0 ≤ m)
    (he : Measurable e) (hinner : ∀ d ∈ Icc a b, |e d| ≤ Δ)
    (houter : ∀ d ∈ Icc b D, |e d| ≤ m)
    (hE : Real.sqrt (∫ d in b..D, (e d)^2) ≤ E) :
    (∫ d in Icc a D, |e d|/d) ≤ Δ*Real.log (b/a)+E/Real.sqrt b := by
  have hb := ha.trans_le hab
  have hl₁ := (LEANANN3.radial_integrability ha hab he hΔ hΔ hinner).2.2.2
  have hl₂ := (LEANANN3.radial_integrability hb hbD he hΔ hm houter).2.2.2
  have hlp : MemLp e 2 (volume.restrict (Ioc b D)) :=
    MemLp.of_bound he.aestronglyMeasurable m ((ae_restrict_mem measurableSet_Ioc).mono fun d hd => by
      simpa only [Real.norm_eq_abs] using houter d ⟨hd.1.le,hd.2⟩)
  have hi : IntervalIntegrable (fun d : ℝ => Δ*d⁻¹) volume a b := by
    apply (continuousOn_const.mul (continuousOn_id.inv₀ _)).intervalIntegrable
    rw [uIcc_of_le hab]
    exact fun d hd => (ha.trans_le hd.1).ne'
  have h₁ : (∫ d in a..b, |e d|/d) ≤ Δ*Real.log (b/a) := by
    rw [← integral_inv_of_pos ha hb, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hl₁ hi (fun d hd => ?_)
    simpa only [div_eq_mul_inv] using (div_le_div_of_nonneg_right (hinner d hd) (ha.trans_le hd.1).le)
  have h₂ := (LEANC3.radial_error_l2 hb hbD hlp).trans
    (div_le_div_of_nonneg_right hE (Real.sqrt_nonneg _))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hab.trans hbD),
    ← intervalIntegral.integral_add_adjacent_intervals hl₁ hl₂]
  exact add_le_add h₁ h₂

/-- On the halving scale the weighted first moment is bounded by a
fixed multiple of the trial error times the sample logarithm. -/
theorem prefix_halving_first_moment_budget {Δ c L B E a : ℝ}
    (hΔ : 0 ≤ Δ) (hc : 0 < c) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hlog : Real.log ((c/L)/a) ≤ L) (hE : E ≤ B*Δ*L^(1/6 : ℝ)) :
    Δ*Real.log ((c/L)/a)+E/Real.sqrt (c/L) ≤ (1+B/Real.sqrt c)*(Δ*L) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hpow : L^(1/6 : ℝ) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hE' := hE.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hB hΔ))
  have hsqrt : B*Δ*Real.sqrt L / Real.sqrt (c/L) = (B/Real.sqrt c)*(Δ*L) := by
    rw [Real.sqrt_div hc.le, div_div_eq_mul_div, mul_assoc (B*Δ),
      Real.mul_self_sqrt hL₀.le]
    ring
  calc
    _ ≤ Δ*L + (B*Δ*Real.sqrt L)/Real.sqrt (c/L) :=
      add_le_add (mul_le_mul_of_nonneg_left hlog hΔ)
        (div_le_div_of_nonneg_right hE' (Real.sqrt_nonneg _))
    _ = _ := by rw [hsqrt]; ring

/-- A fixed positive Hölder exponent makes the density cost vanish for
every window with a polynomially shrinking width, even with a log factor. -/
theorem prefix_holder_power_budget {γ p K : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hK : 0 ≤ K)
    (q : ℝ) :
    let B (n : ℝ) := K^γ*(n^(-(p*γ))*(Real.log n)^q)
    Tendsto B atTop (𝓝 0) ∧ ∀ n > (1 : ℝ), ∀ w ∈ Icc 0 (K*n^(-p)),
      w^γ*(Real.log n)^q ≤ B n := by
  intro B
  refine ⟨?_, fun n hn w hw => ?_⟩
  · have h := (LeanHalv.power_log_vanishes (neg_neg_of_pos (mul_pos hp hγ)) q).const_mul (K^γ)
    simpa only [mul_zero] using h
  · have hn₀ := zero_lt_one.trans hn
    have hpow := Real.rpow_le_rpow hw.1 hw.2 hγ.le
    rw [Real.mul_rpow hK (Real.rpow_nonneg hn₀.le _), ← Real.rpow_mul hn₀.le, neg_mul] at hpow
    exact (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (Real.log_pos hn).le _)).trans_eq
      (by dsimp [B]; ring)

#print axioms prefix_buffered_first_moment
#print axioms prefix_halving_first_moment_budget
#print axioms prefix_holder_power_budget

end GW.LEANFULLC
