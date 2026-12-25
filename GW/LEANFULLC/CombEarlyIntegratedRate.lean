import GW.LEANFULLC.CombEarlyIntegratedScore
import GW.LEANFULLC.CombEarlyErrorScale

/-! The two errors of (S10.15) are smaller than the signed score scale
at the construction sample sizes. -/

open Filter
open scoped Topology

namespace GW.LEANFULLC

open LEANJ4A

noncomputable section

private theorem eventual_comb_early_rectangle_error :
    ∀ᶠ n : ℕ in atTop,
      combEarlyRectangleError n ≤ 10*(n:ℝ)^(-7/16:ℝ)+100*(n:ℝ)^(-7/8:ℝ) := by
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := (LeanHalv.power_log_vanishes (p := -1/8) (by norm_num) 1).comp hcast
  filter_upwards [eventually_ge_atTop (2:ℕ), hlog.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with n hn hpow
  let t := (n:ℝ)
  let u := 20*Real.log (t+1)
  have ht₂ : 2 ≤ t := by
    change (2:ℝ) ≤ (n:ℝ)
    exact_mod_cast hn
  have ht : 0 < t := by linarith only [ht₂]
  have hpow' : t^(-1/8:ℝ)*Real.log t ≤ 1/2 := by
    simpa only [Function.comp_apply,Real.rpow_one] using hpow
  have ht' : t^(-1/8:ℝ)*t^(1/8:ℝ) = 1 := by
    rw [← Real.rpow_add ht]; norm_num
  have hlog' : Real.log t ≤ t^(1/8:ℝ)/2 := by
    have h := mul_le_mul_of_nonneg_right hpow' (Real.rpow_nonneg ht.le (1/8:ℝ))
    convert h using 1
    · rw [mul_right_comm,ht',one_mul]
    · ring
  have hlog₂ : Real.log (t+1) ≤ 2*Real.log t := by
    calc
      _ ≤ Real.log (2*t) := (Real.log_le_log_iff (by positivity) (by positivity)).2 (by linarith only [ht₂])
      _ = Real.log 2+Real.log t := Real.log_mul (by norm_num) ht.ne'
      _ ≤ _ := by linarith only [(Real.log_le_log_iff (by norm_num) ht).2 ht₂]
  have hu : u ≤ 20*t^(1/8:ℝ) := by dsimp only [u]; linarith only [hlog',hlog₂]
  have hs : Real.sqrt (t*u) ≤ 5*t^(9/16:ℝ) := by
    calc
      _ ≤ Real.sqrt ((5*t^(9/16:ℝ))^2) := by
        apply Real.sqrt_le_sqrt
        rw [mul_pow, ← Real.rpow_mul_natCast ht.le]
        have he : t^((9/16:ℝ)*(2:ℕ)) = t*t^(1/8:ℝ) := by
          rw [show (9/16:ℝ)*(2:ℕ) = 1+1/8 by norm_num, Real.rpow_add ht, Real.rpow_one]
        rw [he]
        have h := mul_le_mul_of_nonneg_left hu ht.le
        have hv : 0 ≤ t*t^(1/8:ℝ) := by positivity
        nlinarith only [h,hv]
      _ = 5*t^(9/16:ℝ) := Real.sqrt_sq (by positivity)
  change (2*Real.sqrt (t*u)+5*u)/t ≤ _
  calc
    _ ≤ (10*t^(9/16:ℝ)+100*t^(1/8:ℝ))/t := by
      apply div_le_div_of_nonneg_right _ ht.le
      linarith only [hs,hu]
    _ = _ := by
      have hquot (p : ℝ) : t^p/t = t^(p-1) := by
        conv_lhs => arg 2; rw [← Real.rpow_one t]
        rw [← Real.rpow_sub ht]
      rw [add_div, mul_div_assoc, mul_div_assoc, hquot, hquot]
      norm_num [t]

set_option maxHeartbeats 600000 in
theorem eventual_comb_early_integrated_remainder {D : CombDesign} (hD : D.allowed)
    {C : ℝ} (hC : 0 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop,
      let n := D.n j
      let h := (n:ℝ)^(-1/3:ℝ)
      C*combEarlyRectangleError n+22*(coarseRadius n)^2*(D.a j/2) ≤ δ*D.a j*h := by
  let β := (1/1000:ℝ)+1/3
  let f (n : ℕ) := C*(10*(n:ℝ)^(β-7/16)+100*(n:ℝ)^(β-7/8))
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ := (tendsto_rpow_neg_atTop (show 0 < (7/16:ℝ)-β by norm_num [β])).comp hcast
  have h₂ := (tendsto_rpow_neg_atTop (show 0 < (7/8:ℝ)-β by norm_num [β])).comp hcast
  have hf : Tendsto f atTop (𝓝 0) := by
    have h₃ := ((h₁.const_mul 10).add (h₂.const_mul 100)).const_mul C
    simpa only [Function.comp_apply, neg_sub, mul_zero,add_zero, f] using h₃
  have hq : Tendsto (fun n : ℕ => 11*(n:ℝ)^(-(1/15):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/15)).comp hcast).const_mul 11)
  have hseq := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hn : Tendsto D.n atTop atTop :=
    (strictMono_nat_of_lt_succ fun j => (hseq j).2.2.2.1).tendsto_atTop
  filter_upwards [hn.eventually eventual_comb_early_rectangle_error,
    hn.eventually ((hf.add hq).eventually_le_const (by simpa only [add_zero] using hδ))] with j hB hsmall
  intro n h
  let a := D.a j
  have ha : 0 < a := (comb_stage_positive hD j).1
  have hnp : (0:ℝ) < n := Nat.cast_pos.2 (comb_stage_positive hD j).2
  have hh : 0 < h := Real.rpow_pos_of_pos hnp _
  have hpow : (n:ℝ)^(-β) ≤ a*h := by
    rw [show -β = -(1/1000:ℝ)+(-1/3) by dsimp only [β]; ring,Real.rpow_add hnp]
    exact mul_le_mul_of_nonneg_right (hseq j).1 hh.le
  have hf₀ : 0 ≤ f n := by dsimp only [f]; positivity
  have hE : C*combEarlyRectangleError n ≤ (a*h)*f n := by
    apply (mul_le_mul_of_nonneg_left hB hC).trans
    calc
      _ = (n:ℝ)^(-β)*f n := by
        have hr (p : ℝ) : (n:ℝ)^(-β)*(n:ℝ)^(β-p) = (n:ℝ)^(-p) := by
          rw [← Real.rpow_add hnp,show -β+(β-p) = -p by ring]
        dsimp only [f]
        calc
          _ = C*(10*((n:ℝ)^(-β)*(n:ℝ)^(β-7/16))+100*((n:ℝ)^(-β)*(n:ℝ)^(β-7/8))) := by
            change C*(10*(n:ℝ)^(-7/16:ℝ)+100*(n:ℝ)^(-7/8:ℝ)) = _
            rw [hr (7/16:ℝ),hr (7/8:ℝ)]
            ring
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow hf₀
  have hcoarse : (coarseRadius n)^2 = h*(n:ℝ)^(-(1/15):ℝ) := by
    dsimp only [coarseRadius,h]
    rw [← Real.rpow_mul_natCast hnp.le, ← Real.rpow_add hnp]
    congr 1
    norm_num
  have hs := mul_le_mul_of_nonneg_left hsmall (mul_nonneg ha.le hh.le)
  rw [hcoarse]
  linarith only [hE, show (a*h)*(f n+11*(n:ℝ)^(-(1/15):ℝ)) ≤ (a*h)*δ from hs]

#print axioms eventual_comb_early_integrated_remainder

end

end GW.LEANFULLC
