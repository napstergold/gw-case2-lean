import GW.LEANHALV.Scales

/-! The powers of the sample size in the last estimate before (S10.7). -/

open Filter
open scoped Topology

namespace GW.LEANFULLC

/-- Each of the smoothing, collar and weak-score costs is
`o(h n^(-.006))` at the cutoffs in S10.2. -/
theorem comb_approximation_costs (B : ℝ) :
    let smoothing (n : ℝ) :=
      let h := n^(-1/3:ℝ)
      let L := Real.log n
      let b := B*h*L^(1/6:ℝ)
      let S := n^(-1/1000:ℝ)
      let ε := n^(-3/100:ℝ)
      b*(S⁻¹^2+S⁻¹*L)*ε*(1+L)/(h*n^(-6/1000:ℝ))
    let collar (n : ℝ) :=
      let h := n^(-1/3:ℝ)
      let b := B*h*(Real.log n)^(1/6:ℝ)
      let S := n^(-1/1000:ℝ)
      let ε := n^(-3/100:ℝ)
      b*S⁻¹*(n^(2/1000:ℝ)*ε)^(1/2:ℝ)/(h*n^(-6/1000:ℝ))
    let score (n : ℝ) :=
      let h := n^(-1/3:ℝ)
      let L := Real.log n
      let b := B*h*L^(1/6:ℝ)
      let S := n^(-1/1000:ℝ)
      let ε := n^(-3/100:ℝ)
      (b^2+n^(-1/2:ℝ)*L^(1/2:ℝ))*S⁻¹*(ε⁻¹)^3/(h*n^(-6/1000:ℝ))
    Tendsto smoothing atTop (𝓝 0) ∧ Tendsto collar atTop (𝓝 0) ∧ Tendsto score atTop (𝓝 0) := by
  intro smoothing collar score
  have hterm (p q : ℝ) (hp : p < 0) :=
    LeanHalv.power_log_vanishes hp q
  have sm₁ := (hterm (-22/1000) (1/6) (by norm_num)).add
    (hterm (-22/1000) (7/6) (by norm_num))
  have sm₂ := (hterm (-23/1000) (7/6) (by norm_num)).add
    (hterm (-23/1000) (13/6) (by norm_num))
  have hs := (sm₁.add sm₂).const_mul B
  have hc := (hterm (-7/1000) (1/6) (by norm_num)).const_mul B
  have hr := ((hterm (-709/3000) (1/3) (by norm_num)).const_mul (B^2)).add
    (hterm (-209/3000) (1/2) (by norm_num))
  simp only [add_zero,mul_zero] at hs hc hr
  refine ⟨hs.congr' ?_, hc.congr' ?_, hr.congr' ?_⟩
  all_goals apply (eventually_gt_atTop (1:ℝ)).mono
  · intro n hn
    have hn₀ : 0 < n := zero_lt_one.trans hn
    have hl : 0 < Real.log n := Real.log_pos hn
    have h₁ : (n^(-1/1000:ℝ))⁻¹^2*n^(-3/100:ℝ)/n^(-6/1000:ℝ) = n^(-22/1000:ℝ) := by
      rw [← Real.rpow_neg hn₀.le, ← Real.rpow_natCast, ← Real.rpow_mul hn₀.le,
        ← Real.rpow_add hn₀, ← Real.rpow_sub hn₀]
      norm_num
    have h₂ : (n^(-1/1000:ℝ))⁻¹*n^(-3/100:ℝ)/n^(-6/1000:ℝ) = n^(-23/1000:ℝ) := by
      rw [← Real.rpow_neg hn₀.le, ← Real.rpow_add hn₀, ← Real.rpow_sub hn₀]
      norm_num
    have hl₁ : (Real.log n)^(1/6:ℝ)*Real.log n = (Real.log n)^(7/6:ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (Real.log n)]
      rw [← Real.rpow_add hl]
      norm_num
    have hl₂ : (Real.log n)^(7/6:ℝ)*Real.log n = (Real.log n)^(13/6:ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (Real.log n)]
      rw [← Real.rpow_add hl]
      norm_num
    symm
    calc
      smoothing n = B*(((n^(-1/1000:ℝ))⁻¹^2*n^(-3/100:ℝ)/n^(-6/1000:ℝ))*
          ((Real.log n)^(1/6:ℝ)*(1+Real.log n)) +
          ((n^(-1/1000:ℝ))⁻¹*n^(-3/100:ℝ)/n^(-6/1000:ℝ))*
            (((Real.log n)^(1/6:ℝ)*Real.log n)*(1+Real.log n))) := by
        dsimp [smoothing]
        field_simp [(Real.rpow_pos_of_pos hn₀ (-1/3:ℝ)).ne',
          (Real.rpow_pos_of_pos hn₀ (-6/1000:ℝ)).ne']
        ring
      _ = _ := by rw [h₁,h₂]; simp only [mul_add,mul_one,hl₁,hl₂]
  · intro n hn
    have hn₀ : 0 < n := zero_lt_one.trans hn
    have h₁ : (n^(-1/1000:ℝ))⁻¹*(n^(2/1000:ℝ)*n^(-3/100:ℝ))^(1/2:ℝ)/n^(-6/1000:ℝ) =
        n^(-7/1000:ℝ) := by
      rw [← Real.rpow_neg hn₀.le, ← Real.rpow_add hn₀ (y := (2/1000:ℝ)),
        ← Real.rpow_mul hn₀.le, ← Real.rpow_add hn₀, ← Real.rpow_sub hn₀]
      norm_num
    symm
    calc
      collar n = B*((n^(-1/1000:ℝ))⁻¹*(n^(2/1000:ℝ)*n^(-3/100:ℝ))^(1/2:ℝ)/
          n^(-6/1000:ℝ))*(Real.log n)^(1/6:ℝ) := by
        dsimp [collar]
        field_simp [(Real.rpow_pos_of_pos hn₀ (-1/3:ℝ)).ne',
          (Real.rpow_pos_of_pos hn₀ (-6/1000:ℝ)).ne']
        ring
      _ = _ := by rw [h₁]; ring
  · intro n hn
    have hn₀ : 0 < n := zero_lt_one.trans hn
    have hlog := Real.log_pos hn
    have hH : (n^(-1/1000:ℝ))⁻¹*((n^(-3/100:ℝ))⁻¹)^3 =
        n^(91/1000:ℝ) := by
      rw [← Real.rpow_neg hn₀.le, ← Real.rpow_neg hn₀.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hn₀.le, ← Real.rpow_add hn₀]
      norm_num
    have hpow {x a b : ℝ} (hx : 0 ≤ x) (hab : a*2 = b) : (x^a)^2 = x^b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
      rw [hab]
    have h₁ : n^(-2/3:ℝ)*n^(91/1000:ℝ)/(n^(-1/3:ℝ)*n^(-6/1000:ℝ)) =
        n^(-709/3000:ℝ) := by
      rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀, ← Real.rpow_sub hn₀]
      norm_num
    have h₂ : n^(-1/2:ℝ)*n^(91/1000:ℝ)/(n^(-1/3:ℝ)*n^(-6/1000:ℝ)) =
        n^(-209/3000:ℝ) := by
      rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀, ← Real.rpow_sub hn₀]
      norm_num
    symm
    dsimp only [score]
    rw [mul_assoc (_+_),hH,mul_pow,mul_pow,
      hpow hn₀.le (by norm_num : (-1/3:ℝ)*2 = -2/3),
      hpow hlog.le (by norm_num : (1/6:ℝ)*2 = 1/3)]
    calc
      _ = B^2*(n^(-2/3:ℝ)*n^(91/1000:ℝ)/(n^(-1/3:ℝ)*n^(-6/1000:ℝ)))*(Real.log n)^(1/3:ℝ) +
          (n^(-1/2:ℝ)*n^(91/1000:ℝ)/(n^(-1/3:ℝ)*n^(-6/1000:ℝ)))*(Real.log n)^(1/2:ℝ) := by ring
      _ = _ := by rw [h₁,h₂]; ring

#print axioms comb_approximation_costs

end GW.LEANFULLC
