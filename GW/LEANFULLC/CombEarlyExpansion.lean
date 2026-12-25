import GW.LEANFULLC.CombReturnMarks

/-! Population expansion of the weighted early score in (S10.15). -/

namespace GW.LEANFULLC

/-- Under the uniform event-time law, the weights of the middle and
right marks are (u-x) and (1-u). Replacing the fitted denominator
by the true gap in their weighted score costs at most (22b^2). -/
theorem comb_early_weighted_population_expansion
    {x u Fx Fu b : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hu₁ : u ≤ 1)
    (hgap : 43/100 ≤ u-x) (hfit : 43/100 ≤ Fu-Fx)
    (hex : |Fx-x| ≤ b) (heu : |Fu-u| ≤ b) :
    |((u-x)*((1-Fu)/(Fu-Fx))-(1-u)) -
      (-(1-x)*(Fu-u)+(1-u)*(Fx-x))/(u-x)| ≤ 22*b^2 := by
  let A := -(1-x)*(Fu-u)+(1-u)*(Fx-x)
  have hd : 0 < u-x := by linarith only [hgap]
  have hd' : 0 < Fu-Fx := by linarith only [hfit]
  have hb : 0 ≤ b := (abs_nonneg _).trans hex
  have heq : (u-x)*((1-Fu)/(Fu-Fx))-(1-u) = A/(Fu-Fx) := by
    dsimp only [A]
    field_simp [hd'.ne']
    ring
  have hA : |A| ≤ 2*b := by
    calc
      |A| ≤ |-(1-x)*(Fu-u)| + |(1-u)*(Fx-x)| := abs_add_le _ _
      _ = (1-x)*|Fu-u|+(1-u)*|Fx-x| := by
        rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.2 hx₁),
          abs_of_nonneg (sub_nonneg.2 hu₁)]
      _ ≤ 2*b := by
        have h₁ := mul_le_of_le_one_left (abs_nonneg (Fu-u)) (show 1-x ≤ 1 by linarith)
        have h₂ := mul_le_of_le_one_left (abs_nonneg (Fx-x)) (show 1-u ≤ 1 by linarith)
        linarith only [h₁,h₂,hex,heu]
  have hE : |(u-x)-(Fu-Fx)| ≤ 2*b := by
    rw [show (u-x)-(Fu-Fx) = (Fx-x)-(Fu-u) by ring]
    have hh := abs_sub_le (Fx-x) 0 (Fu-u)
    rw [sub_zero,zero_sub,abs_neg] at hh
    linarith only [hh,hex,heu]
  rw [heq,show A/(Fu-Fx)-A/(u-x) = A*((u-x)-(Fu-Fx))/((Fu-Fx)*(u-x)) by
    field_simp [hd.ne',hd'.ne']; ring, abs_div, abs_mul,
    abs_of_pos (mul_pos hd' hd)]
  apply (div_le_iff₀ (mul_pos hd' hd)).2
  have hlo := mul_le_mul hfit hgap (by norm_num : (0:ℝ) ≤ 43/100) hd'.le
  have htop := mul_le_mul hA hE (abs_nonneg _) (show 0 ≤ 2*b by positivity)
  have hbot := mul_le_mul_of_nonneg_right hlo (show 0 ≤ 22*b^2 by positivity)
  nlinarith only [htop,hbot,sq_nonneg b]

#print axioms comb_early_weighted_population_expansion

end GW.LEANFULLC
