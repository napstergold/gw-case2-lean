import GW.LEANFULLC.CombReturnStretch

/-! Oracle score increments and fitted stretch errors at the cell test. -/

open Finset Set

namespace GW.LEANFULLC

noncomputable section

private theorem comb_reciprocal_increment {a b t : ℝ}
    (ha : a ∈ Icc (1/10 : ℝ) 1) (hb : b ∈ Icc (1/10 : ℝ) 1)
    (ht : 1/a-1/b = t/(a*b)) :
    |1/a-1/b| ≤ 205*|t| ∧ (0 ≤ t → t ≤ 1/a-1/b) := by
  have hpos : 0 < a*b := mul_pos (by linarith [ha.1]) (by linarith [hb.1])
  have hlo : (1/100 : ℝ) ≤ a*b := by
    have h := mul_le_mul ha.1 hb.1 (by norm_num) (by linarith [ha.1])
    linarith only [h]
  have hhi : a*b ≤ 1 := mul_le_one₀ ha.2 (by linarith [hb.1]) hb.2
  rw [ht, abs_div, abs_of_pos hpos]
  exact ⟨(div_le_iff₀ hpos).2 (by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 205*(a*b) by linarith) (abs_nonneg t)
    linarith only [h]), fun h =>
    (le_div_iff₀ hpos).2 (mul_le_of_le_one_right h hhi)⟩

/-- The oracle comparison can start at a visit anywhere in the
checkpoint window, including below the lower end of the test range. -/
theorem comb_return_oracle_increment {x u y : ℝ}
    (hx : x ∈ Icc (145/1000 : ℝ) (555/1000))
    (hu : u ∈ Icc (78/100 : ℝ) (87/100))
    (hy : y ∈ Icc (78/100 : ℝ) (87/100)) (middle : Bool) :
    let d := fun t => combReturnScore middle t x
    |d y-d u| ≤ 205*|u-y| ∧ (y ≤ u → u-y ≤ d y-d u) := by
  intro d
  cases middle
  · have ha : 1-u ∈ Icc (1/10 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hb : 1-y ∈ Icc (1/10 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h := comb_reciprocal_increment ha hb (t := u-y) (by
      field_simp [(show 1-u ≠ 0 by linarith [ha.1]), (show 1-y ≠ 0 by linarith [hb.1])])
    simpa only [d,combReturnScore,Bool.false_eq_true,if_false,neg_sub_neg] using
      ⟨h.1, fun (hle : y ≤ u) => h.2 (sub_nonneg.mpr hle)⟩
  · have ha : y-x ∈ Icc (1/10 : ℝ) 1 := ⟨by linarith [hx.2,hy.1], by linarith [hx.1,hy.2]⟩
    have hb : u-x ∈ Icc (1/10 : ℝ) 1 := ⟨by linarith [hx.2,hu.1], by linarith [hx.1,hu.2]⟩
    have h := comb_reciprocal_increment ha hb (t := u-y) (by
      field_simp [(show y-x ≠ 0 by linarith [ha.1]), (show u-x ≠ 0 by linarith [hb.1])])
    exact ⟨h.1, fun hle => h.2 (sub_nonneg.mpr hle)⟩

/-- For a tooth or its inner gap the change from the oracle score at
the actual visit to the fitted score at the common test is bounded
by (S10.9) plus a term proportional to the distance from the test. -/
theorem comb_return_stretch_near_test {D : CombDesign} (h : D.allowed)
    {ι : Type*} (J : Finset ι) (label : ι → Fin 3)
    (T U : ι → ℝ) (middle : ι → Bool) (F : ℝ → ℝ) (hF : Monotone F)
    {y e₀ B w : ℝ} (hy : y ∈ Icc (79/100 : ℝ) (87/100))
    (he₀ : 0 ≤ e₀) (he₁ : e₀ ≤ 1/1000) (he₂ : e₀ ≤ D.peakWidth)
    (herr : ∀ i x, x ∈ combPeakInterval D i → |F x-x| ≤ e₀)
    (hT : ∀ j ∈ J, T j ∈ combPeakInterval D (label j))
    (hU : ∀ j ∈ J, U j ∈ Icc (78/100 : ℝ) (869/1000)) (hB : 0 ≤ B)
    (hnear : ∀ j ∈ J, |U j-y| ≤ w)
    (hforcing : ∀ j ∈ J,
      |∫ x, (F x-x)*combReturnForcing D (label j) (U j) y x ∂combCoreLaw (label j)| ≤ B) :
    |(∑ j ∈ J, combReturnScore (middle j) y (F (T j))) -
      (∑ j ∈ J, combReturnScore (middle j) (U j) (T j))| ≤
      (J.card : ℝ)*(205*w+3*B+80*e₀^2) +
        500*D.peakWidth*(∑ i : Fin 3,
          combReturnDiscrepancy D i (J.filter (fun j => label j = i)) T U middle) := by
  let ξ j := combReturnScore (middle j) (U j) (T j)
  let o j := combReturnScore (middle j) y (T j)
  let f j := combReturnScore (middle j) y (F (T j))
  have hfit := comb_return_score_comparison h J label T U middle F hF hy he₀ he₁ he₂
    herr hT hU hB hforcing
  have horacle : |∑ j ∈ J, (o j-ξ j)| ≤ (J.card : ℝ)*(205*w) := by
    calc
      _ ≤ ∑ j ∈ J, |o j-ξ j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ J, 205*w := sum_le_sum fun j hj => by
        have hu := hU j hj
        have hi := comb_return_oracle_increment (comb_peak_interval_range h (label j) (hT j hj))
          ⟨hu.1, hu.2.trans (by norm_num)⟩ ⟨(by norm_num : (78:ℝ)/100 ≤ 79/100).trans hy.1, hy.2⟩
          (middle j)
        exact hi.1.trans (mul_le_mul_of_nonneg_left (hnear j hj) (by norm_num))
      _ = _ := by simp
  rw [sum_sub_distrib] at hfit horacle
  change |(∑ j ∈ J, f j)-(∑ j ∈ J, ξ j)| ≤ _
  rw [show (∑ j ∈ J, f j)-(∑ j ∈ J, ξ j) =
    ((∑ j ∈ J, f j)-(∑ j ∈ J, o j))+((∑ j ∈ J, o j)-(∑ j ∈ J, ξ j)) by ring]
  refine (abs_add_le _ _).trans ?_
  change |(∑ j ∈ J, f j)-(∑ j ∈ J, o j)| ≤ _ at hfit
  linarith only [add_le_add hfit horacle]

#print axioms comb_return_oracle_increment
#print axioms comb_return_stretch_near_test

end

end GW.LEANFULLC
