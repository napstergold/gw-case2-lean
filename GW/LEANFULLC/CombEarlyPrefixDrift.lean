import GW.LEANFULLC.CombEarlyScoreBounds

/-! A stretch entirely beyond the buffer pays a drift penalty in
the corresponding signed comparison of (S10.14). -/

open Set Finset

namespace GW.LEANFULLC

open private comb_return_cut_bound from GW.LEANFULLC.CombReturnStretch

noncomputable section

theorem comb_early_exterior_score {D : CombDesign} (hD : D.allowed) {ι : Type*}
    (J : Finset ι) (label : ι → Fin 3) (T U : ι → ℝ) (middle : ι → Bool)
    (F : ℝ → ℝ) (hF : Monotone F) (backward : Bool)
    {y e₀ B s : ℝ} (hy : y ∈ Icc (79/100 : ℝ) (87/100))
    (he₀ : 0 ≤ e₀) (he₁ : e₀ ≤ 1/1000) (he₂ : e₀ ≤ D.peakWidth) (hB : 0 ≤ B)
    (hc : 500*D.peakWidth ≤ 1) (hbudget : 3*B+80*e₀^2 ≤ s/16)
    (herr : ∀ i x, x ∈ combPeakInterval D i → |F x-x| ≤ e₀)
    (hT : ∀ j ∈ J, T j ∈ combPeakInterval D (label j))
    (hU : ∀ j ∈ J, U j ∈ Icc (78/100 : ℝ) (869/1000))
    (hsep : ∀ j ∈ J, if backward then U j ≤ y-s/8 else y+s/8 ≤ U j)
    (hforce : ∀ j ∈ J,
      |∫ x, (F x-x)*combReturnForcing D (label j) (U j) y x ∂combCoreLaw (label j)| ≤ B) :
    let R := ∑ i : Fin 3, combReturnDiscrepancy D i (J.filter (fun j => label j = i)) T U middle
    (if backward then (1 : ℝ) else -1)*∑ j ∈ J, combReturnScore (middle j) y (F (T j)) ≤
      |∑ j ∈ J, combReturnScore (middle j) (U j) (T j)| + R - J.card*(s/16) := by
  intro R
  let X := ∑ j ∈ J, combReturnScore (middle j) (U j) (T j)
  let O := ∑ j ∈ J, combReturnScore (middle j) y (T j)
  let S := ∑ j ∈ J, combReturnScore (middle j) y (F (T j))
  let σ : ℝ := if backward then 1 else -1
  have hs : 0 ≤ s := by nlinarith only [hbudget,hB,sq_nonneg e₀]
  have hR : 0 ≤ R := by
    apply sum_nonneg
    intro i _
    let J' := J.filter (fun j => label j = i)
    change 0 ≤ combReturnDiscrepancy D i J' T U middle
    have ht : BddAbove (range (fun q : ℚ => |combReturnCut D i J' T U middle q|)) :=
      ⟨J'.card, fun _ ⟨q,hq⟩ => hq ▸ comb_return_cut_bound hD i J' T U middle
        (fun j hj => hU j (mem_filter.1 hj).1) q⟩
    exact (abs_nonneg _).trans (le_ciSup ht 0)
  have hfit := comb_return_score_comparison hD J label T U middle F hF hy he₀ he₁ he₂
    herr hT hU hB hforce
  rw [sum_sub_distrib] at hfit
  change |S-O| ≤ (J.card : ℝ)*(3*B+80*e₀^2)+500*D.peakWidth*R at hfit
  have hnoise : σ*X ≤ |X| := by
    cases backward
    · simpa [σ] using neg_le_abs X
    · simpa [σ] using le_abs_self X
  have hperturb : σ*(S-O) ≤ (J.card : ℝ)*(s/16)+R := by
    have hσ : σ*(S-O) ≤ |S-O| := by
      cases backward
      · simpa [σ] using neg_le_abs (S-O)
      · simpa [σ] using le_abs_self (S-O)
    exact (hσ.trans hfit).trans
      (add_le_add (mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _))
        (mul_le_of_le_one_left hR hc))
  have horacle : σ*(O-X) ≤ -(J.card : ℝ)*(s/8) := by
    dsimp only [O,X]
    rw [← sum_sub_distrib, mul_sum]
    calc
      _ ≤ ∑ _j ∈ J, -(s/8) := by
        apply sum_le_sum
        intro j hj
        have hx := comb_peak_interval_range hD (label j) (hT j hj)
        have hu : U j ∈ Icc (78/100 : ℝ) (869/1000) := hU j hj
        have hu' : U j ∈ Icc (78/100 : ℝ) (87/100) := ⟨hu.1,hu.2.trans (by norm_num)⟩
        have hy' : y ∈ Icc (78/100 : ℝ) (87/100) :=
          ⟨(by norm_num : (78:ℝ)/100 ≤ 79/100).trans hy.1,hy.2⟩
        have hd := hsep j hj
        cases backward
        · simp only [Bool.false_eq_true,if_false] at hd
          have hle : y ≤ U j := by linarith only [hd,hs]
          have hi := (comb_return_oracle_increment hx hu' hy' (middle j)).2 hle
          simp only [σ,Bool.false_eq_true,if_false,neg_one_mul]
          linarith only [hi,hd]
        · simp only [if_true] at hd
          have hle : U j ≤ y := by linarith only [hd,hs]
          have hi := (comb_return_oracle_increment hx hy' hu' (middle j)).2 hle
          simp only [σ,if_true,one_mul]
          linarith only [hi,hd]
      _ = _ := by simp [mul_neg, neg_mul]
  change σ*S ≤ |X|+R-J.card*(s/16)
  nlinarith only [hnoise,hperturb,horacle]

#print axioms comb_early_exterior_score

end

end GW.LEANFULLC
