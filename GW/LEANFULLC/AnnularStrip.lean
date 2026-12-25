import GW.LEANFULLC.VisitGeometry

/-! The rectangular neighborhood of an annular centre lies inside the
regular strip, and its two charts inherit the same Hölder constant. -/

open Set
open scoped NNReal

namespace GW.LEANFULLC

theorem annular_square_in_diagonal_strip {y D width : ℝ}
    (hy₀ : 0 ≤ y-D) (hy₁ : y+D ≤ 1) (hwidth : 2*D ≤ width) :
    Icc (y-D) (y+D) ×ˢ Icc (y-D) (y+D) ⊆ diagonalStrip width := by
  rintro ⟨t,u⟩ ⟨ht,hu⟩
  refine ⟨⟨⟨hy₀.trans ht.1, ht.2.trans hy₁⟩, ⟨hy₀.trans hu.1, hu.2.trans hy₁⟩⟩, ?_⟩
  change |u - t| ≤ width
  exact abs_le.2 ⟨by linarith [ht.2,hu.1], by linarith [ht.1,hu.2]⟩

theorem holder_annular_rows_of_square {J : ℝ × ℝ → ℝ} {C γ : ℝ≥0} {y D s : ℝ}
    (hs : 0 < s) (hD : 8*s ≤ D) (hγ : γ ≤ 1)
    (hJ : HolderOnWith C γ J (Icc (y-D) (y+D) ×ˢ Icc (y-D) (y+D))) :
    (∀ t ∈ Icc (y-3*s) (y+3*s), ∀ d ∈ Icc (8*s) D,
      |J (t,y+d)-J (y,y+d)| ≤ 3*(C : ℝ)*s^(γ : ℝ)) ∧
    (∀ t ∈ Icc (y-3*s) (y+3*s), ∀ d ∈ Icc (8*s) D,
      |J (y-d,t)-J (y-d,y)| ≤ 3*(C : ℝ)*s^(γ : ℝ)) ∧
    ∀ d ∈ Icc (8*s) D, |J (y,y+d)+J (y-d,y)-2*J (y,y)| ≤ 3*(C : ℝ)*d^(γ : ℝ) := by
  let U := Icc (y-D) (y+D)
  have hY : y ∈ U := ⟨by linarith, by linarith⟩
  have hW (t) (ht : t ∈ Icc (y-3*s) (y+3*s)) : t ∈ U :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hP (d) (hd : d ∈ Icc (8*s) D) : y+d ∈ U :=
    ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hM (d) (hd : d ∈ Icc (8*s) D) : y-d ∈ U :=
    ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hpow : (C : ℝ) * (3*s)^(γ : ℝ) ≤ 3*C*s^(γ : ℝ) := by
    have h₃ : (3 : ℝ)^(γ : ℝ) ≤ 3 := by
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (NNReal.coe_le_coe.mpr hγ)).trans_eq (Real.rpow_one _)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hs.le]
    calc
      _ ≤ (C : ℝ)*(3*s^(γ : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hs.le _)) C.coe_nonneg
      _ = _ := by ring
  have hdist (t) (ht : t ∈ Icc (y-3*s) (y+3*s)) : dist t y ≤ 3*s := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht d hd
    have h := hJ.dist_le_of_le (x := (t,y+d)) (y := (y,y+d))
      ⟨hW t ht,hP d hd⟩ ⟨hY,hP d hd⟩ (d := 3*s)
      (by simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist t ht)
    exact (by simpa only [Real.dist_eq] using h.trans hpow)
  · intro t ht d hd
    have h := hJ.dist_le_of_le (x := (y-d,t)) (y := (y-d,y))
      ⟨hM d hd,hW t ht⟩ ⟨hM d hd,hY⟩ (d := 3*s)
      (by simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hdist t ht)
    exact (by simpa only [Real.dist_eq] using h.trans hpow)
  · intro d hd
    have hd₀ : 0 ≤ d := by linarith [hd.1]
    have hp := hJ.dist_le_of_le (x := (y,y+d)) (y := (y,y)) ⟨hY,hP d hd⟩ ⟨hY,hY⟩
      (d := d) (by simp [Prod.dist_eq, Real.dist_eq, abs_of_nonneg hd₀, hd₀])
    have hm := hJ.dist_le_of_le (x := (y-d,y)) (y := (y,y)) ⟨hM d hd,hY⟩ ⟨hY,hY⟩
      (d := d) (by simp [Prod.dist_eq, Real.dist_eq, abs_of_nonneg hd₀, hd₀])
    rw [Real.dist_eq] at hp hm
    rw [show J (y,y+d)+J (y-d,y)-2*J (y,y) =
      (J (y,y+d)-J (y,y))+(J (y-d,y)-J (y,y)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hp hm).trans (by
      linarith [mul_nonneg C.coe_nonneg (Real.rpow_nonneg hd₀ (γ : ℝ))]))

#print axioms annular_square_in_diagonal_strip
#print axioms holder_annular_rows_of_square

end GW.LEANFULLC
