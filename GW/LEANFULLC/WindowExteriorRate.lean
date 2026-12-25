import GW.LEANFULLC.WindowTiltRate
import GW.LEANFULLC.PrefixMoment
import GW.LEANUNIF.Scales

/-! Normalization of the two population costs for Hölder visits. -/

open Filter
open scoped Topology

namespace GW.LEANFULLC

open LEANI1 LEANUNIF

open private inv_clock_pow from GW.LEANUNIF.Scales

/-- Both changes in the frozen population integral are negligible per
unit rescaled prefix. The density change uses the Hölder exponent,
and the mark-gap change uses the inverse radius of the middle band. -/
theorem rough_window_freeze_rate {W B M A γ D : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hγ : 0 < γ) (hD : 0 < D) (hD₁ : D ≤ 1) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        let t := clock n
        let r := scale n
        let a := W*(r*t^4)
        let m := B*(r*t^4)
        let d := r*t^24
        2*((2*A*a^γ + M*a/d)*(m*Real.log (D/d)))/(r*Real.log n) ≤ δ n := by
  let G (n : ℝ) := W^γ*(n^(-((1/3:ℝ)*γ))*(Real.log n)^(1/3:ℝ))
  obtain ⟨hG,hpow⟩ := prefix_holder_power_budget hγ (by norm_num : (0:ℝ) < 1/3) hW (1/3)
  change Tendsto G atTop (𝓝 0) at hG
  let δ (n : ℕ) := (4*A*B)*G n+(2*M*W*B)*(clock n^16)⁻¹
  refine ⟨δ, ?_, ?_⟩
  · have h := (((hG.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (4*A*B)).add
      ((inv_clock_pow 16 (by decide)).const_mul (2*M*W*B)))
    simpa only [δ, Function.comp_apply, mul_zero, add_zero] using h
  have hlog := (tendsto_log_inv_cutoff 2).eventually_le_const (by norm_num : (1/3:ℝ) < 1)
  filter_upwards [hlog, eventually_gt_atTop (1 : ℕ)] with n hlog hn
  intro t r a m d
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hL := Real.log_pos hn'
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos
    (mul_pos (zero_lt_one.trans hn') hL) _)
  have ht : 0 < t := Real.rpow_pos_of_pos hL _
  have hd : 0 < d := by dsimp [d]; positivity
  have ht4 : t^4 = Real.log n^(1/3:ℝ) := by
    dsimp [t,clock]
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num
  have hd' : d = cutoff 2 n := by
    dsimp [d,r,t,clock,cutoff]
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hlogD : Real.log (D/d) ≤ Real.log n := by
    calc
      _ ≤ Real.log (cutoff 2 n)⁻¹ := by
        rw [← hd']
        exact Real.log_le_log (div_pos hD hd) (by
          rw [← one_div]; exact div_le_div_of_nonneg_right hD₁ hd.le)
      _ ≤ _ := by simpa only [one_mul] using (div_le_iff₀ hL).mp hlog
  have ha' : a = W*(n : ℝ)^(-(1/3):ℝ) := by
    dsimp only [a]
    rw [ht4]
    change W*cutoff (1/3) n = _
    rw [cutoff_one_third_eq_fitScale hn']
    simp only [LEANANCH.fitScale, neg_div]
  have hpow' : a^γ*t^4 ≤ G n := by
    rw [ht4]
    exact hpow n hn' a ⟨ha,ha'.le⟩
  have hC : 0 ≤ 2*A*a^γ+M*a/d := by positivity
  calc
    _ ≤ 2*((2*A*a^γ+M*a/d)*(m*Real.log n))/(r*Real.log n) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlogD hm) hC) (by norm_num)) (mul_nonneg hr.le hL.le)
    _ = (4*A*B)*(a^γ*t^4)+(2*M*W*B)*(t^16)⁻¹ := by
      rw [show m = B*(r*t^4) from rfl,show d = r*t^24 from rfl]
      nth_rw 2 [show a = W*(r*t^4) from rfl]
      field_simp [hr.ne',ht.ne',hL.ne']; ring
    _ ≤ δ n := add_le_add_right (mul_le_mul_of_nonneg_left hpow' (by positivity)) _

#print axioms rough_window_freeze_rate

end GW.LEANFULLC
