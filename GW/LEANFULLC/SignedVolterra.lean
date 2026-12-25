import GW.LEANANN.Annular

/-! Keep the signed starting value in the propagation for ESM (R4). -/

open Set

namespace GW.LEANFULLC

/-- Subtract the solution for a constant starting value and propagate the
residual. The transport and annular score errors are unchanged by the
subtraction. -/
theorem signed_annular_propagation {a b J C R D T : ℝ} {A E : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hJ : J ≠ 0)
    (hA : ContinuousOn A (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hanchor : |A a - T| ≤ C - R) (hD : D ≤ C)
    (hscore : ∀ t ∈ Icc a b, |2 * J * t * E t - A t| ≤ D)
    (htransport : ∀ t ∈ Icc a b,
      |A t - A a - ∫ v in a..t, 2 * J * E v| ≤ R) :
    ∀ t ∈ Icc a b, |A t - t * (T / a)| ≤ C * (2 * t / a - 1) := by
  let c := T / a
  let d := c / (2 * J)
  let B (v : ℝ) := A v - v * c
  let G (v : ℝ) := E v - d
  have hc : a * c = T := mul_div_cancel₀ T ha.ne'
  have hd : 2 * J * d = c := mul_div_cancel₀ c (mul_ne_zero (by norm_num) hJ)
  have hb : ContinuousOn B (Icc a b) := hA.sub (continuousOn_id.mul continuousOn_const)
  have hg : ContinuousOn G (Icc a b) := hE.sub continuousOn_const
  have hbase : |B a| ≤ C - R := by simpa only [B, hc] using hanchor
  have hsc (t : ℝ) (ht : t ∈ Icc a b) : |2 * J * t * G t - B t| ≤ D := by
    have hid : 2 * J * t * G t - B t = 2 * J * t * E t - A t := by
      dsimp only [G, B]
      linear_combination -t * hd
    rw [hid]
    exact hscore t ht
  have htr (t : ℝ) (ht : t ∈ Icc a b) :
      |B t - B a - ∫ v in a..t, 2 * J * G v| ≤ R := by
    have hid (v : ℝ) : 2 * J * G v = 2 * J * E v - c := by
      dsimp only [G]
      rw [mul_sub, hd]
    have hi : IntervalIntegrable (fun v => 2 * J * E v) MeasureTheory.volume a t :=
      (continuousOn_const.mul (hE.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    have heq : B t - B a - (∫ v in a..t, 2 * J * G v) =
        A t - A a - (∫ v in a..t, 2 * J * E v) := by
      simp_rw [hid]
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const]
      simp only [B, smul_eq_mul]
      ring
    rw [heq]
    exact htransport t ht
  exact LEANANN.annular_propagation ha hab hb hg hbase hD hsc htr

#print axioms signed_annular_propagation

end GW.LEANFULLC
