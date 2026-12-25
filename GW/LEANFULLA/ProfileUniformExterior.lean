import GW.LEANFULLA.ProfileFixedExterior
import GW.LEANFULLA.FixedOracleMesh

/-! The level expansion of the retained oracle on a fixed window. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANI1 (cutoff)
open LEANFBALL (movingOracle)

/-- Expanding the signed reciprocal at level zero leaves a quadratic
error. This applies to either sign of a retained mark. -/
private theorem reciprocal_level_error {r b K z g : ℝ} (hr : 0 ≤ r)
    (hb : 0 < b) (hz : |z| ≤ K) (hsmall : r*K ≤ b/2)
    (hg : b ≤ |g|) :
    |r*(1/(g+r*z))-r*(1/g)+z*(r*(1/g))^2| ≤
      (2*r*K^2/b)*(r*(1/g))^2 := by
  have hδ : |r*z| ≤ r*K := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hz hr
  have hgp : b/2 ≤ |g+r*z| := by
    have h := abs_add_le (g+r*z) (-(r*z))
    rw [add_neg_cancel_right,abs_neg] at h
    linarith only [hg,h,hδ,hsmall]
  have hg₀ : g ≠ 0 := by
    intro h
    simp [h] at hg
    linarith
  have hgp₀ : g+r*z ≠ 0 := by
    intro h
    simp [h] at hgp
    linarith
  have hexact :
      r*(1/(g+r*z))-r*(1/g)+z*(r*(1/g))^2 =
        (r*z^2/(g+r*z))*(r*(1/g))^2 := by
    field_simp [hg₀,hgp₀]
    ring
  rw [hexact,abs_mul,abs_of_nonneg (sq_nonneg (r*(1/g))),abs_div,
    abs_of_nonneg (mul_nonneg hr (sq_nonneg z))]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hsq : z^2 ≤ K^2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  calc
    _ ≤ (r*K^2)/(b/2) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq hr) (by linarith)
      |>.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hgp)
    _ = _ := by ring

/-- The same error bound applies to every retained oracle summand, with
the square of that summand at the true level as its weight. -/
theorem mixed_oracle_increment_level_error {y α K z a c : ℝ} {n : ℕ}
    (hr : 0 ≤ LEANI1.scale n) (hb : 0 < cutoff α n)
    (hy₀ : cutoff α n ≤ y) (hy₁ : cutoff α n ≤ 1-y)
    (hz : |z| ≤ K) (hsmall : LEANI1.scale n*K ≤ cutoff α n/2) (o : Cell) :
    |mixedOracleIncrement y α z a c n o - mixedOracleIncrement y α 0 a c n o +
      z*(mixedOracleIncrement y α 0 a c n o)^2| ≤
      (2*LEANI1.scale n*K^2/cutoff α n)*(mixedOracleIncrement y α 0 a c n o)^2 := by
  classical
  let r := LEANI1.scale n
  let b := cutoff α n
  let W := Ioc (y+r*a) (y+r*c)
  have ht (v : ℝ) (hv : b ≤ |y-v|) :
      |r*(1/(y+r*z-v))-r*(1/(y-v))+z*(r*(1/(y-v)))^2| ≤
        (2*r*K^2/b)*(r*(1/(y-v)))^2 := by
    rw [show y+r*z-v = y-v+r*z by ring]
    exact reciprocal_level_error hr hb hz hsmall hv
  change |r*mixedMovingOracle y b W (fun _ => y+r*z) o -
      r*mixedMovingOracle y b W (fun _ => y+r*0) o +
      z*(r*mixedMovingOracle y b W (fun _ => y+r*0) o)^2| ≤
    (2*r*K^2/b)*(r*mixedMovingOracle y b W (fun _ => y+r*0) o)^2
  rcases o with t | p | t
  · by_cases h : t ∈ W
    · simpa only [mixedMovingOracle,Sum.elim_inl,indicator_of_mem h,mul_zero,add_zero,sub_zero] using
        ht 0 (by simpa only [sub_zero,abs_of_nonneg (hb.le.trans hy₀)] using hy₀)
    · simp only [mixedMovingOracle,Sum.elim_inl,indicator_of_not_mem h,mul_zero,sub_zero,
        zero_pow (by decide : 2 ≠ 0),add_zero,abs_zero,le_refl]
  · simp only [mixedMovingOracle,Sum.elim_inr,Sum.elim_inl,movingOracle,
      show (1 : Fin 3) ≠ 0 by decide,if_false,if_true,mul_zero,add_zero]
    by_cases h₁ : p.1 ∈ W ∧ y+b ≤ p.2
    · have hg : b ≤ |y-p.2| := le_abs.mpr (Or.inr (by linarith [h₁.2]))
      simpa only [h₁,if_true] using ht p.2 hg
    · by_cases h₂ : p.2 ∈ W ∧ p.1 ≤ y-b
      · have hg : b ≤ |y-p.1| := le_abs.mpr (Or.inl (by linarith [h₂.2]))
        simpa only [h₁,h₂,if_false,if_true] using ht p.1 hg
      · simp only [h₁,h₂,if_false,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),
          add_zero,abs_zero,le_refl]
  · by_cases h : t ∈ W
    · simpa only [mixedMovingOracle,Sum.elim_inr,indicator_of_mem h,mul_zero,add_zero] using
        ht 1 (by rw [abs_of_nonpos (by linarith : y-1 ≤ 0)]; linarith)
    · simp only [mixedMovingOracle,Sum.elim_inr,indicator_of_not_mem h,mul_zero,sub_zero,
        zero_pow (by decide : 2 ≠ 0),add_zero,abs_zero,le_refl]

/-- The observed oracle information is the sum of the squared, scaled
scores at the true level. -/
def mixedOracleLevelInformation (y α R : ℝ) (n : ℕ) (cells : CellSample n) (p : ℝ) : ℝ :=
  ∑ i, (mixedOracleIncrement y α 0 (-R) p n (cells i))^2

/-- Summing the reciprocal expansion keeps the information of the
actual prefix as the error budget. -/
theorem mixed_oracle_window_level_error {y α R K z p : ℝ} {n : ℕ}
    (hr : 0 ≤ LEANI1.scale n) (hb : 0 < cutoff α n)
    (hy₀ : cutoff α n ≤ y) (hy₁ : cutoff α n ≤ 1-y)
    (hz : |z| ≤ K) (hsmall : LEANI1.scale n*K ≤ cutoff α n/2)
    (cells : CellSample n) :
    |mixedOracleWindow y α z R n cells p - mixedOracleWindow y α 0 R n cells p +
      z*mixedOracleLevelInformation y α R n cells p| ≤
      (2*LEANI1.scale n*K^2/cutoff α n)*mixedOracleLevelInformation y α R n cells p := by
  unfold mixedOracleWindow mixedOracleLevelInformation
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact mixed_oracle_increment_level_error hr hb hy₀ hy₁ hz hsmall (cells i)

#print axioms mixed_oracle_increment_level_error
#print axioms mixed_oracle_window_level_error

end GW.LEANFULLA
