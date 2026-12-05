import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open Set

namespace GW.LEANL6

/-- A single parent after division by ns. The mass bound is M*s*d²
and the weight multiplier is V/d. Near and far parents correspond
to d = s and d = 1. The weighted-event inequality is deterministic. -/
theorem parent_centred_cost {n s d L p M V K score : ℝ}
    (hn : 0 < n) (hs : 0 < s) (hd : 0 < d) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hp : p ≤ M*s*d^2)
    (hevent : |score| ≤ (K*(V/d))*(Real.sqrt (n*p*L)+L)) :
    |score/(n*s)| ≤ K*V*(Real.sqrt M*Real.sqrt (L/(n*s))+L/(n*s*d)) := by
  have hns : 0 < n*s := mul_pos hn hs
  have hrad : Real.sqrt (n*p*L) ≤ Real.sqrt M * (d * Real.sqrt (n*s*L)) := by
    calc
      _ ≤ Real.sqrt (M * (d^2 * (n*s*L))) := by
        apply Real.sqrt_le_sqrt
        nlinarith [mul_le_mul_of_nonneg_right hp (mul_nonneg hn.le hL)]
      _ = _ := by rw [Real.sqrt_mul hM, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
  have hsqrt : Real.sqrt (n*s*L) / (n*s) = Real.sqrt (L/(n*s)) := by
    rw [Real.sqrt_mul hns.le, Real.sqrt_div hL]
    apply (div_eq_div_iff hns.ne' (Real.sqrt_pos.2 hns).ne').2
    calc
      _ = Real.sqrt L * (Real.sqrt (n*s) * Real.sqrt (n*s)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hns.le]
  rw [abs_div, abs_of_pos hns]
  calc
    _ ≤ (K*(V/d))*(Real.sqrt (n*p*L)+L)/(n*s) :=
      div_le_div_of_nonneg_right hevent hns.le
    _ ≤ (K*(V/d))*(Real.sqrt M * (d * Real.sqrt (n*s*L))+L)/(n*s) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_right hrad _) (by positivity)) hns.le
    _ = _ := by
      rw [← hsqrt]
      field_simp
      ring

/-- The inverse gaps of a finite dyadic grid have a bound independent of
the number of bands. -/
theorem dyadic_inverse_sum (s : ℝ) (hs : 0 < s) (m : ℕ) :
    (∑ j ∈ Finset.range m, 1/(s*(2:ℝ)^j)) ≤ 2/s := by
  have htel : ∀ k : ℕ, (∑ j ∈ Finset.range k, 1/(s*(2:ℝ)^j)) =
      2/s - 2/(s*(2:ℝ)^k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hpow : (2:ℝ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      ring
  rw [htel]
  exact sub_le_self _ (by positivity)

/-- Assemble all local, remote, far and tail costs. Here d indexes the
effective gap, with near parents assigned s and far or tail parents 1.
The count bound retains logarithmic factors only on the square-root term. -/
theorem centred_cost_bound {ι : Type*} (parents : Finset ι) {d q : ι → ℝ}
    {n s L K N H : ℝ} (hn : 0 < n) (hs : 0 < s) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hcount : (parents.card : ℝ) ≤ N*L)
    (hinv : (∑ i ∈ parents, 1/d i) ≤ H/s)
    (hevent : ∀ i ∈ parents, |q i| ≤
      K*(Real.sqrt (L/(n*s)) + (L/(n*s))*(1/d i))) :
    |∑ i ∈ parents, q i| ≤ K*(N*L*Real.sqrt (L/(n*s)) + H*(L/(n*s^2))) := by
  calc
    _ ≤ ∑ i ∈ parents, |q i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ parents, K*(Real.sqrt (L/(n*s)) + (L/(n*s))*(1/d i)) :=
      Finset.sum_le_sum hevent
    _ = K*((parents.card : ℝ)*Real.sqrt (L/(n*s)) +
        (L/(n*s))*(∑ i ∈ parents, 1/d i)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [nsmul_eq_mul]
    _ ≤ K*(N*L*Real.sqrt (L/(n*s)) + (L/(n*s))*(H/s)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hcount (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left hinv (by positivity))) hK
    _ = _ := by ring

/-- In the manuscript range, the square-root term after counting bands
has order Δ/(L√L), and the linear term has order Δ/L¹¹. -/
theorem annular_scale {n Δ s L : ℝ} (hn : 0 < n) (hΔ : 0 < Δ) (hL : 1 ≤ L)
    (hs : Δ*L^6 ≤ s) (hnΔ : 1 ≤ n*Δ^3) :
    L * Real.sqrt (L/(n*s)) ≤ Δ/(L*Real.sqrt L) ∧
      L/(n*s^2) ≤ Δ/L^11 := by
  have hLp : 0 < L := by linarith
  have hsp : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hns : 0 < n*s := by positivity
  have hsqrt := Real.sq_sqrt hLp.le
  have hroot : 0 < Real.sqrt L := Real.sqrt_pos.2 hLp
  have hpower : L^6 ≤ Δ^2*(n*s) := by
    calc
      _ = 1 * L^6 := by ring
      _ ≤ (n*Δ^3)*L^6 := mul_le_mul_of_nonneg_right hnΔ (by positivity)
      _ = Δ^2*(n*(Δ*L^6)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hn.le) (by positivity)
  have hsquared : L/(n*s) ≤ (Δ/(L^2*Real.sqrt L))^2 := by
    rw [div_pow, mul_pow, hsqrt]
    apply (div_le_div_iff₀ hns (by positivity)).2
    calc
      L * ((L^2)^2 * L) = L^6 := by ring
      _ ≤ _ := hpower
  constructor
  · have hr := Real.sqrt_le_iff.2 ⟨by positivity, hsquared⟩
    calc
      _ ≤ L*(Δ/(L^2*Real.sqrt L)) := mul_le_mul_of_nonneg_left hr hLp.le
      _ = _ := by field_simp; ring
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      L*L^11 = 1*L^12 := by ring
      _ ≤ (n*Δ^3)*L^12 := mul_le_mul_of_nonneg_right hnΔ (by positivity)
      _ = Δ*(n*(Δ*L^6)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) hn.le) hΔ.le

/-- A truncated dyadic band may have several parents, for instance from
orientations or a split at the buffer. Each parent keeps the band's lower
gap even when it only occupies part of the band. -/
theorem split_dyadic_inverse_sum {s : ℝ} (hs : 0 < s) {m k : ℕ}
    (parents : Finset (ℕ × ℕ))
    (hsub : parents ⊆ (Finset.range m).product (Finset.range k))
    {d : ℕ × ℕ → ℝ}
    (hgap : ∀ i ∈ parents, s * (2 : ℝ)^i.1 ≤ d i) :
    (∑ i ∈ parents, 1/d i) ≤ (k : ℝ)*(2/s) := by
  calc
    _ ≤ ∑ i ∈ parents, 1/(s*(2 : ℝ)^i.1) := by
      apply Finset.sum_le_sum
      intro i hi
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (hgap i hi)
    _ ≤ ∑ i ∈ (Finset.range m).product (Finset.range k), 1/(s*(2 : ℝ)^i.1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (k : ℝ) * ∑ j ∈ Finset.range m, 1/(s*(2 : ℝ)^j) := by
      rw [Finset.product_eq_sprod, Finset.sum_product, Finset.mul_sum]
      simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (dyadic_inverse_sum s hs m) (by positivity)

/-- The annular empirical bound from parent masses and weighted discrepancies,
with the count and inverse-gap budgets as explicit inputs. -/
theorem annular_centred_cost {ι : Type*} (parents : Finset ι)
    {d p score : ι → ℝ} {n s L Δ K M V N H : ℝ}
    (hn : 0 < n) (hΔ : 0 < Δ) (hL : 1 ≤ L) (hs : Δ*L^6 ≤ s)
    (hnΔ : 1 ≤ n*Δ^3) (hM : 0 ≤ M) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hN : 0 ≤ N) (hH : 0 ≤ H)
    (hcount : (parents.card : ℝ) ≤ N*L)
    (hinv : (∑ i ∈ parents, 1/d i) ≤ H/s)
    (hgap : ∀ i ∈ parents, 0 < d i)
    (hmass : ∀ i ∈ parents, p i ≤ M*s*(d i)^2)
    (hevent : ∀ i ∈ parents, |score i| ≤ (K*(V/d i))*(Real.sqrt (n*p i*L)+L)) :
    |∑ i ∈ parents, score i/(n*s)| ≤
      (K*V*(Real.sqrt M+1))*(N*(Δ/(L*Real.sqrt L)) + H*(Δ/L^11)) := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hs₀ : 0 < s := lt_of_lt_of_le (by positivity) hs
  let C := K*V*(Real.sqrt M+1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hparent : ∀ i ∈ parents, |score i/(n*s)| ≤
      C*(Real.sqrt (L/(n*s)) + (L/(n*s))*(1/d i)) := by
    intro i hi
    have hd := hgap i hi
    let a := Real.sqrt (L/(n*s))
    let b := (L/(n*s))*(1/d i)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := by dsimp [b]; positivity
    calc
      _ ≤ K*V*(Real.sqrt M*a+b) := by
        have h := parent_centred_cost hn hs₀ hd hL₀ hM hV hK (hmass i hi) (hevent i hi)
        simpa only [a, b, div_eq_mul_inv, one_mul, mul_one, mul_inv_rev, mul_assoc, mul_comm,
          mul_left_comm] using h
      _ ≤ C*(a+b) := by
        have h₁ : 0 ≤ a + Real.sqrt M*b := add_nonneg ha (mul_nonneg (Real.sqrt_nonneg _) hb)
        have h₂ := mul_nonneg (mul_nonneg hK hV) h₁
        dsimp [C]
        nlinarith only [h₂]
  obtain ⟨hroot, hlinear⟩ := annular_scale hn hΔ hL hs hnΔ
  calc
    _ ≤ C*(N*L*Real.sqrt (L/(n*s)) + H*(L/(n*s^2))) :=
      centred_cost_bound parents hn hs₀ hL₀ hC hcount hinv hparent
    _ ≤ _ := by
      rw [mul_assoc N]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hroot hN)
          (mul_le_mul_of_nonneg_left hlinear hH)) hC

end GW.LEANL6
