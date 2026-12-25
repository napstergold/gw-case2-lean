import GW.FG_GWC2.Exterior

/-! Closed forms for the dyadic band bounds of `exterior_dyadic`.

With the confidence allocation `z_k = z + k` on the `k`-th dyadic band, the
`N` near-band bounds sum to at most `4 nearMain + 2 nearLin`, a bound which
does not depend on the number `N` of bands, and the `N` failure probabilities
sum to at most `12 exp(-z)`.  The remote bound is at most `remMain`, which does
not depend on the length of the remote band. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace GW.FG_GWC2

open GW.LEANEMP (centeredCount)
open LEANG1 LEANMIX

noncomputable section

theorem succ_le_two_pow (k : ℕ) : (k:ℝ) + 1 ≤ 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    push_cast
    linarith

/-- The band bound with a dyadic distance `P b`, `P ≥ 1`, and a confidence
`z + κ`, `κ + 1 ≤ P`, against the two geometric profiles `Q/P` and `1/P`,
where `P ≤ Q²`. -/
private theorem near_aux {Jbar ℓ b m zc κ P Q nn : ℝ} (hJ : 0 ≤ Jbar) (hℓ : 0 ≤ ℓ)
    (hnn : 0 ≤ nn) (hb : 0 < b) (hm : 0 < m) (hz : 0 ≤ zc) (hP : 1 ≤ P)
    (hκP : κ + 1 ≤ P) (hQ : 0 < Q) (hPQ : P ≤ Q^2) :
    2 * m / (3/4 * (P * b))^2 *
      (45 * Real.sqrt (nn * (Jbar * (9/4 * (P * b)) * ℓ * (P * b) / 2) *
          (zc + κ + 9 * (360 * ((P * b + 2 * m) / (2 * m)) + 18) + 1)) +
        4 * (zc + κ + (360 * ((P * b + 2 * m) / (2 * m)) + 18))) ≤
      Q / P * (160 * (m / b) *
          Real.sqrt (nn * Jbar * (9/8) * ℓ * (zc + 3404 + 1620 * (b / m)))) +
        1 / P * (128/9 * (m / b^2 * (zc + 379) + 180 / b)) := by
  have hP0 : 0 < P := by linarith
  have hbm : 0 < b / m := div_pos hb hm
  have hX₀ : 0 ≤ zc + 3404 + 1620 * (b / m) := by positivity
  have hA0 : 0 ≤ nn * Jbar * (9/8) * ℓ * (zc + 3404 + 1620 * (b / m)) := by positivity
  have hX : zc + κ + 9 * (360 * ((P * b + 2 * m) / (2 * m)) + 18) + 1 =
      zc + κ + 3403 + 1620 * P * (b / m) := by
    field_simp
    ring
  have h4 : zc + κ + (360 * ((P * b + 2 * m) / (2 * m)) + 18) =
      zc + κ + 378 + 180 * P * (b / m) := by
    field_simp
    ring
  have hXle : zc + κ + 3403 + 1620 * P * (b / m) ≤ Q^2 * (zc + 3404 + 1620 * (b / m)) := by
    have h1 : zc + κ + 3403 + 1620 * P * (b / m) ≤ P * (zc + 3404 + 1620 * (b / m)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hP) hz]
    have h2 : P * (zc + 3404 + 1620 * (b / m)) ≤ Q^2 * (zc + 3404 + 1620 * (b / m)) :=
      mul_le_mul_of_nonneg_right hPQ hX₀
    linarith
  have hsq : Real.sqrt (nn * (Jbar * (9/4 * (P * b)) * ℓ * (P * b) / 2) *
        (zc + κ + 9 * (360 * ((P * b + 2 * m) / (2 * m)) + 18) + 1)) ≤
      Real.sqrt (nn * Jbar * (9/8) * ℓ * (zc + 3404 + 1620 * (b / m))) * (P * b * Q) := by
    rw [hX]
    have hc : 0 ≤ nn * Jbar * (9/8) * ℓ * (P * b)^2 := by positivity
    have hle : nn * (Jbar * (9/4 * (P * b)) * ℓ * (P * b) / 2) *
          (zc + κ + 3403 + 1620 * P * (b / m)) ≤
        nn * Jbar * (9/8) * ℓ * (zc + 3404 + 1620 * (b / m)) * (P * b * Q)^2 :=
      calc nn * (Jbar * (9/4 * (P * b)) * ℓ * (P * b) / 2) *
            (zc + κ + 3403 + 1620 * P * (b / m))
          = nn * Jbar * (9/8) * ℓ * (P * b)^2 * (zc + κ + 3403 + 1620 * P * (b / m)) := by
            ring
        _ ≤ nn * Jbar * (9/8) * ℓ * (P * b)^2 * (Q^2 * (zc + 3404 + 1620 * (b / m))) :=
            mul_le_mul_of_nonneg_left hXle hc
        _ = nn * Jbar * (9/8) * ℓ * (zc + 3404 + 1620 * (b / m)) * (P * b * Q)^2 := by
            ring
    calc Real.sqrt (nn * (Jbar * (9/4 * (P * b)) * ℓ * (P * b) / 2) *
            (zc + κ + 3403 + 1620 * P * (b / m)))
        ≤ Real.sqrt (nn * Jbar * (9/8) * ℓ * (zc + 3404 + 1620 * (b / m)) *
            (P * b * Q)^2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (nn * Jbar * (9/8) * ℓ * (zc + 3404 + 1620 * (b / m))) * (P * b * Q) := by
          rw [Real.sqrt_mul hA0, Real.sqrt_sq (by positivity)]
  rw [h4]
  have hpre : 0 ≤ 2 * m / (3/4 * (P * b))^2 := by positivity
  have hlin : zc + κ + 378 ≤ P * (zc + 379) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) hz]
  calc 2 * m / (3/4 * (P * b))^2 *
        (45 * Real.sqrt (nn * (Jbar * (9/4 * (P * b)) * ℓ * (P * b) / 2) *
            (zc + κ + 9 * (360 * ((P * b + 2 * m) / (2 * m)) + 18) + 1)) +
          4 * (zc + κ + 378 + 180 * P * (b / m)))
      ≤ 2 * m / (3/4 * (P * b))^2 *
        (45 * (Real.sqrt (nn * Jbar * (9/8) * ℓ * (zc + 3404 + 1620 * (b / m))) *
            (P * b * Q)) + 4 * (P * (zc + 379) + 180 * P * (b / m))) := by
        apply mul_le_mul_of_nonneg_left _ hpre
        linarith
    _ = Q / P * (160 * (m / b) *
            Real.sqrt (nn * Jbar * (9/8) * ℓ * (zc + 3404 + 1620 * (b / m)))) +
          1 / P * (128/9 * (m / b^2 * (zc + 379) + 180 / b)) := by
        field_simp
        ring

/-- Main (square-root) coefficient of the summed near-band bound. -/
def nearMain (Jbar : ℝ) (n : ℕ) (ℓ b m zc : ℝ) : ℝ :=
  160 * (m / b) * Real.sqrt (n * Jbar * (9/8) * ℓ * (zc + 3404 + 1620 * (b / m)))

/-- Linear (sub-exponential) coefficient of the summed near-band bound. -/
def nearLin (b m zc : ℝ) : ℝ := 128/9 * (m / b^2 * (zc + 379) + 180 / b)

/-- The remote bound without the length of the remote band. -/
def remMain (Jbar : ℝ) (n : ℕ) (ℓ d₁ z : ℝ) : ℝ :=
  4 / (3/4 * d₁)^2 * (45 * Real.sqrt (n * (Jbar * ℓ / 2) * (z + 1783)) + 4 * (z + 198))

theorem nearMain_nonneg {Jbar ℓ b m zc : ℝ} (n : ℕ) (hb : 0 < b) (hm : 0 < m) :
    0 ≤ nearMain Jbar n ℓ b m zc := by
  unfold nearMain
  positivity

theorem nearLin_nonneg {b m zc : ℝ} (hb : 0 < b) (hm : 0 < m) (hz : 0 ≤ zc) :
    0 ≤ nearLin b m zc := by
  unfold nearLin
  positivity

/-- The `k`-th near band at confidence `z + k` decays geometrically in `k`. -/
theorem nearBound_le {Jbar ℓ b m zc : ℝ} (n : ℕ) (hJ : 0 ≤ Jbar) (hℓ : 0 ≤ ℓ) (hb : 0 < b)
    (hm : 0 < m) (hz : 0 ≤ zc) (k : ℕ) :
    nearBound Jbar n ℓ b m (zc + k) k ≤
      nearMain Jbar n ℓ b m zc * (3/4)^k + nearLin b m zc * (1/2)^k := by
  have hP : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hQ : (0:ℝ) < (3/2)^k := by positivity
  have hPQ : (2:ℝ)^k ≤ ((3/2)^k)^2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h := near_aux (nn := n) (κ := k) hJ hℓ (Nat.cast_nonneg n) hb hm hz hP
    (succ_le_two_pow k) hQ hPQ
  have e1 : ((3:ℝ)/2)^k / 2^k = (3/4)^k := by
    rw [← div_pow]
    norm_num
  have e2 : (1:ℝ) / 2^k = (1/2)^k := by
    rw [one_div, one_div, inv_pow]
  rw [e1, e2] at h
  unfold nearBound dyad nearMain nearLin
  refine h.trans (le_of_eq ?_)
  ring

/-- **The near bands sum to a bound independent of their number.** -/
theorem nearBound_sum_le {Jbar ℓ b m zc : ℝ} (n : ℕ) (hJ : 0 ≤ Jbar) (hℓ : 0 ≤ ℓ)
    (hb : 0 < b) (hm : 0 < m) (hz : 0 ≤ zc) (N : ℕ) :
    ∑ k : Fin N, nearBound Jbar n ℓ b m (zc + ((k:ℕ):ℝ)) k ≤
      4 * nearMain Jbar n ℓ b m zc + 2 * nearLin b m zc := by
  have hM := nearMain_nonneg (Jbar := Jbar) (ℓ := ℓ) (zc := zc) n hb hm
  have hL := nearLin_nonneg hb hm hz
  calc ∑ k : Fin N, nearBound Jbar n ℓ b m (zc + ((k:ℕ):ℝ)) k
      ≤ ∑ k : Fin N, (nearMain Jbar n ℓ b m zc * (3/4)^(k:ℕ) +
          nearLin b m zc * (1/2)^(k:ℕ)) :=
        Finset.sum_le_sum fun k _ => nearBound_le n hJ hℓ hb hm hz k
    _ = ∑ k : Fin N, nearMain Jbar n ℓ b m zc * (3/4)^(k:ℕ) +
          ∑ k : Fin N, nearLin b m zc * (1/2)^(k:ℕ) := Finset.sum_add_distrib
    _ ≤ nearMain Jbar n ℓ b m zc / (1 - 3/4) + nearLin b m zc / (1 - 1/2) :=
        add_le_add
          (LEANM1.band_geometric_sum hM (by norm_num) (by norm_num) fun _ => le_rfl)
          (LEANM1.band_geometric_sum hL (by norm_num) (by norm_num) fun _ => le_rfl)
    _ = 4 * nearMain Jbar n ℓ b m zc + 2 * nearLin b m zc := by ring

/-- The remote bound does not depend on the length `Λ ≤ 1` of the remote band. -/
theorem remBound_le {Jbar ℓ Λ d₁ m z : ℝ} (n : ℕ) (hJ : 0 ≤ Jbar) (hℓ : 0 ≤ ℓ)
    (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) (hm : 0 ≤ m) (hm1 : Λ + m ≤ 2) (hz : 0 ≤ z) :
    remBound Jbar n ℓ Λ d₁ m z ≤ remMain Jbar n ℓ d₁ z := by
  unfold remBound remMain
  have h1 : z + 9 * (360 * (1/2) + 18) + 1 = z + 1783 := by ring
  have h2 : z + (360 * (1/2) + 18) = z + 198 := by ring
  rw [h1, h2]
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hs : Real.sqrt (n * (Jbar * ℓ * Λ / 2) * (z + 1783)) ≤
      Real.sqrt (n * (Jbar * ℓ / 2) * (z + 1783)) := by
    apply Real.sqrt_le_sqrt
    have h : Jbar * ℓ * Λ / 2 ≤ Jbar * ℓ / 2 := by nlinarith [mul_nonneg hJ hℓ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hn) (by linarith)
  have hpos : 0 ≤ 45 * Real.sqrt (n * (Jbar * ℓ / 2) * (z + 1783)) + 4 * (z + 198) := by
    positivity
  have hd : 0 ≤ ((3/4 * d₁)^2)⁻¹ := by positivity
  calc 2 * (Λ + m) / (3/4 * d₁)^2 *
        (45 * Real.sqrt (n * (Jbar * ℓ * Λ / 2) * (z + 1783)) + 4 * (z + 198))
      ≤ 2 * (Λ + m) / (3/4 * d₁)^2 *
        (45 * Real.sqrt (n * (Jbar * ℓ / 2) * (z + 1783)) + 4 * (z + 198)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ ≤ 4 / (3/4 * d₁)^2 *
        (45 * Real.sqrt (n * (Jbar * ℓ / 2) * (z + 1783)) + 4 * (z + 198)) := by
        apply mul_le_mul_of_nonneg_right _ hpos
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by linarith) hd

theorem exp_neg_nat_le (k : ℕ) : Real.exp (-(k:ℝ)) ≤ (1/2)^k := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ)
    linarith
  have h : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  calc Real.exp (-(k:ℝ)) = Real.exp (-1) ^ k := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ (1/2)^k := pow_le_pow_left₀ (Real.exp_pos _).le h k

/-- The failure probabilities of the near bands sum to at most `12 exp(-z)`. -/
theorem fail_sum_le (zc : ℝ) (N : ℕ) :
    ∑ k : Fin N, ENNReal.ofReal (6 * Real.exp (-(zc + ((k:ℕ):ℝ)))) ≤
      ENNReal.ofReal (12 * Real.exp (-zc)) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : 0 ≤ 6 * Real.exp (-zc) := by positivity
  have h : ∀ k : Fin N, 6 * Real.exp (-(zc + ((k:ℕ):ℝ))) ≤
      6 * Real.exp (-zc) * (1/2)^(k:ℕ) := by
    intro k
    rw [neg_add, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_neg_nat_le k) he
  calc ∑ k : Fin N, 6 * Real.exp (-(zc + ((k:ℕ):ℝ)))
      ≤ 6 * Real.exp (-zc) / (1 - 1/2) :=
        LEANM1.band_geometric_sum he (by norm_num) (by norm_num) h
    _ = 12 * Real.exp (-zc) := by ring

/-- Failure probability of `exterior_dyadic` with the allocation `z_k = z + k`. -/
theorem closed_prob (zc : ℝ) (N : ℕ) :
    ((∑ k : Fin N, ENNReal.ofReal (6 * Real.exp (-(zc + ((k:ℕ):ℝ))))) +
          ENNReal.ofReal (6 * Real.exp (-zc))) +
        ((∑ k : Fin N, ENNReal.ofReal (6 * Real.exp (-(zc + ((k:ℕ):ℝ))))) +
          ENNReal.ofReal (6 * Real.exp (-zc))) ≤
      ENNReal.ofReal (36 * Real.exp (-zc)) := by
  have hS := fail_sum_le zc N
  have hE : (ENNReal.ofReal (12 * Real.exp (-zc)) + ENNReal.ofReal (6 * Real.exp (-zc))) +
      (ENNReal.ofReal (12 * Real.exp (-zc)) + ENNReal.ofReal (6 * Real.exp (-zc))) =
      ENNReal.ofReal (36 * Real.exp (-zc)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  exact (add_le_add (add_le_add hS le_rfl) (add_le_add hS le_rfl)).trans_eq hE

/-- Deviation bound of `exterior_dyadic` with the allocation `z_k = z + k`. -/
theorem closed_bound {Jbar ℓ b m zc d₁ Λ₁ Λ₂ : ℝ} (n : ℕ) (hJ : 0 ≤ Jbar) (hℓ : 0 ≤ ℓ)
    (hb : 0 < b) (hm : 0 < m) (hz : 0 ≤ zc)
    (h₁0 : 0 ≤ Λ₁) (h₁1 : Λ₁ ≤ 1) (h₁m : Λ₁ + m ≤ 2)
    (h₂0 : 0 ≤ Λ₂) (h₂1 : Λ₂ ≤ 1) (h₂m : Λ₂ + m ≤ 2) (N : ℕ) :
    ((∑ k : Fin N, nearBound Jbar n ℓ b m (zc + ((k:ℕ):ℝ)) k) +
          remBound Jbar n ℓ Λ₁ d₁ m zc) +
        ((∑ k : Fin N, nearBound Jbar n ℓ b m (zc + ((k:ℕ):ℝ)) k) +
          remBound Jbar n ℓ Λ₂ d₁ m zc) ≤
      8 * nearMain Jbar n ℓ b m zc + 4 * nearLin b m zc + 2 * remMain Jbar n ℓ d₁ zc := by
  have hs := nearBound_sum_le n hJ hℓ hb hm hz N
  have hr₁ := remBound_le (d₁ := d₁) n hJ hℓ h₁0 h₁1 hm.le h₁m hz
  have hr₂ := remBound_le (d₁ := d₁) n hJ hℓ h₂0 h₂1 hm.le h₂m hz
  linarith

#print axioms nearBound_sum_le
#print axioms closed_prob
#print axioms closed_bound

end
end GW.FG_GWC2
