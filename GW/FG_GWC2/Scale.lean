import GW.FG_GWC2.Closed
import GW.LEANI1.Window

/-! The closed exterior bound on the Chernoff scale.

`r = (n log n)^(-1/3)` is the Chernoff scale (`LEANI1.scale`), `n^(-1/3)` the
cube-root scale, `b = r (log n)^α` the cut-off (`LEANI1.cutoff`).  For a tube of
radius `B n^(-1/3)` and a parent of length at most `A n^(-1/3)`, the closed
bound of `Closed.lean` multiplied by `r` tends to zero, uniformly in the parent
length.  Only `1/3 < α < 1` is used here; `α < 1/2` enters through the
close-partner exclusion. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology

namespace GW.FG_GWC2

noncomputable section

/-- The cube-root scale `n^(-1/3)`. -/
def cubeScale (n : ℕ) : ℝ := (n:ℝ)^(-(1/3):ℝ)

theorem scale_facts {α : ℝ} {n : ℕ} (hn : 1 < (n:ℝ)) (hL : 1 ≤ Real.log n) (hα : 1/3 ≤ α) :
    0 < LEANI1.scale n ∧ cubeScale n = LEANI1.scale n * Real.log n ^ (1/3:ℝ) ∧
      (n:ℝ) * LEANI1.scale n ^ 3 * (Real.log n ^ (1/3:ℝ))^3 = 1 ∧
      Real.log n ^ (1/3:ℝ) ≤ Real.log n ^ α ∧ (Real.log n ^ (1/3:ℝ))^3 = Real.log n := by
  have hn0 : (0:ℝ) < n := by linarith
  have hL0 : 0 < Real.log n := by linarith
  have hT0 : 0 < Real.log n ^ (1/3:ℝ) := Real.rpow_pos_of_pos hL0 _
  have hn3 : 0 < (n:ℝ) ^ (1/3:ℝ) := Real.rpow_pos_of_pos hn0 _
  have hr : LEANI1.scale n = ((n:ℝ)^(1/3:ℝ))⁻¹ * (Real.log n ^ (1/3:ℝ))⁻¹ := by
    unfold LEANI1.scale
    rw [Real.mul_rpow hn0.le hL0.le, mul_inv]
  have hT3 : (Real.log n ^ (1/3:ℝ))^3 = Real.log n := by
    rw [← Real.rpow_mul_natCast hL0.le, show (1 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have hn3c : ((n:ℝ) ^ (1/3:ℝ))^3 = n := by
    rw [← Real.rpow_mul_natCast hn0.le, show (1 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  refine ⟨?_, ?_, ?_, Real.rpow_le_rpow_of_exponent_le hL hα, hT3⟩
  · rw [hr]
    exact mul_pos (inv_pos.mpr hn3) (inv_pos.mpr hT0)
  · unfold cubeScale
    rw [hr, Real.rpow_neg hn0.le]
    field_simp
  · rw [hr, mul_pow, inv_pow, inv_pow, hn3c]
    field_simp

theorem scale_tendsto_zero : Tendsto (fun n : ℕ => LEANI1.scale n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hn
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (hn.atTop_mul_atTop₀ hlog)
  exact (tendsto_inv_atTop_zero.comp hpow).congr (fun n => rfl)

private theorem r_sqrt_le {r c d : ℝ} (hr : 0 ≤ r) (h : r^2 * c ≤ d) :
    r * Real.sqrt c ≤ Real.sqrt d :=
  calc r * Real.sqrt c = Real.sqrt (r^2 * c) := by
        rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
    _ ≤ Real.sqrt d := Real.sqrt_le_sqrt h

/-- The closed bound in Chernoff units, in the variables `T = (log n)^(1/3)`,
`U = (log n)^α`: tube radius `B r T`, cut-off `r U`, parent length at most
`A r T`, and the normalisation `n r³ T³ = 1`. -/
theorem scaled_alg {Jbar A B zc d₁ r T U ℓ : ℝ} {n : ℕ} (hJ : 0 < Jbar)
    (hB : 0 < B) (hz : 0 ≤ zc) (hd : 0 < d₁) (hr : 0 < r) (hT : 0 < T) (hTU : T ≤ U)
    (hnorm : (n:ℝ) * r^3 * T^3 = 1) (hℓ : ℓ ≤ A * (r * T)) :
    r * (8 * nearMain Jbar n ℓ (r * U) (B * (r * T)) zc +
        4 * nearLin (r * U) (B * (r * T)) zc + 2 * remMain Jbar n ℓ d₁ zc) ≤
      1280 * B * Real.sqrt (Jbar * (9/8) * A *
          ((zc + 3404) * (T^2)⁻¹ + 1620 / B * (U / T^3))) +
        512/9 * (B * (zc + 379) + 180) * U⁻¹ +
        128 / (9 * d₁^2) * (45 * Real.sqrt (Jbar * A * (zc + 1783) / 2 * (T^2)⁻¹) +
          4 * (zc + 198) * r) := by
  have hU : 0 < U := lt_of_lt_of_le hT hTU
  have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hkey : r^2 * n * ℓ ≤ A * (T^2)⁻¹ := by
    have h1 : r^2 * n * ℓ ≤ r^2 * n * (A * (r * T)) :=
      mul_le_mul_of_nonneg_left hℓ (by positivity)
    have h2 : r^2 * n * (A * (r * T)) = A * (n * r^3 * T^3) * (T^2)⁻¹ := by
      field_simp
      ring
    rw [h2, hnorm, mul_one] at h1
    exact h1
  have hμ : B * (r * T) / (r * U) ≤ B := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hTU (mul_pos hB hr).le]
  have hX : zc + 3404 + 1620 * (r * U / (B * (r * T))) = zc + 3404 + 1620 / B * (U / T) := by
    field_simp
    ring
  have hs1 : r * Real.sqrt (n * Jbar * (9/8) * ℓ *
        (zc + 3404 + 1620 * (r * U / (B * (r * T))))) ≤
      Real.sqrt (Jbar * (9/8) * A * ((zc + 3404) * (T^2)⁻¹ + 1620 / B * (U / T^3))) := by
    apply r_sqrt_le hr.le
    rw [hX]
    calc r^2 * (n * Jbar * (9/8) * ℓ * (zc + 3404 + 1620 / B * (U / T)))
        = (r^2 * n * ℓ) * (Jbar * (9/8) * (zc + 3404 + 1620 / B * (U / T))) := by ring
      _ ≤ (A * (T^2)⁻¹) * (Jbar * (9/8) * (zc + 3404 + 1620 / B * (U / T))) :=
          mul_le_mul_of_nonneg_right hkey (by positivity)
      _ = Jbar * (9/8) * A * ((zc + 3404) * (T^2)⁻¹ + 1620 / B * (U / T^3)) := by
          field_simp
          ring
  have hs2 : r * Real.sqrt (n * (Jbar * ℓ / 2) * (zc + 1783)) ≤
      Real.sqrt (Jbar * A * (zc + 1783) / 2 * (T^2)⁻¹) := by
    apply r_sqrt_le hr.le
    calc r^2 * (n * (Jbar * ℓ / 2) * (zc + 1783))
        = (r^2 * n * ℓ) * (Jbar * (zc + 1783) / 2) := by ring
      _ ≤ (A * (T^2)⁻¹) * (Jbar * (zc + 1783) / 2) :=
          mul_le_mul_of_nonneg_right hkey (by positivity)
      _ = Jbar * A * (zc + 1783) / 2 * (T^2)⁻¹ := by ring
  have hlin : r * (4 * (128/9 * (B * (r * T) / (r * U)^2 * (zc + 379) + 180 / (r * U)))) ≤
      512/9 * (B * (zc + 379) + 180) * U⁻¹ := by
    have e : r * (4 * (128/9 * (B * (r * T) / (r * U)^2 * (zc + 379) + 180 / (r * U)))) =
        512/9 * (B * (zc + 379) * (T / U) + 180) * U⁻¹ := by
      field_simp
      ring
    rw [e]
    have hTU' : T / U ≤ 1 := (div_le_one hU).mpr hTU
    have hc : 0 ≤ B * (zc + 379) := by positivity
    have h1 : B * (zc + 379) * (T / U) ≤ B * (zc + 379) := by
      nlinarith [mul_le_mul_of_nonneg_left hTU' hc]
    have hUi : 0 ≤ U⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hUi
  unfold nearMain nearLin remMain
  set S1 := Real.sqrt (n * Jbar * (9/8) * ℓ * (zc + 3404 + 1620 * (r * U / (B * (r * T)))))
    with hS1
  set S2 := Real.sqrt (n * (Jbar * ℓ / 2) * (zc + 1783)) with hS2
  have hS1' : 0 ≤ r * S1 := mul_nonneg hr.le (Real.sqrt_nonneg _)
  have split : r * (8 * (160 * (B * (r * T) / (r * U)) * S1) +
        4 * (128/9 * (B * (r * T) / (r * U)^2 * (zc + 379) + 180 / (r * U))) +
        2 * (4 / (3/4 * d₁)^2 * (45 * S2 + 4 * (zc + 198)))) =
      1280 * (B * (r * T) / (r * U)) * (r * S1) +
        r * (4 * (128/9 * (B * (r * T) / (r * U)^2 * (zc + 379) + 180 / (r * U)))) +
        128 / (9 * d₁^2) * (45 * (r * S2) + 4 * (zc + 198) * r) := by
    field_simp
    ring
  rw [split]
  have t1 : 1280 * (B * (r * T) / (r * U)) * (r * S1) ≤
      1280 * B * Real.sqrt (Jbar * (9/8) * A *
        ((zc + 3404) * (T^2)⁻¹ + 1620 / B * (U / T^3))) := by
    have := mul_le_mul hμ hs1 hS1' hB.le
    linarith
  have t3 : 128 / (9 * d₁^2) * (45 * (r * S2) + 4 * (zc + 198) * r) ≤
      128 / (9 * d₁^2) * (45 * Real.sqrt (Jbar * A * (zc + 1783) / 2 * (T^2)⁻¹) +
        4 * (zc + 198) * r) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  linarith

/-- **The closed exterior bound is `o(1)` in Chernoff units**, uniformly over
parents of length at most `A n^(-1/3)`. -/
theorem scaled_small {Jbar A B zc d₁ α δ : ℝ} (hJ : 0 < Jbar) (hB : 0 < B)
    (hz : 0 ≤ zc) (hd : 0 < d₁) (hα₀ : 1/3 < α) (hα₁ : α < 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ : ℝ, ℓ ≤ A * cubeScale n →
      LEANI1.scale n * (8 * nearMain Jbar n ℓ (LEANI1.cutoff α n) (B * cubeScale n) zc +
        4 * nearLin (LEANI1.cutoff α n) (B * cubeScale n) zc +
        2 * remMain Jbar n ℓ d₁ zc) ≤ δ := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hn
  have h1 : Tendsto (fun n : ℕ => Real.log n ^ (-(2/3):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).comp hlog
  have h2 : Tendsto (fun n : ℕ => Real.log n ^ (-(1 - α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : (0:ℝ) < 1 - α)).comp hlog
  have h3 : Tendsto (fun n : ℕ => Real.log n ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : (0:ℝ) < α)).comp hlog
  have h4 : Tendsto (fun n : ℕ => LEANI1.scale n) atTop (𝓝 0) := scale_tendsto_zero
  have key := (((((h1.const_mul (zc + 3404)).add (h2.const_mul (1620 / B))).const_mul
      (Jbar * (9/8) * A)).sqrt.const_mul (1280 * B)).add
      (h3.const_mul (512/9 * (B * (zc + 379) + 180)))).add
      ((((h1.const_mul (Jbar * A * (zc + 1783) / 2)).sqrt.const_mul 45).add
        (h4.const_mul (4 * (zc + 198)))).const_mul (128 / (9 * d₁^2)))
  have ev := (tendsto_order.1 key).2 δ (by simpa using hδ)
  filter_upwards [ev, hn.eventually_gt_atTop 1, hlog.eventually_ge_atTop 1] with n hev hn1 hL1
  intro ℓ hℓ
  obtain ⟨hr, hh, hnorm, hTU, hT3⟩ := scale_facts (α := α) hn1 hL1 hα₀.le
  have hL0 : 0 < Real.log n := lt_of_lt_of_le one_pos hL1
  have hT0 : 0 < Real.log n ^ (1/3:ℝ) := Real.rpow_pos_of_pos hL0 _
  have e1 : Real.log n ^ (-(2/3):ℝ) = ((Real.log n ^ (1/3:ℝ))^2)⁻¹ := by
    rw [← Real.rpow_mul_natCast hL0.le, ← Real.rpow_neg hL0.le]
    norm_num
  have e2 : Real.log n ^ (-(1 - α)) = Real.log n ^ α / (Real.log n ^ (1/3:ℝ))^3 := by
    rw [hT3, show -(1 - α) = α - 1 by ring, Real.rpow_sub hL0, Real.rpow_one]
  have e3 : Real.log n ^ (-α) = (Real.log n ^ α)⁻¹ := Real.rpow_neg hL0.le α
  rw [e1, e2, e3] at hev
  have hmain := scaled_alg (n := n) (A := A) (ℓ := ℓ) (U := Real.log n ^ α) (d₁ := d₁) hJ hB hz hd hr hT0 hTU
    hnorm (by rw [← hh]; exact hℓ)
  rw [← hh] at hmain
  exact hmain.trans hev.le

/-- Eventual geometry of the tube against the cut-off. -/
theorem eventually_tube_geometry {α d₁ : ℝ} (A B : ℝ) (hα₀ : 1/3 < α) (hd : 0 < d₁)
    (hd1 : d₁ < 1) :
    ∀ᶠ n : ℕ in atTop, 1 < (n:ℝ) ∧ 1 ≤ Real.log n ∧ 0 < LEANI1.scale n ∧ 0 < cubeScale n ∧
      LEANI1.scale n ≤ cubeScale n ∧
      A * cubeScale n + B * cubeScale n ≤ LEANI1.cutoff α n / 4 ∧ LEANI1.cutoff α n ≤ d₁ ∧
      0 < LEANI1.cutoff α n := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hn
  have hUT : Tendsto (fun n : ℕ => Real.log n ^ (α - 1/3)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < α - 1/3)).comp hlog
  have hgeo := LEANI1.eventually_cutoff_geometry (y := d₁) (α := α) (z := 0) (R := 0) hd hd1
    (by linarith : 0 < α)
  filter_upwards [hn.eventually_gt_atTop 1, hlog.eventually_ge_atTop 1,
    hUT.eventually_ge_atTop (4 * (A + B)), hgeo] with n hn1 hL1 hUTn hg
  obtain ⟨hr, hh, -, -, -⟩ := scale_facts (α := α) hn1 hL1 hα₀.le
  have hL0 : 0 < Real.log n := lt_of_lt_of_le one_pos hL1
  have hT0 : 0 < Real.log n ^ (1/3:ℝ) := Real.rpow_pos_of_pos hL0 _
  have hT1 : 1 ≤ Real.log n ^ (1/3:ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hU : Real.log n ^ α = Real.log n ^ (α - 1/3) * Real.log n ^ (1/3:ℝ) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  refine ⟨hn1, hL1, hr, by rw [hh]; exact mul_pos hr hT0, ?_, ?_, hg.2.1, hg.1⟩
  · rw [hh]
    nlinarith [mul_le_mul_of_nonneg_left hT1 hr.le]
  · unfold LEANI1.cutoff
    rw [hh, hU]
    have h1 : 4 * (A + B) * Real.log n ^ (1/3:ℝ) ≤
        Real.log n ^ (α - 1/3) * Real.log n ^ (1/3:ℝ) :=
      mul_le_mul_of_nonneg_right hUTn hT0.le
    nlinarith [mul_le_mul_of_nonneg_left h1 hr.le]

/-- The close-partner budget `16 n J̄ (r R) b²` vanishes for `α < 1/2`. -/
theorem close_partner_small {Jbar R α η : ℝ} (hα₁ : α < 1/2) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      16 * (n:ℝ) * Jbar * (LEANI1.scale n * R) * (LEANI1.cutoff α n)^2 ≤ η := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hn
  have h : Tendsto (fun n : ℕ => Real.log n ^ (-(1 - 2*α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : (0:ℝ) < 1 - 2*α)).comp hlog
  have key := h.const_mul (16 * Jbar * R)
  have ev := (tendsto_order.1 key).2 η (by simpa using hη)
  filter_upwards [ev, hn.eventually_gt_atTop 1, hlog.eventually_ge_atTop 1] with n hev hn1 hL1
  obtain ⟨-, -, hnorm, -, hT3⟩ := scale_facts (α := 1/3) hn1 hL1 le_rfl
  have hL0 : 0 < Real.log n := lt_of_lt_of_le one_pos hL1
  have hU2 : (Real.log n ^ α)^2 = Real.log n ^ (-(1 - 2*α)) * Real.log n := by
    rw [← Real.rpow_mul_natCast hL0.le, ← Real.rpow_add_one hL0.ne']
    congr 1
    push_cast
    ring
  rw [hT3] at hnorm
  refine le_trans (le_of_eq ?_) hev.le
  unfold LEANI1.cutoff
  rw [mul_pow, hU2]
  calc 16 * (n:ℝ) * Jbar * (LEANI1.scale n * R) *
        (LEANI1.scale n ^ 2 * (Real.log n ^ (-(1 - 2*α)) * Real.log n))
      = 16 * Jbar * R * Real.log n ^ (-(1 - 2*α)) *
          ((n:ℝ) * LEANI1.scale n ^ 3 * Real.log n) := by ring
    _ = 16 * Jbar * R * Real.log n ^ (-(1 - 2*α)) := by rw [hnorm, mul_one]

/-- The test level `y + r z` is eventually within `A n^(-1/3)` of the target. -/
theorem eventually_level_close {A : ℝ} (hA : 0 < A) (y z : ℝ) :
    ∀ᶠ n : ℕ in atTop, |LEANINT.testLevel y z n - y| ≤ A * cubeScale n := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hn
  have hT : Tendsto (fun n : ℕ => Real.log n ^ (1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hlog
  filter_upwards [hn.eventually_gt_atTop 1, hlog.eventually_ge_atTop 1,
    hT.eventually_ge_atTop (|z| / A)] with n hn1 hL1 hTn
  obtain ⟨hr, hh, -, -, -⟩ := scale_facts (α := 1/3) hn1 hL1 le_rfl
  have hx : LEANINT.testLevel y z n = y + LEANI1.scale n * z := rfl
  rw [hx, add_sub_cancel_left, abs_mul, abs_of_pos hr, hh]
  have h1 : |z| ≤ Real.log n ^ (1/3:ℝ) * A := (div_le_iff₀ hA).mp hTn
  nlinarith [mul_le_mul_of_nonneg_left h1 hr.le]

#print axioms scaled_small
#print axioms eventually_level_close
#print axioms eventually_tube_geometry
#print axioms close_partner_small

end
end GW.FG_GWC2
