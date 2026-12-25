import GW.LEANFULLB.StripeFittedDrift
import GW.LEANHALV.Comparison

/-! Sample-size bounds for the two damping errors in S9. -/

open Filter
open scoped Topology

namespace GW.LEANFULLB

open private stripe_radius_eq from GW.LEANFULLB.StripeOracleScales
open private stripe_replacement_scale_geometry from GW.LEANFULLB.StripeReplacementFitting
open private tendsto_log_power_div_sample_power from GW.LEANFULLB.StripeScales
open private stripe_replacement_threshold_slack from GW.LEANFULLB.StripeFittedDrift

private theorem stripe_damping_inverse_scale :
    ∀ᶠ n : ℕ in atTop,
      ((logScale n)⁻¹/(Real.log n)^2)⁻¹ ≤ (n : ℝ) := by
  have h := tendsto_log_power_div_sample_power (7/3) (by norm_num : 0 < (2/3 : ℝ))
  filter_upwards [h.eventually_le_const zero_lt_one,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hsmall hn
  let N : ℝ := n
  let L := Real.log N
  have hN : 0 < N := zero_lt_one.trans hn
  have hL : 0 < L := Real.log_pos hn
  have hb : L^(7/3 : ℝ) ≤ N^(2/3 : ℝ) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hN _)).mp hsmall |>.trans_eq (one_mul _)
  have he : ((logScale n)⁻¹/L^2)⁻¹ = N^(1/3 : ℝ)*L^(7/3 : ℝ) := by
    rw [inv_div, stripe_radius_eq hn, div_eq_mul_inv, mul_inv,
      ← Real.rpow_neg hN.le, ← Real.rpow_neg hL.le,
      show L^2 = L^(2:ℝ) from (Real.rpow_natCast L 2).symm,
      ← mul_assoc, mul_comm (L^(2:ℝ)), mul_assoc, ← Real.rpow_add hL]
    norm_num
  calc
    _ = _ := he
    _ ≤ N^(1/3 : ℝ)*N^(2/3 : ℝ) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hN.le _)
    _ = N := by rw [← Real.rpow_add hN]; norm_num

/-- For large samples, the two S9 error envelopes are bounded by
(2/n) and (1/n), before their fixed multiplicative constants. -/
theorem eventual_stripe_damping_envelopes {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop,
      let N : ℝ := n
      let L := Real.log N
      let r := (logScale n)⁻¹
      let D := N^(-(1/5) : ℝ)
      let b := N^(-(19/100) : ℝ)
      let ρ := r/L^2
      N*ρ*(1+b⁻¹^2)*Real.exp (-((z/4)*r)/ρ) ≤ 2/N ∧
        N*Real.exp (-D/ρ)/ρ ≤ 1/N := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hN
  filter_upwards [hN.eventually_gt_atTop 1, hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (18/z),
    stripe_damping_inverse_scale, stripe_replacement_scale_geometry hz] with n hn hL₁ hLz hρinv hgeom
  dsimp only
  let N : ℝ := n
  let L := Real.log N
  let r := (logScale n)⁻¹
  let D := N^(-(1/5) : ℝ)
  let b := N^(-(19/100) : ℝ)
  let ρ := r/L^2
  have hN₀ : 0 < N := zero_lt_one.trans hn
  have hL₀ : 0 < L := Real.log_pos hn
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hN₀ hL₀) _)
  have hρ : 0 < ρ := div_pos hr (sq_pos_of_pos hL₀)
  have hL₁' : 1 ≤ L := hL₁
  have hr₁ : r ≤ 1 := by
    change (logScale n)⁻¹ ≤ 1
    rw [stripe_radius_eq hn]
    exact mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos hn.le (by norm_num))
      (Real.rpow_nonneg hL₀.le _) (Real.rpow_le_one_of_one_le_of_nonpos hL₁' (by norm_num))
  have hρ₁ : ρ ≤ 1 :=
    (div_le_iff₀ (sq_pos_of_pos hL₀)).mpr (by nlinarith only [hL₁', sq_nonneg (L-1), hr₁])
  have hb₁ : b⁻¹^2 ≤ N := by
    calc
      _ = N^(19/50 : ℝ) := by
        dsimp only [b]
        rw [← Real.rpow_neg hN₀.le, ← Real.rpow_natCast, ← Real.rpow_mul hN₀.le]
        norm_num
      _ ≤ N^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)
      _ = N := Real.rpow_one N
  have hD : (z/6)*r ≤ D := by
    have h : (z/2)*r ≤ 3*D := hgeom.2.1
    linarith
  have hratio (c : ℝ) (hc : z/6 ≤ c) : 3*L ≤ c*r/ρ := by
    have hzL : 18 ≤ z*L := by
      change 18/z ≤ L at hLz
      exact ((div_le_iff₀ hz).mp hLz).trans_eq (mul_comm L z)
    have hcL := mul_le_mul_of_nonneg_right hc hL₀.le
    have h := mul_le_mul_of_nonneg_right (show 3 ≤ c*L by linarith only [hzL, hcL, div_mul_eq_mul_div z 6 L]) hL₀.le
    dsimp only [ρ]
    rw [div_div_eq_mul_div]
    convert h using 1
    field_simp [hr.ne']
    ring
  have hExp (x : ℝ) (hx : 3*L ≤ x/ρ) : Real.exp (-x/ρ) ≤ N^(-3 : ℝ) := by
    rw [Real.rpow_def_of_pos hN₀, Real.exp_le_exp, neg_div]
    linarith
  have h₁ := hExp ((z/4)*r) (hratio (z/4) (by linarith))
  have h₂ := hExp D ((hratio (z/6) le_rfl).trans (div_le_div_of_nonneg_right hD hρ.le))
  have hscale : N*N*N^(-3:ℝ) = 1/N := by
    rw [Real.rpow_neg hN₀.le, show N^(3:ℝ) = N^3 from Real.rpow_natCast N 3]
    field_simp [hN₀.ne']
    ring
  change N*ρ*(1+b⁻¹^2)*Real.exp (-((z/4)*r)/ρ) ≤ 2/N ∧ N*Real.exp (-D/ρ)/ρ ≤ 1/N
  constructor
  · calc
      _ ≤ N*1*(2*N)*N^(-3:ℝ) := by
        have haux : 1+b⁻¹^2 ≤ 2*N := by linarith
        gcongr
      _ = 2/N := by
        calc
          _ = 2*(N*N*N^(-3:ℝ)) := by ring
          _ = _ := by rw [hscale]; ring
  · rw [div_eq_mul_inv]
    calc
      _ ≤ N*N^(-3:ℝ)*N := by gcongr
      _ = _ := by rw [mul_right_comm, hscale]

/-- The two total errors fit below any positive multiple of the smallest
eligible drift. This leaves the finite likelihood comparison to supply
the fixed retained-score derivative bound. -/
theorem eventual_stripe_damping_budget {z k M : ℝ} (hz : 0 < z) (hk : 0 < k) (hM : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      let N : ℝ := n
      let L := Real.log N
      let r := (logScale n)⁻¹
      let a := (z/2)*r
      let D := N^(-(1/5) : ℝ)
      let b := N^(-(19/100) : ℝ)
      let ρ := r/L^2
      M*(N*ρ*(1+b⁻¹^2)*Real.exp (-((z/4)*r)/ρ)) + N*Real.exp (-D/ρ)/ρ ≤
        k*(N*a*a^(1/10 : ℝ)) := by
  let hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlarge : Tendsto (fun n : ℕ => (n : ℝ)^(5/8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/8)).comp hN
  filter_upwards [eventual_stripe_damping_envelopes hz, eventual_stripe_oracle_geometry hz,
    (stripe_replacement_threshold_slack hz).eventually_le_const hk,
    hN.eventually_gt_atTop 1, hlarge.eventually_ge_atTop (2*M+1)] with n henv hgeom hslack hn hnlarge
  dsimp only
  let N : ℝ := n
  let L := Real.log N
  let r := (logScale n)⁻¹
  let a := (z/2)*r
  let D := N^(-(1/5) : ℝ)
  let b := N^(-(19/100) : ℝ)
  let ρ := r/L^2
  have hN₀ : 0 < N := zero_lt_one.trans hn
  have ha : 0 < a := hgeom.1
  change M*(N*ρ*(1+b⁻¹^2)*Real.exp (-((z/4)*r)/ρ)) + N*Real.exp (-D/ρ)/ρ ≤
    k*(N*a*a^(1/10 : ℝ))
  calc
    _ ≤ M*(2/N)+1/N := add_le_add (mul_le_mul_of_nonneg_left henv.1 hM) henv.2
    _ = (2*M+1)/N := by ring
    _ ≤ 2*M+1 := (div_le_self (by positivity) hn.le)
    _ ≤ N^(5/8 : ℝ) := hnlarge
    _ ≤ _ := (div_le_iff₀ (mul_pos (mul_pos hN₀ ha) (Real.rpow_pos_of_pos ha _))).mp hslack

/-- Coarse fitting at the right end puts both the fitted endpoint and
the top of the unit interval past the clipping cutoff. -/
theorem stripe_damping_right_cutoff {F : ℝ → ℝ} {a D ρ : ℝ}
    (ha : 0 ≤ a) (hD : 0 < D) (hρ : 0 < ρ) (hDR : 3*D ≤ 1/2)
    (hfit : |F (1/2+3*D)-(1/2+3*D)| ≤ D) :
    let x := (1/2 : ℝ)-2*a
    let η := Real.exp (-D/ρ)
    0 < η ∧ η < 1 ∧ LeanHalv.psi x ρ η 1 = 0 ∧
      LeanHalv.psi x ρ η (F (1/2+3*D)) = 0 := by
  dsimp only
  let η := Real.exp (-D/ρ)
  have hη : 0 < η := Real.exp_pos _
  have hη₁ : η < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hD) hρ)
  have hcut : (1/2 : ℝ)-2*a-ρ*Real.log η = 1/2-2*a+D := by
    dsimp only [η]
    rw [Real.log_exp]
    field_simp
    ring
  refine ⟨hη, hη₁, LeanHalv.psi_zero_of_cutoff hρ hη hη₁.le ?_,
    LeanHalv.psi_zero_of_cutoff hρ hη hη₁.le ?_⟩
  · rw [hcut]
    linarith
  · rw [hcut]
    linarith [(abs_le.mp hfit).1]

#print axioms stripe_damping_right_cutoff
#print axioms eventual_stripe_damping_envelopes
#print axioms eventual_stripe_damping_budget

end GW.LEANFULLB
