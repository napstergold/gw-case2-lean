import GW.LEANFULLB.StripeOraclePopulation
import GW.LEANFULLB.StripeScales

/-! The window and the retained-score population bounds at the S9 scales. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace GW.LEANFULLB

open LEANH4 (labeledObservationLaw)
open LEANCEX (stripeWeight localBump)
open LEANCEX2 (stripe_normalizer_pos)
open private tendsto_log_power_div_sample_power from GW.LEANFULLB.StripeScales

private theorem stripe_radius_eq {n : ℕ} (hn : (1 : ℝ) < n) :
    (logScale n)⁻¹ = (n : ℝ)^(-(1/3) : ℝ) * Real.log n ^ (-(1/3) : ℝ) := by
  have hN : (0 : ℝ) < n := zero_lt_one.trans hn
  have hL := Real.log_pos hn
  rw [logScale, ← Real.rpow_neg (mul_pos hN hL).le, Real.mul_rpow hN.le hL.le]

private theorem stripe_radius_div_cutoff :
    Tendsto (fun n : ℕ => (logScale n)⁻¹ / (n : ℝ)^(-(19/100) : ℝ)) atTop (𝓝 0) := by
  apply (tendsto_log_power_div_sample_power (-(1/3)) (by norm_num : 0 < (43/300 : ℝ))).congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hn
  have hN : (0 : ℝ) < n := zero_lt_one.trans hn
  rw [stripe_radius_eq hn, mul_comm ((n : ℝ)^(-(1/3) : ℝ)), mul_div_assoc,
    ← Real.rpow_sub hN, div_eq_mul_inv, ← Real.rpow_neg hN.le]
  norm_num

private theorem stripe_coarse_div_cutoff :
    Tendsto (fun n : ℕ => (n : ℝ)^(-(1/5) : ℝ) / (n : ℝ)^(-(19/100) : ℝ)) atTop (𝓝 0) := by
  apply ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/100 : ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hn
  rw [Function.comp_apply, ← Real.rpow_sub (zero_lt_one.trans hn)]
  norm_num

private theorem stripe_cutoff_div_radius_power :
    Tendsto (fun n : ℕ => (n : ℝ)^(-(19/100) : ℝ) / ((logScale n)⁻¹) ^ (1/10 : ℝ))
      atTop (𝓝 0) := by
  apply (tendsto_log_power_div_sample_power (1/30) (by norm_num : 0 < (47/300 : ℝ))).congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hn
  have hN : (0 : ℝ) < n := zero_lt_one.trans hn
  have hL := Real.log_pos hn
  rw [stripe_radius_eq hn, Real.mul_rpow (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hL.le _),
    ← Real.rpow_mul hN.le, ← Real.rpow_mul hL.le, div_mul_eq_div_div, ← Real.rpow_sub hN]
  have hnexp : (-(19/100) : ℝ) - (-(1/3))*(1/10) = -(47/300) := by norm_num
  have hlexp : (-(1/3) : ℝ) * (1/10) = -(1/30) := by norm_num
  rw [hnexp, hlexp, Real.rpow_neg hL.le, div_inv_eq_mul, mul_comm, Real.rpow_neg hN.le,
    div_eq_mul_inv]

/-- All eligible prefix lengths fit in the cutoff plateau. Their trial-level
displacement also stays within a quarter of the retention cutoff. -/
theorem eventual_stripe_oracle_geometry {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let δ := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      0 < a ∧ a ≤ 1/16 ∧ 0 < b ∧ b ≤ 1 ∧
      ∀ l ∈ Icc a (a+3*δ),
        l-a ≤ 1/16 ∧
        ∀ t ∈ Ioc (1/2-a) (1/2-a+l), |t-1/2| ≤ b/4 ∧ (t-(1/2-2*a))/2 ≤ b/4 := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hN
  have hScale : Tendsto logScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3 : ℝ))).comp (hN.atTop_mul_atTop₀ hL)
  have ha := (tendsto_inv_atTop_zero.comp hScale).const_mul (z/2)
  have hd := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/5 : ℝ))).comp hN
  have hDb := (hd.const_mul (3 : ℝ))
  have hAb := ((stripe_radius_div_cutoff.const_mul (z/2)).add
    (stripe_coarse_div_cutoff.const_mul (3 : ℝ)))
  have hquot : Tendsto (fun n : ℕ =>
      ((z/2)*(logScale n)⁻¹+3*(n : ℝ)^(-(1/5) : ℝ)) / (n : ℝ)^(-(19/100) : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, add_div, mul_div_assoc] using hAb
  have hb := (tendsto_rpow_neg_atTop (by norm_num : 0 < (19/100 : ℝ))).comp hN
  filter_upwards [hN.eventually_gt_atTop 1,
    (show Tendsto (fun n : ℕ => (z/2)*(logScale n)⁻¹) atTop (𝓝 0) by simpa using ha).eventually_le_const
      (show 0 < (1/16 : ℝ) by norm_num),
    (show Tendsto (fun n : ℕ => 3*(n : ℝ)^(-(1/5) : ℝ)) atTop (𝓝 0) by simpa using hDb).eventually_le_const
      (show 0 < (1/16 : ℝ) by norm_num),
    hb.eventually_le_const zero_lt_one, hquot.eventually_le_const (show 0 < (1/8 : ℝ) by norm_num)]
    with n hn ha₁ hd₁ hb₁ hquot₁
  dsimp only
  let a := (z/2)*(logScale n)⁻¹
  let δ := (n : ℝ)^(-(1/5) : ℝ)
  let b := (n : ℝ)^(-(19/100) : ℝ)
  have hN₀ : (0 : ℝ) < n := zero_lt_one.trans hn
  have hr : 0 < (logScale n)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hN₀ (Real.log_pos hn)) _)
  have ha₀ : 0 < a := mul_pos (half_pos hz) hr
  have hb₀ : 0 < b := Real.rpow_pos_of_pos hN₀ _
  have hd₀ : 0 ≤ δ := Real.rpow_nonneg hN₀.le _
  change (a+3*δ)/b ≤ 1/8 at hquot₁
  have hclose : a+3*δ ≤ b/8 := by
    have h := (div_le_iff₀ hb₀).mp hquot₁
    linarith
  refine ⟨ha₀, ha₁, hb₀, hb₁, ?_⟩
  intro l hl
  change l ∈ Icc a (a+3*δ) at hl
  change l-a ≤ 1/16 ∧ ∀ t ∈ Ioc (1/2-a) (1/2-a+l),
    |t-1/2| ≤ b/4 ∧ (t-(1/2-2*a))/2 ≤ b/4
  change 3*δ ≤ 1/16 at hd₁
  refine ⟨by linarith [hl.2], ?_⟩
  intro t ht
  change 1/2-a < t ∧ t ≤ 1/2-a+l at ht
  exact ⟨abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2, hl.2]⟩,
    by linarith [ht.2, hl.2]⟩

/-- At the S9 scale the baseline loss is at most half of the retained
stripe drift on every eligible prefix. -/
theorem eventual_stripe_labeled_oracle_drift {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let δ := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      ∀ l ∈ Icc a (a+3*δ),
        l*l^(1/10 : ℝ)/(24*(∫ t, stripeWeight localBump t)) ≤
          ∫ o, stripeLabeledOracleScore (Ioc (1/2-a) (1/2-a+l)) b (1/2-2*a) o
            ∂labeledObservationLaw := by
  let m := ∫ t, stripeWeight localBump t
  let C := (z/2)^(1/10 : ℝ)/(48*m)
  have hC : 0 < C := div_pos (Real.rpow_pos_of_pos (half_pos hz) _) (mul_pos (by norm_num) stripe_normalizer_pos)
  filter_upwards [eventual_stripe_oracle_geometry hz, stripe_cutoff_div_radius_power.eventually_le_const hC]
    with n hgeom hsmall
  dsimp only
  let a := (z/2)*(logScale n)⁻¹
  let δ := (n : ℝ)^(-(1/5) : ℝ)
  let b := (n : ℝ)^(-(19/100) : ℝ)
  rcases hgeom with ⟨ha, ha₁, hb, hb₁, hlevels⟩
  intro l hl
  rcases hlevels l hl with ⟨hl₁, hW⟩
  have he := stripe_labeled_oracle_mean_lower ha hl.1 ha₁ hl₁ hb hb₁
    (fun t ht => (hW t ht).1) (fun t ht => (hW t ht).2)
  have hr : 0 < (logScale n)⁻¹ := pos_of_mul_pos_right ha (half_pos hz).le
  have hsmall' := (div_le_iff₀ (Real.rpow_pos_of_pos hr (1/10))).mp hsmall
  have hbias : b ≤ a^(1/10 : ℝ)/(48*m) := by
    change b ≤ _ at hsmall'
    refine hsmall'.trans_eq ?_
    rw [show a^(1/10 : ℝ) = (z/2)^(1/10 : ℝ)*((logScale n)⁻¹)^(1/10 : ℝ) from
      Real.mul_rpow (half_pos hz).le hr.le]
    dsimp [C]
    ring
  have hpow := Real.rpow_le_rpow ha.le hl.1 (by norm_num : (0 : ℝ) ≤ 1/10)
  have hbl := hbias.trans (div_le_div_of_nonneg_right hpow (mul_nonneg (by norm_num) stripe_normalizer_pos.le))
  have hdiff := mul_le_mul_of_nonneg_left hbl (show 0 ≤ 2*l by linarith [hl.1])
  refine le_trans ?_ he
  linarith [show 2*l*(l^(1/10 : ℝ)/(48*m)) = l*l^(1/10 : ℝ)/(24*m) by ring,
    show (2/3 : ℝ)*(l*l^(1/10 : ℝ)/8/m) = 2*(l*l^(1/10 : ℝ)/(24*m)) by ring]

/-- The second moment at the S9 cutoff is the sum of the log-sized
baseline term and the power-sized stripe term. -/
theorem eventual_stripe_labeled_oracle_second_moment {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let δ := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      ∀ l ∈ Icc a (a+3*δ),
        (∫⁻ o, ENNReal.ofReal (stripeLabeledOracleScore (Ioc (1/2-a) (1/2-a+l)) b
          (1/2-2*a) o ^ 2) ∂labeledObservationLaw) ≤
          ENNReal.ofReal (48*l*Real.log n) +
            36 * ENNReal.ofReal (20*l^(1/10 : ℝ)/(∫ t, stripeWeight localBump t)) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventual_stripe_oracle_geometry hz, hN.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with n hgeom hn hL
  dsimp only
  let a := (z/2)*(logScale n)⁻¹
  let δ := (n : ℝ)^(-(1/5) : ℝ)
  let b := (n : ℝ)^(-(19/100) : ℝ)
  rcases hgeom with ⟨ha, ha₁, hb, hb₁, hlevels⟩
  intro l hl
  rcases hlevels l hl with ⟨hl₁, hW⟩
  have hm := stripe_labeled_oracle_second_moment ha.le hl.1 ha₁ hl₁ hb hb₁
    (fun t ht => (hW t ht).1) (fun t ht => (hW t ht).2)
  have hd : Real.log (1/(b/2)) = Real.log 2+(19/100)*Real.log n := by
    rw [Real.log_div one_ne_zero (div_pos hb (by norm_num)).ne', Real.log_one,
      Real.log_div hb.ne' two_ne_zero]
    rw [Real.log_rpow (zero_lt_one.trans hn)]
    ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hterm : 32+8*Real.log (1/(b/2)) ≤ 48*Real.log n := by
    rw [hd]
    change 1 ≤ Real.log (n : ℝ) at hL
    linarith
  refine hm.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
  calc
    _ ≤ l*(48*Real.log n) := mul_le_mul_of_nonneg_left hterm (ha.le.trans hl.1)
    _ = 48*l*Real.log n := by ring

/-- A centered error of order `n^(3/5)` is smaller than the population
drift even at the first eligible prefix. -/
theorem stripe_oracle_centering_slack {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ =>
      let a := (z/2)*(logScale n)⁻¹
      (n : ℝ)^(3/5 : ℝ)/((n : ℝ)*a*a^(1/10 : ℝ))) atTop (𝓝 0) := by
  let C := (z/2)^(11/10 : ℝ)
  have hC : 0 < C := Real.rpow_pos_of_pos (half_pos hz) _
  have h := (tendsto_log_power_div_sample_power (11/30) (by norm_num : 0 < (1/30 : ℝ))).div_const C
  have h' : Tendsto (fun n : ℕ => (Real.log n ^ (11/30 : ℝ)/(n : ℝ)^(1/30 : ℝ))/C) atTop (𝓝 0) := by
    simpa only [zero_div] using h
  refine h'.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hn
  let N : ℝ := n
  let L := Real.log N
  let a := (z/2)*(logScale n)⁻¹
  have hN : 0 < N := zero_lt_one.trans hn
  have hL : 0 < L := Real.log_pos hn
  have hr : 0 < (logScale n)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hN hL) _)
  have ha : 0 < a := mul_pos (half_pos hz) hr
  have hap : a*a^(1/10 : ℝ) = a^(11/10 : ℝ) := by
    calc
      _ = a^(1 : ℝ)*a^(1/10 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ha]; norm_num
  have hden : N*a*a^(1/10 : ℝ) = C*(N^(19/30 : ℝ)*L^(-(11/30) : ℝ)) := by
    rw [mul_assoc, hap]
    change N*((z/2)*(logScale n)⁻¹)^(11/10 : ℝ) = _
    rw [Real.mul_rpow (half_pos hz).le hr.le, stripe_radius_eq hn,
      Real.mul_rpow (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hL.le _),
      ← Real.rpow_mul hN.le, ← Real.rpow_mul hL.le]
    change N*(C*(N^((-(1/3) : ℝ)*(11/10))*L^((-(1/3) : ℝ)*(11/10)))) = _
    rw [mul_left_comm, ← mul_assoc N]
    have hprod : N * N^((-(1/3) : ℝ)*(11/10)) = N^(19/30 : ℝ) := by
      calc
        _ = N^(1 : ℝ)*N^((-(1/3) : ℝ)*(11/10)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hN]; norm_num
    rw [hprod]
    norm_num
  change (L^(11/30 : ℝ)/N^(1/30 : ℝ))/C = N^(3/5 : ℝ)/(N*a*a^(1/10 : ℝ))
  rw [hden, mul_comm C, div_mul_eq_div_div, div_mul_eq_div_div, ← Real.rpow_sub hN]
  norm_num only [show (3/5 : ℝ)-19/30 = -(1/30) by norm_num]
  rw [Real.rpow_neg hL.le (11/30), div_inv_eq_mul, Real.rpow_neg hN.le (1/30),
    div_eq_mul_inv (L^(11/30 : ℝ)), mul_comm ((N^(1/30 : ℝ))⁻¹)]

#print axioms eventual_stripe_oracle_geometry
#print axioms eventual_stripe_labeled_oracle_drift
#print axioms eventual_stripe_labeled_oracle_second_moment
#print axioms stripe_oracle_centering_slack

end GW.LEANFULLB
