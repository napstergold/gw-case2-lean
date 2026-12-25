import GW.LEANFULLB.StripeOracleEvent
import GW.LEANFULLB.StripeReplacementBudget

/-! The retained empirical drift after the partners are fitted. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG1 (fits)
open LEANG3 (Except)
open LEANH4 (labeledObservationLaw)
open LEANCEX (stripeWeight localBump)
open LEANCEX2 (stripe_normalizer_pos)
open private stripe_radius_eq from GW.LEANFULLB.StripeOracleScales
open private tendsto_log_power_div_sample_power from GW.LEANFULLB.StripeScales

private theorem stripe_replacement_threshold_slack {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ =>
      let a := (z/2)*(logScale n)⁻¹
      (n : ℝ)^(5/8 : ℝ)/((n : ℝ)*a*a^(1/10 : ℝ))) atTop (𝓝 0) := by
  let C := (z/2)^(11/10 : ℝ)
  have h := (tendsto_log_power_div_sample_power (11/30) (by norm_num : 0 < (1/120 : ℝ))).div_const C
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hn
  let N : ℝ := n
  let L := Real.log N
  let a := (z/2)*(logScale n)⁻¹
  have hN : 0 < N := zero_lt_one.trans hn
  have hL := Real.log_pos hn
  have hr : 0 < (logScale n)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hN hL) _)
  have ha : 0 < a := mul_pos (half_pos hz) hr
  have hden : N*a*a^(1/10 : ℝ) = C*(N^(19/30 : ℝ)*L^(-(11/30) : ℝ)) := by
    calc
      _ = N*(a^(1 : ℝ)*a^(1/10 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
      _ = N*a^(11/10 : ℝ) := by rw [← Real.rpow_add ha]; norm_num
      _ = N*(C*(N^(-(11/30) : ℝ)*L^(-(11/30) : ℝ))) := by
        dsimp [a]
        rw [Real.mul_rpow (half_pos hz).le hr.le, stripe_radius_eq hn,
          Real.mul_rpow (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hL.le _),
          ← Real.rpow_mul hN.le, ← Real.rpow_mul hL.le]
        change N*(C*(N^((-(1/3):ℝ)*(11/10))*L^((-(1/3):ℝ)*(11/10)))) = _
        norm_num
      _ = C*((N^(1 : ℝ)*N^(-(11/30) : ℝ))*L^(-(11/30) : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hN]; norm_num
  change (L^(11/30 : ℝ)/N^(1/120 : ℝ))/C = N^(5/8 : ℝ)/(N*a*a^(1/10 : ℝ))
  rw [hden, mul_comm C, div_mul_eq_div_div, div_mul_eq_div_div, ← Real.rpow_sub hN,
    show (5/8 : ℝ)-19/30 = -(1/120) by norm_num, Real.rpow_neg hL.le (11/30),
    div_inv_eq_mul, Real.rpow_neg hN.le, div_eq_mul_inv (L^(11/30 : ℝ))]
  ring

/-- Even with fitted partners the retained score on every eligible prefix
has positive drift, on the same event for all maximizing interpolations. -/
theorem eventual_stripe_fitted_empirical_drift {z : ℝ} (hz : 0 < z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let D := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      Except (Measure.pi (fun _ : Fin n => labeledObservationLaw)) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits (fun i => (row i).2), ∀ l ∈ Icc a (a+3*D),
          (n : ℝ)*l*l^(1/10 : ℝ)/(96*(∫ t, stripeWeight localBump t)) ≤
            ∑ i, stripeFittedScore (Ioc (1/2-a) (1/2-a+l)) b (1/2-2*a) F (row i)) := by
  let m := ∫ t, stripeWeight localBump t
  have hm : 0 < m := stripe_normalizer_pos
  have hM : 0 < 1/(96*m) := by positivity
  have hε' : 0 < ε/3 := by positivity
  filter_upwards [eventual_stripe_empirical_oracle_drift hz (ε/3) hε',
    eventual_stripe_fitted_score_envelope hz hε', eventual_stripe_replacement_budget hz hε',
    eventual_stripe_oracle_geometry hz, (stripe_replacement_threshold_slack hz).eventually_le_const hM,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1]
    with n horacle hfit hbudget hgeo hslack hn
  dsimp only
  let N : ℝ := n
  let a := (z/2)*(logScale n)⁻¹
  let D := N^(-(1/5) : ℝ)
  let b := N^(-(19/100) : ℝ)
  have ha : 0 < a := hgeo.1
  have hN : 0 < N := zero_lt_one.trans hn
  have hcost : N^(5/8 : ℝ) ≤ (1/(96*m))*(N*a*a^(1/10 : ℝ)) :=
    (div_le_iff₀ (by positivity : 0 < N*a*a^(1/10 : ℝ))).mp hslack
  refine ((horacle.union hfit).union hbudget).mono ?_ ?_
  · rw [← ENNReal.ofReal_add hε'.le hε'.le,
      ← ENNReal.ofReal_add (add_nonneg hε'.le hε'.le) hε'.le]
    apply ENNReal.ofReal_le_ofReal
    linarith
  intro row ⟨⟨horacle, hfit⟩, hbudget⟩ F hF l hl
  have hl₀ : 0 ≤ l := ha.le.trans hl.1
  have hp := Real.rpow_le_rpow ha.le hl.1 (by norm_num : (0 : ℝ) ≤ 1/10)
  have hsmall := hcost.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hl.1 hN.le) hp
      (Real.rpow_nonneg ha.le _) (mul_nonneg hN.le hl₀)) hM.le)
  let W := Ioc (1/2-a) (1/2-a+l)
  let x := 1/2-2*a
  let u := fun i => stripeLabeledOracleScore W b x (row i)
  let v := fun i => stripeFittedScore W b x F (row i)
  have hrow (i : Fin n) : u i-v i ≤
      stripeReplacementEnvelope W b x D (N^(-(1/2):ℝ)) (row i) := by
    have h := hfit F hF l hl i
    change |v i-u i| ≤ _ at h
    exact (le_abs_self (u i-v i)).trans ((abs_sub_comm (u i) (v i)).le.trans h)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  rw [Finset.sum_sub_distrib] at hsum
  have herror : (∑ i, u i)-(∑ i, v i) ≤ N^(5/8:ℝ) := hsum.trans (hbudget l hl)
  have hdrift : N*l*l^(1/10:ℝ)/(48*m) ≤ ∑ i, u i := horacle l hl
  change N*l*l^(1/10:ℝ)/(96*m) ≤ ∑ i, v i
  linarith only [herror, hdrift, hsmall,
    show N*l*l^(1/10 : ℝ)/(48*m) =
      N*l*l^(1/10 : ℝ)/(96*m)+(1/(96*m))*(N*l*l^(1/10 : ℝ)) by ring]

#print axioms eventual_stripe_fitted_empirical_drift

end GW.LEANFULLB
