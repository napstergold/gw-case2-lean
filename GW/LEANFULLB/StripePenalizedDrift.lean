import GW.LEANFULLB.StripeDiscarded

/-! Positive fitted drift after charging all discarded middle marks. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG1 (fits)
open LEANG3 (Except)
open LEANH4 (labeledObservationLaw)
open LEANCEX (stripeWeight localBump)
open LEANCEX2 (stripe_normalizer_pos)

private theorem stripe_discarded_budget_small {z k : ℝ} (hz : 0 < z) (hk : 0 < k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let r := (logScale n)⁻¹
      let a := (z/2)*r
      let b := (n : ℝ)^(-(19/100) : ℝ)
      let ρ := r/(Real.log n)^2
      16*b^2/(k*ρ*a^(1/10 : ℝ))/(1-((2 : ℝ)^(1/10 : ℝ))⁻¹) ≤ ε := by
  let q := ((2 : ℝ)^(1/10 : ℝ))⁻¹
  let C := 16/(k*(z/2)^(1/10 : ℝ)*(1-q))
  have hq : q < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hC : 0 ≤ C := div_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg hk.le (Real.rpow_nonneg (half_pos hz).le _)) (sub_nonneg.mpr hq.le))
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlim := stripe_prefix_cost_ratios.const_mul C
  rw [mul_zero] at hlim
  have hlim := hlim.eventually_le_const hε
  filter_upwards [hlim, hN.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with n hlim hn hL
  dsimp only
  let N : ℝ := n
  let L := Real.log N
  let r := (logScale n)⁻¹
  let b := N^(-(19/100) : ℝ)
  let ρ := r/L^2
  have hL' : (1 : ℝ) ≤ L := hL
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos
    (mul_pos (zero_lt_one.trans hn) (Real.log_pos hn)) _)
  have hρ : 0 < ρ := div_pos hr (by dsimp [L]; positivity)
  have hp : 0 < r^(1/10 : ℝ) := Real.rpow_pos_of_pos hr _
  have hz' : 0 < (z/2)^(1/10 : ℝ) := Real.rpow_pos_of_pos (half_pos hz) _
  change 16*b^2/(k*ρ*((z/2)*r)^(1/10 : ℝ))/(1-q) ≤ ε
  rw [Real.mul_rpow (half_pos hz).le hr.le]
  calc
    _ = C*(b^2/(ρ*r^(1/10 : ℝ))) := by
      dsimp only [C]
      field_simp [hk.ne', hρ.ne', hp.ne', hz'.ne', (sub_pos.mpr hq).ne']
      ring
    _ ≤ C*(L*(N^(-(1/2) : ℝ)/r +
        N^(-(1/5) : ℝ)*L/r^(1/10 : ℝ) + b^2/(ρ*r^(1/10 : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ hC
      have hB : 0 ≤ b^2/(ρ*r^(1/10 : ℝ)) := div_nonneg (sq_nonneg _) (mul_pos hρ hp).le
      have hR : 0 ≤ N^(-(1/2) : ℝ)/r + N^(-(1/5) : ℝ)*L/r^(1/10 : ℝ) := by
        have hL₀ := zero_le_one.trans hL'
        positivity
      calc
        _ = 1*(b^2/(ρ*r^(1/10 : ℝ))) := (one_mul _).symm
        _ ≤ L*(N^(-(1/2) : ℝ)/r +
            N^(-(1/5) : ℝ)*L/r^(1/10 : ℝ) + b^2/(ρ*r^(1/10 : ℝ))) :=
          mul_le_mul hL' (le_add_of_nonneg_left hR) hB (zero_le_one.trans hL')
    _ ≤ ε := hlim

/-- At the paper's cutoff, the count divided by the damping scale is at
most any fixed positive fraction of the drift, simultaneously in length. -/
theorem eventual_stripe_discarded_budget {z k ε : ℝ} (hz : 0 < z) (hk : 0 < k) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let r := (logScale n)⁻¹
      let a := (z/2)*r
      let D := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      let ρ := r/(Real.log n)^2
      Except (Measure.pi (fun _ : Fin n => labeledObservationLaw)) (ENNReal.ofReal ε)
        (fun row => ∀ l ∈ Icc a (a+3*D),
          stripeDiscardedCount (Ioc (1/2-a) (1/2-a+l)) b row / ρ ≤
            k*((n : ℝ)*l*l^(1/10 : ℝ))) := by
  filter_upwards [eventual_stripe_oracle_geometry hz, stripe_discarded_budget_small hz hk hε,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hgeo hbudget hn
  dsimp only
  let r := (logScale n)⁻¹
  let a := (z/2)*r
  let D := (n : ℝ)^(-(1/5) : ℝ)
  let b := (n : ℝ)^(-(19/100) : ℝ)
  let ρ := r/(Real.log n)^2
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn
  have hn' : 0 < n := Nat.cast_pos.mp hn₀
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hn₀ (Real.log_pos hn)) _)
  have hρ : 0 < ρ := div_pos hr (pow_pos (Real.log_pos hn) 2)
  have hA : a ≤ a+3*D := le_add_of_nonneg_right (by positivity)
  have hfull := (hgeo.2.2.2.2 (a+3*D) ⟨hA, le_rfl⟩).2
  refine (stripe_discarded_prefix_bound hn' hgeo.1 hA hgeo.2.2.1 hρ hk
    (fun t ht => (hfull t ht).1)).mono (ENNReal.ofReal_le_ofReal hbudget) ?_
  intro row hrow l hl
  apply (div_le_iff₀ hρ).2
  exact (hrow l hl).trans_eq (by ring)

/-- The retained score still has positive simultaneous drift after paying
for all discarded middle observations at either local endpoint. -/
theorem eventual_stripe_penalized_empirical_drift {z ε : ℝ} (hz : 0 < z) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let r := (logScale n)⁻¹
      let a := (z/2)*r
      let D := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      let ρ := r/(Real.log n)^2
      Except (Measure.pi (fun _ : Fin n => labeledObservationLaw)) (ENNReal.ofReal ε)
        (fun row => ∀ F ∈ fits (fun i => (row i).2), ∀ l ∈ Icc a (a+3*D),
          ((n : ℝ)*l*l^(1/10 : ℝ))/(192*(∫ t, stripeWeight localBump t)) ≤
            (∑ i, stripeFittedScore (Ioc (1/2-a) (1/2-a+l)) b (1/2-2*a) F (row i)) -
              stripeDiscardedCount (Ioc (1/2-a) (1/2-a+l)) b row / ρ) := by
  let m := ∫ t, stripeWeight localBump t
  have hm : 0 < m := stripe_normalizer_pos
  have hε' := half_pos hε
  filter_upwards [eventual_stripe_fitted_empirical_drift hz hε',
    eventual_stripe_discarded_budget hz (show 0 < 1/(192*m) by positivity) hε']
    with n hfit hdiscard
  dsimp only
  refine (hfit.union hdiscard).mono ?_ ?_
  · rw [← ENNReal.ofReal_add hε'.le hε'.le, add_halves]
  intro row ⟨hfit, hdiscard⟩ F hF l hl
  have hf := hfit F hF l hl
  have hd := hdiscard l hl
  linarith only [hf, hd,
    show (n : ℝ)*l*l^(1/10 : ℝ)/(96*m) =
      (n : ℝ)*l*l^(1/10 : ℝ)/(192*m)+(1/(192*m))*((n : ℝ)*l*l^(1/10 : ℝ)) by ring]

#print axioms eventual_stripe_discarded_budget
#print axioms eventual_stripe_penalized_empirical_drift

end GW.LEANFULLB
