import GW.LEANFULLB.StripeReflectedPrefix
import GW.LEANFULLB.StripeOracleEvent

/-! Reflected prefix concentration at the S9 scales. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG3 (Except)
open LEANH4 (LabeledObservation)
open LEANCEX (stripeWeight localBump)
open LEANCEX2 (stripe_normalizer_pos)
open private stripe_cutoff_div_radius_power from GW.LEANFULLB.StripeOracleScales
open private stripe_centering_threshold stripe_centering_probability from GW.LEANFULLB.StripeOracleEvent

/-- At the S9 scale the baseline loss is at most half of the retained
stripe drift on every eligible prefix. -/
theorem eventual_stripe_reflected_oracle_population_drift {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let δ := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      ∀ l ∈ Icc a (a+3*δ),
        l*l^(1/10 : ℝ)/(24*(∫ t, stripeWeight localBump t)) ≤
          ∫ o, stripeReflectedOracleScore (Ioc (1/2-a) (1/2-a+l)) b (1/2-2*a) o
            ∂stripeReflectedLabeledLaw := by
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
  have he := stripe_reflected_labeled_oracle_mean_lower ha hl.1 ha₁ hl₁ hb hb₁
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
theorem eventual_stripe_reflected_oracle_second_moment {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let δ := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      ∀ l ∈ Icc a (a+3*δ),
        (∫⁻ o, ENNReal.ofReal (stripeReflectedOracleScore (Ioc (1/2-a) (1/2-a+l)) b
          (1/2-2*a) o ^ 2) ∂stripeReflectedLabeledLaw) ≤
          ENNReal.ofReal (48*l*Real.log n) +
            64 * ENNReal.ofReal (20*l^(1/10 : ℝ)/(∫ t, stripeWeight localBump t)) := by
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
  have hm := stripe_reflected_labeled_oracle_second_moment ha.le hl.1 ha₁ hl₁ hb hb₁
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

/-- With probability tending to one the full row sum differs from the
oracle population sum by at most `n^(3/5)` at every S9 prefix. -/
theorem eventual_stripe_reflected_centered_oracle {z : ℝ} (hz : 0 < z) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let δ := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      Except (Measure.pi (fun _ : Fin n => stripeReflectedLabeledLaw)) (ENNReal.ofReal ε) (fun row =>
        ∀ l ∈ Icc a (a+3*δ),
          let f := stripeReflectedOracleScore (Ioc (1/2-a) (1/2-a+l)) b (1/2-2*a)
          |(∑ i, f (row i)) - n*(∫ o, f o ∂stripeReflectedLabeledLaw)| ≤ (n : ℝ)^(3/5 : ℝ)) := by
  let m := ∫ t, stripeWeight localBump t
  let C := 48+1280/m
  have hm : 0 < m := stripe_normalizer_pos
  have hC : 0 < C := by dsimp [C]; positivity
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  intro ε hε
  filter_upwards [eventual_stripe_oracle_geometry hz, eventual_stripe_reflected_oracle_full_cap hz,
    eventual_stripe_reflected_oracle_second_moment hz, stripe_centering_threshold hC,
    stripe_centering_probability hε, hN.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with n hgeo hcap hmoment hcut hprob hn hL
  dsimp only
  let P := stripeReflectedLabeledLaw
  let a := (z/2)*(logScale n)⁻¹
  let δ := (n : ℝ)^(-(1/5) : ℝ)
  let b := (n : ℝ)^(-(19/100) : ℝ)
  let W : Set ℝ := Ioc (1/2-a) (1/2+3*δ)
  let e := stripeReflectedOracleCoordinate b
  let w := stripeReflectedOracleScore W b (1/2-2*a)
  let B := 4/b
  let N : ℝ := n
  let L := Real.log N
  let V := C*L
  letI : NoAtoms (P.map e) := stripe_reflected_oracle_coordinate_noAtoms b
  obtain ⟨ha, ha₁, hb, _, hW⟩ := hgeo
  have hl : a+3*δ ∈ Icc a (a+3*δ) := ⟨le_add_of_nonneg_right (by dsimp [δ]; positivity), le_rfl⟩
  have hmax := hW _ hl
  have heq : (1/2 : ℝ)-a+(a+3*δ) = 1/2+3*δ := by ring
  have hnear (t : ℝ) (ht : t ∈ W) : |t-1/2| ≤ b/4 :=
    (hmax.2 t (by rw [heq]; exact ht)).1
  have hw := measurable_stripeReflectedOracleScore (W := W) measurableSet_Ioc b (1/2-2*a)
  have hB : 0 < B := by positivity
  have hLog : 1 ≤ L := hL
  have hsquare : (∫ o, w o ^ 2 ∂P) ≤ V := by
    have hI : Integrable (fun o => w o ^ 2) P := by
      apply Integrable.of_mem_Icc 0 (B^2) (hw.pow_const 2).aemeasurable
      filter_upwards [hcap] with o ho
      exact ⟨sq_nonneg _, (sq_abs (w o)).ge.trans (pow_le_pow_left₀ (abs_nonneg _) ho 2)⟩
    have hbound := hmoment _ hl
    rw [heq] at hbound
    change (∫⁻ o, ENNReal.ofReal (w o ^ 2) ∂P) ≤ _ at hbound
    have hlen : a+3*δ ≤ 1 := by linarith [hmax.1]
    have hpow : (a+3*δ)^(1/10 : ℝ) ≤ 1 :=
      Real.rpow_le_one (ha.le.trans hl.1) hlen (by norm_num)
    have h₁ : 48*(a+3*δ)*L ≤ 48*L := by nlinarith only [mul_le_mul_of_nonneg_right hlen (show 0 ≤ L by linarith)]
    have h₂ : 20*(a+3*δ)^(1/10 : ℝ)/m ≤ 20/m :=
      div_le_div_of_nonneg_right (by linarith) hm.le
    have h₃ : 48*L+64*(20/m) ≤ V := by
      dsimp [V, C]
      nlinarith only [mul_le_mul_of_nonneg_left hLog (show 0 ≤ 1280/m by positivity),
        show 64*(20/m) = 1280/m by ring]
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun o => sq_nonneg (w o))] at hbound
    apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ V by positivity)).mp
    refine hbound.trans ?_
    rw [← ENNReal.ofReal_ofNat 64, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans h₃)
  have htail := stripe_signed_prefix_bernstein (P := P)
    (measurable_stripeReflectedOracleCoordinate b) hw (stripe_reflected_oracle_coordinate_unit b)
    hB (show 0 ≤ V by positivity) (show 0 < 3*L by linarith) hcap hsquare
    (Nat.cast_pos.mp (zero_lt_one.trans hn))
  let Q := Measure.pi (fun _ : Fin n => P)
  apply Except.of_outer
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hprob)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ := Q) _)]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono (s₂ := _) ?_).trans htail
  intro row hbad
  push_neg at hbad
  obtain ⟨l, hl, hrow⟩ := hbad
  change l ∈ Icc a (a+3*δ) at hl
  have hwidth : a+3*δ-a ≤ 1/16 := hmax.1
  let t := 1/2-a+l
  have htmin : (1/2 : ℝ) ≤ t := by dsimp [t]; linarith [hl.1]
  have htmax : t ≤ 1/2+3*δ := by dsimp [t]; linarith [hl.2]
  have hδ : 3*δ ≤ 1/16 := (add_sub_cancel_left a (3*δ)) ▸ hwidth
  have ht₁ : t ≤ 1 := htmax.trans ((add_le_add_left hδ (1/2)).trans (by norm_num))
  have hW' : Ioc (1/2-a) t = W ∩ Iic t := by
    ext y
    exact ⟨fun hy => ⟨⟨hy.1, hy.2.trans htmax⟩, hy.2⟩, fun hy => ⟨hy.1.1, hy.2⟩⟩
  have hrep (o : LabeledObservation) :
      stripeReflectedOracleScore (Ioc (1/2-a) t) b (1/2-2*a) o = stripePrefixWeight e w t o := by
    rw [hW', stripe_reflected_oracle_single_coordinate hb hnear]
    rfl
  change (N^(3/5 : ℝ)) <
    |(∑ i, stripeReflectedOracleScore (Ioc (1/2-a) t) b (1/2-2*a) (row i)) -
      n*(∫ o, stripeReflectedOracleScore (Ioc (1/2-a) t) b (1/2-2*a) o ∂P)| at hrow
  simp_rw [hrep] at hrow
  exact ⟨t, ⟨(by norm_num : (0 : ℝ) ≤ 1/2).trans htmin, ht₁⟩, hcut.trans_lt hrow⟩

/-- The empirical oracle keeps at least half its population drift on
every eligible prefix of the reflected labeled sample. -/
theorem eventual_stripe_reflected_empirical_oracle_drift {z : ℝ} (hz : 0 < z) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let δ := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      Except (Measure.pi (fun _ : Fin n => stripeReflectedLabeledLaw)) (ENNReal.ofReal ε) (fun row =>
        ∀ l ∈ Icc a (a+3*δ),
          (n : ℝ)*l*l^(1/10 : ℝ)/(48*(∫ t, stripeWeight localBump t)) ≤
            ∑ i, stripeReflectedOracleScore (Ioc (1/2-a) (1/2-a+l)) b (1/2-2*a) (row i)) := by
  let m := ∫ t, stripeWeight localBump t
  have hm : 0 < m := stripe_normalizer_pos
  have hM : 0 < 1/(48*m) := by positivity
  intro ε hε
  filter_upwards [eventual_stripe_reflected_centered_oracle hz ε hε, eventual_stripe_reflected_oracle_population_drift hz,
    eventual_stripe_oracle_geometry hz, (stripe_oracle_centering_slack hz).eventually_le_const hM,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hgood hd hgeom hslack hn
  dsimp only
  let a := (z/2)*(logScale n)⁻¹
  obtain ⟨ha, _, _, _, _⟩ := hgeom
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn
  change (n : ℝ)^(3/5 : ℝ)/((n : ℝ)*a*a^(1/10 : ℝ)) ≤ 1/(48*m) at hslack
  have hsmall := (div_le_iff₀ (show 0 < (n : ℝ)*a*a^(1/10 : ℝ) by positivity)).mp hslack
  refine hgood.mono le_rfl ?_
  intro row hr l hl
  have hl₀ : 0 ≤ l := ha.le.trans hl.1
  have hpow := Real.rpow_le_rpow ha.le hl.1 (by norm_num : (0 : ℝ) ≤ 1/10)
  have hscale := mul_le_mul (mul_le_mul_of_nonneg_left hl.1 hn₀.le) hpow
    (Real.rpow_nonneg ha.le _) (mul_nonneg hn₀.le hl₀)
  have hE := mul_le_mul_of_nonneg_left (hd l hl) hn₀.le
  have he := (abs_le.mp (hr l hl)).1
  calc
    _ = (n : ℝ)*(l*l^(1/10 : ℝ)/(24*m)) -
        (1/(48*m))*((n : ℝ)*l*l^(1/10 : ℝ)) := by ring
    _ ≤ _ := by linarith only [hE, he, hsmall.trans (mul_le_mul_of_nonneg_left hscale hM.le)]

end GW.LEANFULLB
