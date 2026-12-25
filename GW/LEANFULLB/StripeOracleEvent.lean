import GW.LEANFULLB.StripeOracleEnvelope
import GW.LEANFULLB.StripePrefixBernstein
import GW.LEANG3.JointException

/-! The fixed-sample centered oracle event at the S9 scales. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG3 (Except)
open LEANH4 (LabeledObservation labeledObservationLaw)
open LEANCEX (stripeWeight localBump)
open LEANCEX2 (stripe_normalizer_pos)
open private tendsto_log_power_div_sample_power from GW.LEANFULLB.StripeScales

private theorem stripe_centering_threshold {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      let N : ℝ := n
      let L := Real.log N
      let B := 4/N^(-(19/100) : ℝ)
      2*(2*Real.sqrt (N*(C*L)*(3*L))+2*B*(3*L)+B) ≤ N^(3/5 : ℝ) := by
  have h₁ := (tendsto_log_power_div_sample_power 1
    (show (0 : ℝ) < 1/10 by norm_num)).const_mul (4*Real.sqrt (3*C))
  have h₂ := (tendsto_log_power_div_sample_power 1
    (show (0 : ℝ) < 41/100 by norm_num)).const_mul 48
  have h₃ := (tendsto_log_power_div_sample_power 0
    (show (0 : ℝ) < 41/100 by norm_num)).const_mul 8
  have hlim := (h₁.add h₂).add h₃
  simp only [mul_zero, add_zero, Real.rpow_zero, Real.rpow_one] at hlim
  filter_upwards [hlim.eventually_le_const zero_lt_one,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n h hn
  let N : ℝ := n
  let L := Real.log N
  have hN : 0 < N := zero_lt_one.trans hn
  have hL : 0 ≤ L := (Real.log_pos hn).le
  have hroot : Real.sqrt (N*(C*L)*(3*L)) =
      N^(1/2 : ℝ)*Real.sqrt (3*C)*L := by
    rw [show N*(C*L)*(3*L) = N*((3*C)*L^2) by ring,
      Real.sqrt_mul hN.le, Real.sqrt_mul (by positivity : 0 ≤ 3*C),
      Real.sqrt_sq_eq_abs, abs_of_nonneg hL, Real.sqrt_eq_rpow N, mul_assoc]
  have hB : 4/N^(-(19/100) : ℝ) = 4*N^(19/100 : ℝ) := by
    rw [Real.rpow_neg hN.le, div_inv_eq_mul]
  have hpow₁ : N^(1/2 : ℝ) / N^(3/5 : ℝ) = 1/N^(1/10 : ℝ) := by
    rw [← Real.rpow_sub hN, one_div (N ^ _), ← Real.rpow_neg hN.le]
    norm_num
  have hpow₂ : N^(19/100 : ℝ) / N^(3/5 : ℝ) = 1/N^(41/100 : ℝ) := by
    rw [← Real.rpow_sub hN, one_div (N ^ _), ← Real.rpow_neg hN.le]
    norm_num
  have hr :
      2*(2*Real.sqrt (N*(C*L)*(3*L)) + 2*(4/N^(-(19/100) : ℝ))*(3*L) +
        4/N^(-(19/100) : ℝ))/N^(3/5 : ℝ) =
        (4*Real.sqrt (3*C))*(L/N^(1/10 : ℝ))+48*(L/N^(41/100 : ℝ))+8*(1/N^(41/100 : ℝ)) := by
    rw [hroot, hB, show
      2*(2*(N^(1/2 : ℝ)*Real.sqrt (3*C)*L)+2*(4*N^(19/100 : ℝ))*(3*L)+4*N^(19/100 : ℝ)) =
        (4*Real.sqrt (3*C)*L)*N^(1/2 : ℝ)+(48*L)*N^(19/100 : ℝ)+8*N^(19/100 : ℝ) by ring]
    rw [add_div, add_div, mul_div_assoc, mul_div_assoc (48*L), mul_div_assoc 8, hpow₁, hpow₂]
    ring
  dsimp only
  have hratio := (div_le_iff₀ (Real.rpow_pos_of_pos hN (3/5))).mp
    (show _ / N^(3/5 : ℝ) ≤ (1 : ℝ) from by rw [hr]; exact h)
  simpa only [one_mul] using hratio

private theorem stripe_centering_probability {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 4*((n+1 : ℕ) : ℝ)*Real.exp (-(3*Real.log n)) ≤ ε := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hnat.eventually_gt_atTop 1, hnat.eventually_ge_atTop (8/ε)] with n hn hεn
  let N : ℝ := n
  have hN : 0 < N := zero_lt_one.trans hn
  have hexp : Real.exp (-(3*Real.log N)) = N⁻¹^3 := by
    rw [Real.exp_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl,
      Real.exp_nat_mul, Real.exp_log hN, inv_pow]
  calc
    _ = 4*(N+1)*N⁻¹^3 := by rw [hexp, Nat.cast_add, Nat.cast_one]
    _ ≤ 8*N^2*N⁻¹^3 := by
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (N-1)]) (by positivity)
    _ = 8/N := by field_simp [hN.ne']; ring
    _ ≤ ε := (div_le_iff₀ hN).2 (by
      simpa [mul_comm] using (div_le_iff₀ hε).1 hεn)

/-- With probability tending to one the full row sum differs from the
oracle population sum by at most `n^(3/5)` at every S9 prefix. -/
theorem eventual_stripe_centered_oracle {z : ℝ} (hz : 0 < z) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let δ := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      Except (Measure.pi (fun _ : Fin n => labeledObservationLaw)) (ENNReal.ofReal ε) (fun row =>
        ∀ l ∈ Icc a (a+3*δ),
          let f := stripeLabeledOracleScore (Ioc (1/2-a) (1/2-a+l)) b (1/2-2*a)
          |(∑ i, f (row i)) - n*(∫ o, f o ∂labeledObservationLaw)| ≤ (n : ℝ)^(3/5 : ℝ)) := by
  let m := ∫ t, stripeWeight localBump t
  let C := 48+720/m
  have hm : 0 < m := stripe_normalizer_pos
  have hC : 0 < C := by dsimp [C]; positivity
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  intro ε hε
  filter_upwards [eventual_stripe_oracle_geometry hz, eventual_stripe_oracle_full_cap hz,
    eventual_stripe_labeled_oracle_second_moment hz, stripe_centering_threshold hC,
    stripe_centering_probability hε, hN.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with n hgeo hcap hmoment hcut hprob hn hL
  dsimp only
  let P := labeledObservationLaw
  let a := (z/2)*(logScale n)⁻¹
  let δ := (n : ℝ)^(-(1/5) : ℝ)
  let b := (n : ℝ)^(-(19/100) : ℝ)
  let W : Set ℝ := Ioc (1/2-a) (1/2+3*δ)
  let e := stripeOracleCoordinate b
  let w := stripeLabeledOracleScore W b (1/2-2*a)
  let B := 4/b
  let N : ℝ := n
  let L := Real.log N
  let V := C*L
  letI : NoAtoms (P.map e) := stripe_oracle_coordinate_noAtoms b
  obtain ⟨ha, ha₁, hb, _, hW⟩ := hgeo
  have hl : a+3*δ ∈ Icc a (a+3*δ) := ⟨le_add_of_nonneg_right (by dsimp [δ]; positivity), le_rfl⟩
  have hmax := hW _ hl
  have heq : (1/2 : ℝ)-a+(a+3*δ) = 1/2+3*δ := by ring
  have hnear (t : ℝ) (ht : t ∈ W) : |t-1/2| ≤ b/4 :=
    (hmax.2 t (by rw [heq]; exact ht)).1
  have hw := measurable_stripeLabeledOracleScore (W := W) measurableSet_Ioc b (1/2-2*a)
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
    have h₃ : 48*L+36*(20/m) ≤ V := by
      dsimp [V, C]
      nlinarith only [mul_le_mul_of_nonneg_left hLog (show 0 ≤ 720/m by positivity),
        show 36*(20/m) = 720/m by ring]
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun o => sq_nonneg (w o))] at hbound
    apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ V by positivity)).mp
    refine hbound.trans ?_
    rw [← ENNReal.ofReal_ofNat 36, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans h₃)
  have htail := stripe_signed_prefix_bernstein (P := P)
    (measurable_stripeOracleCoordinate b) hw (stripe_oracle_coordinate_unit b)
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
      stripeLabeledOracleScore (Ioc (1/2-a) t) b (1/2-2*a) o = stripePrefixWeight e w t o := by
    rw [hW', stripe_oracle_score_single_coordinate hb hnear]
    rfl
  change (N^(3/5 : ℝ)) <
    |(∑ i, stripeLabeledOracleScore (Ioc (1/2-a) t) b (1/2-2*a) (row i)) -
      n*(∫ o, stripeLabeledOracleScore (Ioc (1/2-a) t) b (1/2-2*a) o ∂P)| at hrow
  simp_rw [hrep] at hrow
  exact ⟨t, ⟨(by norm_num : (0 : ℝ) ≤ 1/2).trans htmin, ht₁⟩, hcut.trans_lt hrow⟩

/-- The empirical oracle keeps at least half its population drift on
every eligible prefix of the original labeled sample. -/
theorem eventual_stripe_empirical_oracle_drift {z : ℝ} (hz : 0 < z) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let δ := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      Except (Measure.pi (fun _ : Fin n => labeledObservationLaw)) (ENNReal.ofReal ε) (fun row =>
        ∀ l ∈ Icc a (a+3*δ),
          (n : ℝ)*l*l^(1/10 : ℝ)/(48*(∫ t, stripeWeight localBump t)) ≤
            ∑ i, stripeLabeledOracleScore (Ioc (1/2-a) (1/2-a+l)) b (1/2-2*a) (row i)) := by
  let m := ∫ t, stripeWeight localBump t
  have hm : 0 < m := stripe_normalizer_pos
  have hM : 0 < 1/(48*m) := by positivity
  intro ε hε
  filter_upwards [eventual_stripe_centered_oracle hz ε hε, eventual_stripe_labeled_oracle_drift hz,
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

#print axioms eventual_stripe_centered_oracle
#print axioms eventual_stripe_empirical_oracle_drift

end GW.LEANFULLB
