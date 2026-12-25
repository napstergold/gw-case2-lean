import GW.LEANFULLB.StripeReplacementFitting
import GW.LEANFULLB.StripeOracleCoordinate

/-! A single Markov bound for the two fitted-partner costs in S9. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG3 (Except)
open LEANH4 (LabeledObservation labeledObservationLaw)
open LEANCEX (stripeWeight localBump)
open LEANCEX2 (stripe_normalizer_pos)
open private stripe_oracle_trial_levels from GW.LEANFULLB.StripeOraclePopulation
open private stripe_replacement_scale_geometry from GW.LEANFULLB.StripeReplacementFitting
open private tendsto_log_power_div_sample_power from GW.LEANFULLB.StripeScales

noncomputable section

private theorem stripe_replacement_envelope_as_oracle (W : Set ℝ) (b x D E : ℝ)
    (o : LabeledObservation) :
    stripeReplacementEnvelope W b x D E o =
      2*(if o.1 = true then E else D)*(stripeLabeledOracleScore W b x o)^2 := by
  rcases o with ⟨k, v, i⟩
  cases k <;> simp [stripeReplacementEnvelope, stripeLabeledOracleScore,
    stripeLabeledBaseScore, stripeLabeledLocalScore]

/-- Every eligible prefix pays no more replacement cost than the full
window, since the row envelope is a nonnegative weight on one visit. -/
theorem stripe_replacement_envelope_prefix_le {W : Set ℝ} {b D E : ℝ}
    (hb : 0 < b) (hW : ∀ t ∈ W, |t-1/2| ≤ b/4) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (x c : ℝ) (o : LabeledObservation) :
    stripeReplacementEnvelope (W ∩ Iic c) b x D E o ≤
      stripeReplacementEnvelope W b x D E o := by
  rw [stripe_replacement_envelope_as_oracle, stripe_replacement_envelope_as_oracle,
    stripe_oracle_score_single_coordinate hb hW]
  by_cases h : stripeOracleCoordinate b o ≤ c
  · simp [h]
  · rw [if_neg h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      ← stripe_replacement_envelope_as_oracle]
    exact stripe_replacement_envelope_nonneg hD hE W b x o

private theorem stripe_replacement_full_mean {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let D := (n : ℝ)^(-(1/5) : ℝ)
      let E := (n : ℝ)^(-(1/2) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      (∫⁻ o, ENNReal.ofReal (stripeReplacementEnvelope
          (Ioc (1/2-a) (1/2+3*D)) b (1/2-2*a) D E o) ∂labeledObservationLaw) ≤
        ENNReal.ofReal (576*D^2*Real.log n +
          (1440/(∫ t, stripeWeight localBump t))*E) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventual_stripe_oracle_geometry hz, stripe_replacement_scale_geometry hz,
    hn.eventually_gt_atTop 1, (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1]
    with n hgeom hsc hN hL
  dsimp only
  let a := (z/2)*(logScale n)⁻¹
  let D := (n : ℝ)^(-(1/5) : ℝ)
  let E := (n : ℝ)^(-(1/2) : ℝ)
  let b := (n : ℝ)^(-(19/100) : ℝ)
  let l := a+3*D
  let m := ∫ t, stripeWeight localBump t
  have hm : 0 < m := stripe_normalizer_pos
  obtain ⟨ha, ha₀, hb, hb₁, hgeom⟩ := hgeom
  have haD : a ≤ 3*D := hsc.2.1
  change 0 < a at ha
  change a ≤ 1/16 at ha₀
  change 0 < b at hb
  have hl : l ∈ Icc a (a+3*D) := ⟨le_add_of_nonneg_right (by positivity), le_rfl⟩
  obtain ⟨hlen, hgeo⟩ := hgeom l hl
  change l-a ≤ 1/16 at hlen
  have htrial (t : ℝ) (ht : t ∈ Ioc (1/2-a) (1/2-a+l)) :
      (t+(1/2-2*a))/2 ∈ Icc (1/4) (3/4) ∧ |t-(t+(1/2-2*a))/2| ≤ b/4 := by
    obtain ⟨hi, hle, _⟩ := stripe_oracle_trial_levels ha.le ha₀ hlen ht
    refine ⟨hi, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hle), show t-(t+(1/2-2*a))/2 = (t-(1/2-2*a))/2 by ring]
    exact (hgeo t ht).2
  have hbound := stripe_replacement_envelope_lintegral ha.le hl.1 ha₀ hlen hb hb₁
    (show 1/2-2*a ∈ Icc (3/8:ℝ) (1/2) from ⟨by linarith, by linarith⟩)
    (show 0 ≤ D by positivity) (show 0 ≤ E by positivity)
    (fun t ht => (hgeo t ht).1) htrial
  dsimp only at hbound
  have heq : (1/2:ℝ)-a+l = 1/2+3*D := by dsimp [l]; ring
  rw [heq] at hbound
  have hlog : Real.log (1/(b/2)) = Real.log 2+(19/100)*Real.log n := by
    rw [Real.log_div one_ne_zero (div_pos hb (by norm_num)).ne', Real.log_one,
      Real.log_div hb.ne' two_ne_zero]
    rw [Real.log_rpow (zero_lt_one.trans hN)]
    ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog2₀ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  change 1 ≤ Real.log (n : ℝ) at hL
  have hL₀ : 0 ≤ Real.log n := by linarith
  have hterm : 32+8*Real.log (1/(b/2)) ≤ 48*Real.log n := by
    rw [hlog]
    linarith
  have hlenD : l ≤ 6*D := by dsimp [l]; linarith
  have hl₀ : 0 ≤ l := ha.le.trans hl.1
  have hp : l^(1/10 : ℝ) ≤ 1 :=
    Real.rpow_le_one hl₀ (by linarith) (by norm_num)
  refine hbound.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 72*E),
    ← ENNReal.ofReal_add (show 0 ≤ 2*D*(l*(32+8*Real.log (1/(b/2)))) by
      rw [hlog]; positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hbase : 2*D*(l*(32+8*Real.log (1/(b/2)))) ≤ 576*D^2*Real.log n := by
    calc
      _ ≤ 2*D*((6*D)*(48*Real.log n)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hlenD hterm (by rw [hlog]; positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have hstripe : 72*E*(20*l^(1/10 : ℝ)/m) ≤ (1440/m)*E := by
    calc
      _ ≤ 72*E*(20*1/m) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hm.le) (by positivity)
      _ = _ := by ring
  exact add_le_add hbase hstripe

private theorem stripe_replacement_mean_small (C : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)*(576*((n : ℝ)^(-(1/5) : ℝ))^2*Real.log n +
      C*(n : ℝ)^(-(1/2) : ℝ))/(n : ℝ)^(5/8 : ℝ)) atTop (𝓝 0) := by
  have h₁ := (tendsto_log_power_div_sample_power 1 (by norm_num : (0:ℝ)<1/40)).const_mul 576
  have h₂ := (tendsto_log_power_div_sample_power 0 (by norm_num : (0:ℝ)<1/8)).const_mul C
  have h := h₁.add h₂
  rw [mul_zero, mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hn
  let N : ℝ := n
  have hN : 0 < N := zero_lt_one.trans hn
  have hbase : (N^(-(1/5) : ℝ))^2 = N^(-(2/5) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  change 576*(Real.log N ^ (1:ℝ)/N^(1/40:ℝ))+C*(Real.log N ^ (0:ℝ)/N^(1/8:ℝ)) =
    N*(576*(N^(-(1/5) : ℝ))^2*Real.log N+C*N^(-(1/2) : ℝ))/N^(5/8:ℝ)
  rw [Real.rpow_one, Real.rpow_zero, mul_add, add_div, hbase,
    show N*(576*N^(-(2/5):ℝ)*Real.log N) = (576*Real.log N)*(N*N^(-(2/5):ℝ)) by ring,
    show N*(C*N^(-(1/2):ℝ)) = C*(N*N^(-(1/2):ℝ)) by ring, mul_div_assoc, mul_div_assoc C]
  have hpow (k : ℝ) : (N*N^k)/N^(5/8:ℝ) = N^(1+k-5/8:ℝ) := by
    calc
      _ = (N^(1:ℝ)*N^k)/N^(5/8:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hN, ← Real.rpow_sub hN]
  rw [hpow, hpow, show (1+ -(2/5)-5/8:ℝ) = -(1/40) by norm_num,
    show (1+ -(1/2)-5/8:ℝ) = -(1/8) by norm_num, Real.rpow_neg hN.le, Real.rpow_neg hN.le]
  ring

private theorem stripe_sum_markov {f : LabeledObservation → ℝ} (hf : Measurable f)
    (h₀ : ∀ o, 0 ≤ f o) {n : ℕ} {B t : ℝ} (ht : 0 < t)
    (hμ : (∫⁻ o, ENNReal.ofReal (f o) ∂labeledObservationLaw) ≤ ENNReal.ofReal B) :
    (Measure.pi (fun _ : Fin n => labeledObservationLaw))
      {row | t ≤ ∑ i, f (row i)} ≤ ENNReal.ofReal ((n : ℝ)*B/t) := by
  let P := Measure.pi (fun _ : Fin n => labeledObservationLaw)
  let g (row : Fin n → LabeledObservation) := ENNReal.ofReal (∑ i, f (row i))
  have hg : Measurable g :=
    (Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).ennreal_ofReal
  have hsum : (∫⁻ row, g row ∂P) ≤ ENNReal.ofReal ((n : ℝ)*B) := by
    have he : g = fun row => ∑ i, ENNReal.ofReal (f (row i)) := by
      funext row
      exact ENNReal.ofReal_sum_of_nonneg (fun i _ => h₀ (row i))
    rw [he, lintegral_finset_sum (f := fun i (row : Fin n → LabeledObservation) => ENNReal.ofReal (f (row i))) _
      (fun i _ => hf.ennreal_ofReal.comp (measurable_pi_apply i))]
    calc
      _ ≤ ∑ _i : Fin n, ENNReal.ofReal B := by
        apply Finset.sum_le_sum
        intro i _
        rw [← lintegral_map hf.ennreal_ofReal (measurable_pi_apply i),
          show P.map (fun row => row i) = labeledObservationLaw from
            BT3L_GAUSS.map_eval_pi _ i]
        exact hμ
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  calc
    _ ≤ P {row | ENNReal.ofReal t ≤ g row} :=
      measure_mono (fun _ h => ENNReal.ofReal_le_ofReal h)
    _ ≤ (∫⁻ row, g row ∂P)/ENNReal.ofReal t :=
      meas_ge_le_lintegral_div hg.aemeasurable (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top
    _ ≤ _ := (ENNReal.div_le_div_right hsum _).trans_eq (ENNReal.ofReal_div_of_pos ht).symm

/-- The two replacement costs over every prefix are bounded by
`n^(5/8)` with probability tending to one. -/
theorem eventual_stripe_replacement_budget {z : ℝ} (hz : 0 < z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let D := (n : ℝ)^(-(1/5) : ℝ)
      let E := (n : ℝ)^(-(1/2) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      Except (Measure.pi (fun _ : Fin n => labeledObservationLaw)) (ENNReal.ofReal ε) (fun row =>
        ∀ l ∈ Icc a (a+3*D),
          ∑ i, stripeReplacementEnvelope (Ioc (1/2-a) (1/2-a+l))
            b (1/2-2*a) D E (row i) ≤ (n : ℝ)^(5/8 : ℝ)) := by
  let C := 1440/(∫ t, stripeWeight localBump t)
  filter_upwards [stripe_replacement_full_mean hz, eventual_stripe_oracle_geometry hz,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
    (stripe_replacement_mean_small C).eventually_le_const hε] with n hmean hgeo hn hsmall
  dsimp only
  let a := (z/2)*(logScale n)⁻¹
  let D := (n : ℝ)^(-(1/5) : ℝ)
  let E := (n : ℝ)^(-(1/2) : ℝ)
  let b := (n : ℝ)^(-(19/100) : ℝ)
  let W := Ioc (1/2-a) (1/2+3*D)
  let f := stripeReplacementEnvelope W b (1/2-2*a) D E
  let P := Measure.pi (fun _ : Fin n => labeledObservationLaw)
  obtain ⟨_, _, hb, _, hgeo⟩ := hgeo
  have hl : a+3*D ∈ Icc a (a+3*D) := ⟨le_add_of_nonneg_right (by positivity), le_rfl⟩
  have hclose (t : ℝ) (ht : t ∈ W) : |t-1/2| ≤ b/4 := by
    have hhi : (1/2:ℝ)+3*D = 1/2-a+(a+3*D) := by ring
    exact ((hgeo _ hl).2 t ⟨ht.1, hhi ▸ ht.2⟩).1
  have hD : 0 ≤ D := by positivity
  have hE : 0 ≤ E := by positivity
  have hm := stripe_sum_markov (n := n)
    (measurable_stripeReplacementEnvelope measurableSet_Ioc b (1/2-2*a) D E)
    (stripe_replacement_envelope_nonneg hD hE W b (1/2-2*a))
    (Real.rpow_pos_of_pos (zero_lt_one.trans hn) (5/8:ℝ)) hmean
  have hfull : Except P (ENNReal.ofReal ε) (fun row => ∑ i, f (row i) ≤ (n : ℝ)^(5/8:ℝ)) := by
    apply Except.of_outer
    have hsub : {row : Fin n → LabeledObservation | ¬ ∑ i, f (row i) ≤ (n : ℝ)^(5/8:ℝ)} ⊆
        {row | (n : ℝ)^(5/8:ℝ) ≤ ∑ i, f (row i)} := fun _ hr => (lt_of_not_ge hr).le
    exact (measure_mono hsub).trans (hm.trans (ENNReal.ofReal_le_ofReal hsmall))
  refine hfull.mono le_rfl ?_
  intro row hr l hl
  have hlmax : l ≤ a+3*D := hl.2
  have hhi : 1/2-a+l ≤ (1/2:ℝ)+3*D := by linarith
  have hW : Ioc (1/2-a) (1/2-a+l) = W ∩ Iic (1/2-a+l) := by
    ext t
    exact ⟨fun ht => ⟨⟨ht.1, ht.2.trans hhi⟩, ht.2⟩, fun ht => ⟨ht.1.1, ht.2⟩⟩
  rw [hW]
  exact (Finset.sum_le_sum (fun i _ =>
    stripe_replacement_envelope_prefix_le hb hclose hD hE (1/2-2*a) _ (row i))).trans hr

#print axioms stripe_replacement_envelope_prefix_le
#print axioms eventual_stripe_replacement_budget

end
end GW.LEANFULLB
