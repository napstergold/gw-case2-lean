import GW.LEANFULLB.StripeReflectedReplacement

/-! Fitted drift on all reflected prefixes. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG1 (fits visitPair)
open LEANG3 (Except)
open LEANH4 (LabeledObservation)
open LEANCEX (stripeWeight localBump)
open LEANCEX2 (stripe_normalizer_pos)
open private stripe_replacement_scale_geometry from GW.LEANFULLB.StripeReplacementFitting
open private stripe_oracle_trial_levels from GW.LEANFULLB.StripeOraclePopulation
open private stripe_replacement_mean_small from GW.LEANFULLB.StripeReplacementBudget
open private stripe_replacement_threshold_slack from GW.LEANFULLB.StripeFittedDrift

theorem stripe_markov_row_sum {μ : Measure LabeledObservation} [IsProbabilityMeasure μ] {f : LabeledObservation → ℝ} (hf : Measurable f)
    (h₀ : ∀ o, 0 ≤ f o) {n : ℕ} {B t : ℝ} (ht : 0 < t)
    (hμ : (∫⁻ o, ENNReal.ofReal (f o) ∂μ) ≤ ENNReal.ofReal B) :
    (Measure.pi (fun _ : Fin n => μ))
      {row | t ≤ ∑ i, f (row i)} ≤ ENNReal.ofReal ((n : ℝ)*B/t) := by
  let P := Measure.pi (fun _ : Fin n => μ)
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
          show P.map (fun row => row i) = μ from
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

private theorem stripe_reflected_replacement_full_mean {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let D := (n : ℝ)^(-(1/5) : ℝ)
      let E := (n : ℝ)^(-(1/2) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      (∫⁻ o, ENNReal.ofReal (stripeReflectedReplacementEnvelope
          (Ioc (1/2-a) (1/2+3*D)) b (1/2-2*a) D E o) ∂stripeReflectedLabeledLaw) ≤
        ENNReal.ofReal (576*D^2*Real.log n +
          (2560/(∫ t, stripeWeight localBump t))*E) := by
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
  have hbound := stripe_reflected_replacement_lintegral ha.le hl.1 ha₀ hlen hb hb₁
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
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 128*E),
    ← ENNReal.ofReal_add (show 0 ≤ 2*D*(l*(32+8*Real.log (1/(b/2)))) by
      rw [hlog]; positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hbase : 2*D*(l*(32+8*Real.log (1/(b/2)))) ≤ 576*D^2*Real.log n := by
    calc
      _ ≤ 2*D*((6*D)*(48*Real.log n)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hlenD hterm (by rw [hlog]; positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have hstripe : 128*E*(20*l^(1/10 : ℝ)/m) ≤ (2560/m)*E := by
    calc
      _ ≤ 128*E*(20*1/m) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hm.le) (by positivity)
      _ = _ := by ring
  exact add_le_add hbase hstripe

/-- The two replacement costs over every prefix are bounded by
`n^(5/8)` with probability tending to one. -/
theorem eventual_stripe_reflected_replacement_budget {z : ℝ} (hz : 0 < z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let D := (n : ℝ)^(-(1/5) : ℝ)
      let E := (n : ℝ)^(-(1/2) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      Except (Measure.pi (fun _ : Fin n => stripeReflectedLabeledLaw)) (ENNReal.ofReal ε) (fun row =>
        ∀ l ∈ Icc a (a+3*D),
          ∑ i, stripeReflectedReplacementEnvelope (Ioc (1/2-a) (1/2-a+l))
            b (1/2-2*a) D E (row i) ≤ (n : ℝ)^(5/8 : ℝ)) := by
  let C := 2560/(∫ t, stripeWeight localBump t)
  filter_upwards [stripe_reflected_replacement_full_mean hz, eventual_stripe_oracle_geometry hz,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
    (stripe_replacement_mean_small C).eventually_le_const hε] with n hmean hgeo hn hsmall
  dsimp only
  let a := (z/2)*(logScale n)⁻¹
  let D := (n : ℝ)^(-(1/5) : ℝ)
  let E := (n : ℝ)^(-(1/2) : ℝ)
  let b := (n : ℝ)^(-(19/100) : ℝ)
  let W := Ioc (1/2-a) (1/2+3*D)
  let f := stripeReflectedReplacementEnvelope W b (1/2-2*a) D E
  let P := Measure.pi (fun _ : Fin n => stripeReflectedLabeledLaw)
  obtain ⟨_, _, hb, _, hgeo⟩ := hgeo
  have hl : a+3*D ∈ Icc a (a+3*D) := ⟨le_add_of_nonneg_right (by positivity), le_rfl⟩
  have hclose (t : ℝ) (ht : t ∈ W) : |t-1/2| ≤ b/4 := by
    have hhi : (1/2:ℝ)+3*D = 1/2-a+(a+3*D) := by ring
    exact ((hgeo _ hl).2 t ⟨ht.1, hhi ▸ ht.2⟩).1
  have hD : 0 ≤ D := by positivity
  have hE : 0 ≤ E := by positivity
  have hm := stripe_markov_row_sum (n := n)
    (measurable_stripeReflectedReplacementEnvelope measurableSet_Ioc b (1/2-2*a) D E)
    (stripe_reflected_replacement_envelope_nonneg hD hE W b (1/2-2*a))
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
    stripe_reflected_replacement_prefix_le hb hclose hD hE (1/2-2*a) _ (row i))).trans hr

theorem eventual_stripe_reflected_fitted_score_envelope {z : ℝ} (hz : 0 < z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let D := (n : ℝ)^(-(1/5) : ℝ)
      let E := (n : ℝ)^(-(1/2) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      Except (Measure.pi (fun _ : Fin n => stripeReflectedLabeledLaw)) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits (fun i => (row i).2), ∀ l ∈ Icc a (a+3*D), ∀ i : Fin n,
          let W := Ioc (1/2-a) (1/2-a+l)
          let x := 1/2-2*a
          |stripeReflectedFittedScore W b x F (row i) - stripeReflectedOracleScore W b x (row i)| ≤
            stripeReflectedReplacementEnvelope W b x D E (row i)) := by
  filter_upwards [eventual_stripe_reflected_fitting_event hε, eventual_stripe_oracle_geometry hz,
    stripe_replacement_scale_geometry hz] with n hfit hgeo hscale
  dsimp only at hgeo hscale ⊢
  let P := Measure.pi (fun _ : Fin n => stripeReflectedLabeledLaw)
  let a := (z/2)*(logScale n)⁻¹
  let D := (n : ℝ)^(-(1/5) : ℝ)
  let E := (n : ℝ)^(-(1/2) : ℝ)
  let b := (n : ℝ)^(-(19/100) : ℝ)
  let forget := fun row : Fin n → LabeledObservation => fun i => (row i).2
  have hm : Measurable forget :=
    measurable_pi_lambda _ (fun i => measurable_snd.comp (measurable_pi_apply i))
  obtain ⟨bad, hbad, hgood, hprob⟩ := hfit
  have hcoord (i : Fin n) : ∀ᵐ row ∂P, (row i).1 = true →
      (visitPair (row i).2.1).1 ≤ |(visitPair (row i).2.1).2-1/2|^3 ∧
      (visitPair (row i).2.1).1 ≤ 1/8 := by
    have hmap : P.map (fun row => row i) = stripeReflectedLabeledLaw := BT3L_GAUSS.map_eval_pi _ i
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
      (hmap.symm ▸ stripe_reflected_remote_distance_ae)
  have hsupp := ae_all_iff.mpr hcoord
  have hnull : Except P 0 (fun row => ∀ i : Fin n, (row i).1 = true →
      (visitPair (row i).2.1).1 ≤ |(visitPair (row i).2.1).2-1/2|^3 ∧
      (visitPair (row i).2.1).1 ≤ 1/8) := Except.of_outer (le_of_eq (ae_iff.mp hsupp))
  have hfit' : Except P (ENNReal.ofReal ε) (fun row =>
      ∀ F ∈ fits (forget row),
        (∀ t ∈ Ioo (0 : ℝ) 1, |F t-t| ≤ D) ∧
        ∀ u ∈ Ioo (0 : ℝ) 1, u ≤ 64*D^3 → |F u-u| ≤ E) := by
    refine ⟨forget ⁻¹' bad, hm hbad, fun row hr => hgood _ hr, ?_⟩
    rw [← Measure.map_apply hm hbad, stripe_reflected_labeled_forget n]
    exact hprob
  refine (hfit'.union hnull).mono (by rw [add_zero]) ?_
  intro row hr F hF l hl i
  obtain ⟨hF₁, hF₂⟩ := hr.1 F hF
  obtain ⟨ha, ha₀, hb, _, hgeo⟩ := hgeo
  obtain ⟨_, haD, hD, hE⟩ := hscale
  obtain ⟨hlen, hnear⟩ := hgeo l hl
  change 0 < a at ha
  change a ≤ 1/16 at ha₀
  change a ≤ 3*D at haD
  change l-a ≤ 1/16 at hlen
  have hW : ∀ t ∈ Ioc (1/2-a) (1/2-a+l),
      |(t+(1/2-2*a))/2-t| ≤ b/4 ∧ (t+(1/2-2*a))/2 ∈ Icc (3/8) (5/8) := by
    intro t ht
    have hlo : 1/2-a < t := ht.1
    have hhi : t ≤ 1/2-a+l := ht.2
    have he : 0 ≤ (t-(1/2-2*a))/2 := by linarith
    refine ⟨?_, ⟨by linarith, by linarith⟩⟩
    rw [abs_sub_comm, show t-(t+(1/2-2*a))/2 = (t-(1/2-2*a))/2 by ring,
      abs_of_nonneg he]
    exact (hnear t ht).2
  refine stripe_reflected_fitted_score_error hb (by positivity) (by positivity) hD hE
    (fun t ht => (hnear t ht).1) hW hF₁ (row i) ?_
  let p := visitPair (row i).2.1
  intro hk ht
  have hlo : 1/2-a < p.2 := ht.1
  have hhi : p.2 ≤ 1/2-a+l := ht.2
  have hll : l ≤ a+3*D := hl.2
  have hdist : |p.2-1/2| ≤ 3*D := abs_le.mpr ⟨by linarith, by linarith⟩
  have hp : p.1 ∈ Ioo (0 : ℝ) 1 := (row i).2.1.property.2 0
  obtain ⟨hstrip, hremote⟩ := hr.2 i hk
  have hD₀ : 0 ≤ D := by positivity
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hdist 3
  have hband : p.1 ≤ 64*D^3 := by nlinarith only [hstrip, hpow, pow_nonneg hD₀ 3]
  exact ⟨hremote, hF₂ p.1 hp hband⟩

theorem eventual_stripe_reflected_fitted_empirical_drift {z : ℝ} (hz : 0 < z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let D := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      Except (Measure.pi (fun _ : Fin n => stripeReflectedLabeledLaw)) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits (fun i => (row i).2), ∀ l ∈ Icc a (a+3*D),
          (n : ℝ)*l*l^(1/10 : ℝ)/(96*(∫ t, stripeWeight localBump t)) ≤
            ∑ i, stripeReflectedFittedScore (Ioc (1/2-a) (1/2-a+l)) b (1/2-2*a) F (row i)) := by
  let m := ∫ t, stripeWeight localBump t
  have hm : 0 < m := stripe_normalizer_pos
  have hM : 0 < 1/(96*m) := by positivity
  have hε' : 0 < ε/3 := by positivity
  filter_upwards [eventual_stripe_reflected_empirical_oracle_drift hz (ε/3) hε',
    eventual_stripe_reflected_fitted_score_envelope hz hε', eventual_stripe_reflected_replacement_budget hz hε',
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
  let u := fun i => stripeReflectedOracleScore W b x (row i)
  let v := fun i => stripeReflectedFittedScore W b x F (row i)
  have hrow (i : Fin n) : u i-v i ≤
      stripeReflectedReplacementEnvelope W b x D (N^(-(1/2):ℝ)) (row i) := by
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

end GW.LEANFULLB
