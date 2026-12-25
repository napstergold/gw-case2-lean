import GW.LEANFULLB.StripeCoercivity
import GW.LEANFULLB.StripeOracleScales
import GW.LEANFULLB.StripeReplacementEnvelope
import GW.BT3L_GAUSS.Gaussian

/-! The fitting event controls every partner used by the retained scores. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG1 (fits visitPair visitPair_embedding)
open LEANG3 (Except)
open LEANH4 (LabeledObservation labeledObservationLaw labeledSample_forget stripeSchedule)
open LEANCEX (explicitStripe localBump remoteBump stripeWeight)
open LEANCEX2 (stripeDensity)
open private stripeDensity_measurable local_support remote_support from GW.LEANCEX2.Design
open private explicit_stripe_density_ae from GW.LEANFULLB.StripeOraclePopulation
open private stripe_coarse_div_cutoff stripe_radius_eq from GW.LEANFULLB.StripeOracleScales
open private tendsto_log_power_div_sample_power from GW.LEANFULLB.StripeScales
open private visitPair_range_triangle from GW.LEANH4.StripeSampling

/-- The stripe construction puts the right visit within cubic distance of
the right endpoint. Its entire support lies above seven eighths. -/
theorem stripe_remote_distance {p : ℝ × ℝ} (hp : stripeDensity p ≠ 0) :
    1-p.2 ≤ |p.1-1/2|^3 ∧ 7/8 ≤ p.2 := by
  let d := |p.1-1/2|
  let v := (1-p.2)/d^3
  change (d^(-(9/10) : ℝ)*localBump p.1*(remoteBump.normed volume v/d^3)) /
    (∫ t, stripeWeight localBump t) ≠ 0 at hp
  have hd : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm fun hz => hp (by simp [hz]))
  have h₁ : localBump p.1 ≠ 0 := fun hz => hp (by rw [hz, mul_zero, zero_mul, zero_div])
  have h₂ : remoteBump.normed volume v ≠ 0 :=
    fun hz => hp (by rw [hz, zero_div, mul_zero, zero_div])
  have hv : v ≤ 1 := by linarith [(abs_lt.mp (remote_support h₂)).2]
  have he : v*d^3 = 1-p.2 := div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')
  have hcut : d^3 ≤ (1/8 : ℝ)^3 :=
    pow_le_pow_left₀ hd.le (local_support h₁).le 3
  have hdist : 1-p.2 ≤ d^3 := by
    simpa only [one_mul, he] using mul_le_mul_of_nonneg_right hv (pow_nonneg hd.le 3)
  exact ⟨hdist, by linarith⟩

/-- The geometric support survives the observed marks. -/
theorem stripe_labeled_remote_distance_ae :
    ∀ᵐ o : LabeledObservation ∂labeledObservationLaw,
      o.1 = true → 1-(visitPair o.2.1).2 ≤ |(visitPair o.2.1).1-1/2|^3 ∧
        7/8 ≤ (visitPair o.2.1).2 := by
  let S : Set (ℝ × ℝ) := stripeDensity ⁻¹' {0}
  let T : Set LabeledObservation := {o | o.1 = true ∧ visitPair o.2.1 ∈ S}
  have hS : MeasurableSet S := stripeDensity_measurable (measurableSet_singleton 0)
  have hT : MeasurableSet T :=
    (measurable_fst (measurableSet_singleton true)).inter
      ((visitPair_embedding.measurable.comp (measurable_fst.comp measurable_snd)) hS)
  have hnull : labeledObservationLaw T = 0 := by
    rw [← lintegral_indicator_one hT]
    let q (k : Bool) (p : ℝ × ℝ) (_ : Fin 3) : ℝ≥0∞ :=
      if k = true then S.indicator (fun _ => 1) p else 0
    have hq (k : Bool) (i : Fin 3) : Measurable (fun p => q k p i) := by
      cases k
      · exact measurable_const
      · exact measurable_const.indicator hS
    change (∫⁻ o, T.indicator (fun _ => (1 : ℝ≥0∞)) o ∂labeledObservationLaw) = 0
    rw [stripe_labeled_pair_lintegral (measurable_const.indicator hT) hq (by
      intro k v i
      by_cases hk : k = true <;> by_cases hs : visitPair v ∈ S <;> simp [T, q, hk, hs, indicator_apply])]
    have hzero : (∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i) * q true p i
        ∂explicitStripe) = 0 := by
      rw [← lintegral_zero]
      apply lintegral_congr_ae
      filter_upwards [explicit_stripe_density_ae] with p hp
      simp [q, S, hp]
    rw [hzero]
    simp [q]
  have hae : ∀ᵐ o ∂labeledObservationLaw, o ∉ T := by
    rwa [ae_iff, show {o | ¬ o ∉ T} = T by simp]
  filter_upwards [hae] with o ho hk
  exact stripe_remote_distance (fun hp => ho ⟨hk, hp⟩)

private theorem stripe_replacement_scale_geometry {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let D := (n : ℝ)^(-(1/5) : ℝ)
      let E := (n : ℝ)^(-(1/2) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      0 ≤ a ∧ a ≤ 3*D ∧ D ≤ b/8 ∧ E ≤ 1/8 := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsmall := (tendsto_log_power_div_sample_power (-(1/3))
    (by norm_num : (0:ℝ) < 2/15)).const_mul (z/2)
  rw [mul_zero] at hsmall
  have haD : Tendsto (fun n : ℕ => ((z/2)*(logScale n)⁻¹)/(n : ℝ)^(-(1/5) : ℝ))
      atTop (𝓝 0) := by
    apply hsmall.congr'
    filter_upwards [hN.eventually_gt_atTop 1] with n hn
    rw [stripe_radius_eq hn, mul_div_assoc, mul_comm ((n : ℝ)^(-(1/3) : ℝ)),
      mul_div_assoc, ← Real.rpow_sub (zero_lt_one.trans hn),
      div_eq_mul_inv (Real.log n ^ (-(1/3) : ℝ)) ((n : ℝ)^(2/15 : ℝ)),
      ← Real.rpow_neg (zero_lt_one.trans hn).le (2/15 : ℝ)]
    norm_num
  filter_upwards [hN.eventually_gt_atTop 1, eventual_stripe_oracle_geometry hz, haD.eventually_le_const (by norm_num : (0:ℝ)<3),
    stripe_coarse_div_cutoff.eventually_le_const (by norm_num : (0:ℝ)<1/8),
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp hN).eventually_le_const
      (by norm_num : (0:ℝ)<1/8)] with n hnat hn ha hD hE
  obtain ⟨ha₀, _, hb, _, _⟩ := hn
  exact ⟨ha₀.le, (div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hnat) _)).mp ha,
    (by have h := (div_le_iff₀ hb).mp hD; linarith), hE⟩

/-- On the original fitting event the deterministic envelope holds for
every row, every eligible prefix, and every maximizing interpolation. -/
theorem eventual_stripe_fitted_score_envelope {z : ℝ} (hz : 0 < z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let D := (n : ℝ)^(-(1/5) : ℝ)
      let E := (n : ℝ)^(-(1/2) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      Except (Measure.pi (fun _ : Fin n => labeledObservationLaw)) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits (fun i => (row i).2), ∀ l ∈ Icc a (a+3*D), ∀ i : Fin n,
          let W := Ioc (1/2-a) (1/2-a+l)
          let x := 1/2-2*a
          |stripeFittedScore W b x F (row i) - stripeLabeledOracleScore W b x (row i)| ≤
            stripeReplacementEnvelope W b x D E (row i)) := by
  filter_upwards [eventual_stripe_fitting_event hε, eventual_stripe_oracle_geometry hz,
    stripe_replacement_scale_geometry hz] with n hfit hgeo hscale
  dsimp only at hgeo hscale ⊢
  let P := Measure.pi (fun _ : Fin n => labeledObservationLaw)
  let a := (z/2)*(logScale n)⁻¹
  let D := (n : ℝ)^(-(1/5) : ℝ)
  let E := (n : ℝ)^(-(1/2) : ℝ)
  let b := (n : ℝ)^(-(19/100) : ℝ)
  let forget := fun row : Fin n → LabeledObservation => fun i => (row i).2
  have hm : Measurable forget :=
    measurable_pi_lambda _ (fun i => measurable_snd.comp (measurable_pi_apply i))
  obtain ⟨bad, hbad, hgood, hprob⟩ := hfit
  have hcoord (i : Fin n) : ∀ᵐ row ∂P, (row i).1 = true →
      1-(visitPair (row i).2.1).2 ≤ |(visitPair (row i).2.1).1-1/2|^3 ∧
      7/8 ≤ (visitPair (row i).2.1).2 := by
    have hmap : P.map (fun row => row i) = labeledObservationLaw := BT3L_GAUSS.map_eval_pi _ i
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
      (hmap.symm ▸ stripe_labeled_remote_distance_ae)
  have hsupp := ae_all_iff.mpr hcoord
  have hnull : Except P 0 (fun row => ∀ i : Fin n, (row i).1 = true →
      1-(visitPair (row i).2.1).2 ≤ |(visitPair (row i).2.1).1-1/2|^3 ∧
      7/8 ≤ (visitPair (row i).2.1).2) := Except.of_outer (le_of_eq (ae_iff.mp hsupp))
  have hfit' : Except P (ENNReal.ofReal ε) (fun row =>
      ∀ F ∈ fits (forget row),
        (∀ t ∈ Ioo (0 : ℝ) 1, |F t-t| ≤ D) ∧
        ∀ u ∈ Ioo (0 : ℝ) 1, 1-64*D^3 ≤ u → |F u-u| ≤ E) := by
    refine ⟨forget ⁻¹' bad, hm hbad, fun row hr => hgood _ hr, ?_⟩
    rw [← Measure.map_apply hm hbad, labeledSample_forget n]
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
      |(t+(1/2-2*a))/2-t| ≤ b/4 ∧ (t+(1/2-2*a))/2 ≤ 5/8 := by
    intro t ht
    have hlo : 1/2-a < t := ht.1
    have hhi : t ≤ 1/2-a+l := ht.2
    have he : 0 ≤ (t-(1/2-2*a))/2 := by linarith
    refine ⟨?_, by linarith⟩
    rw [abs_sub_comm, show t-(t+(1/2-2*a))/2 = (t-(1/2-2*a))/2 by ring,
      abs_of_nonneg he]
    exact (hnear t ht).2
  refine stripe_fitted_score_error hb (by positivity) (by positivity) hD hE
    (fun t ht => (hnear t ht).1) hW hF₁ (row i) ?_
  let p := visitPair (row i).2.1
  intro hk ht
  have hlo : 1/2-a < p.1 := ht.1
  have hhi : p.1 ≤ 1/2-a+l := ht.2
  have hll : l ≤ a+3*D := hl.2
  have hdist : |p.1-1/2| ≤ 3*D := abs_le.mpr ⟨by linarith, by linarith⟩
  have hp : 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 := by
    have h : p ∈ range visitPair := ⟨(row i).2.1, rfl⟩
    rwa [visitPair_range_triangle] at h
  obtain ⟨hstrip, hremote⟩ := hr.2 i hk
  have hD₀ : 0 ≤ D := by positivity
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hdist 3
  have hband : 1-64*D^3 ≤ p.2 := by nlinarith only [hstrip, hpow, pow_nonneg hD₀ 3]
  exact ⟨hremote, hF₂ p.2 ⟨hp.1.trans hp.2.1, hp.2.2⟩ hband⟩

#print axioms stripe_remote_distance
#print axioms stripe_labeled_remote_distance_ae
#print axioms eventual_stripe_fitted_score_envelope

end GW.LEANFULLB
