import GW.LEANFULLB.StripeRowwise
import GW.LEANFULLB.StripeDamping
import GW.LEANFULLB.StripePenalizedDrift
import GW.LEANH4.Reflection

/-! The one-sided estimate in the original stripe orientation. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG1 (fits visitPair visitPair_embedding sampleLaw)
open LEANG3 (Except)
open LEANH1 (fit_log_superlevel)
open LEANH4 (LabeledObservation labeledObservationLaw labeledSample_forget stripeSchedule lowerFailure)
open LEANCEX (explicitStripe stripeWeight localBump)
open LEANCEX2 (triangleMeasure stripe_normalizer_pos stripe_atomless_marginals)
open private atomless_marginals_of_ac from GW.LEANCEX2.Design
open private coordinate_fibers_null from GW.LEANFULLB.StripeOracleCoordinate
open private stripe_replacement_scale_geometry from GW.LEANFULLB.StripeReplacementFitting
open private lowerFailure_measurable from GW.LEANH4.Reflection

/-- Both visits avoid each deterministic boundary under the marked mixture. -/
theorem stripe_labeled_visits_avoid_ae (a : ℝ) :
    ∀ᵐ o : LabeledObservation ∂labeledObservationLaw,
      (visitPair o.2.1).1 ≠ a ∧ (visitPair o.2.1).2 ≠ a := by
  classical
  let S : Set (ℝ × ℝ) := Prod.fst ⁻¹' {a} ∪ Prod.snd ⁻¹' {a}
  let f (o : LabeledObservation) := visitPair o.2.1
  have hf : Measurable f := visitPair_embedding.measurable.comp (measurable_fst.comp measurable_snd)
  have hS : MeasurableSet S := (measurable_fst (measurableSet_singleton a)).union
    (measurable_snd (measurableSet_singleton a))
  have hnull : labeledObservationLaw (f ⁻¹' S) = 0 := by
    rw [← lintegral_indicator_one (hf hS)]
    let q (_ : Bool) (p : ℝ × ℝ) (_ : Fin 3) := S.indicator (fun _ => (1 : ℝ≥0∞)) p
    have hq : ∀ k i, Measurable (fun p => q k p i) := fun _ _ => measurable_const.indicator hS
    change (∫⁻ o, (f ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) o ∂labeledObservationLaw) = 0
    rw [stripe_labeled_pair_lintegral (measurable_const.indicator (hf hS)) hq (by
      intro k v i
      simp only [q, f, indicator_apply, mem_preimage])]
    have hzero (μ : Measure (ℝ × ℝ)) (hm : NoAtoms (μ.map Prod.fst) ∧ NoAtoms (μ.map Prod.snd))
        (k : Bool) :
        (∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i) * q k p i ∂μ) = 0 := by
      rw [← lintegral_zero]
      apply lintegral_congr_ae
      filter_upwards [coordinate_fibers_null hm a] with p hp
      simp [q, S, indicator_apply, hp.1, hp.2]
    rw [hzero triangleMeasure (atomless_marginals_of_ac Measure.restrict_le_self.absolutelyContinuous) false,
      hzero explicitStripe stripe_atomless_marginals true, add_zero, mul_zero]
  rw [ae_iff]
  simpa only [S, f, not_and_or, not_not, mem_preimage, mem_union, mem_singleton_iff,
    setOf_mem_eq] using hnull

/-- The geometry needed by the finite switch holds simultaneously for all rows. -/
theorem stripe_forward_sample_geometry {n : ℕ} (a : ℝ) :
    Except (Measure.pi (fun _ : Fin n => labeledObservationLaw)) 0 (fun row =>
      ∀ i, (visitPair (row i).2.1).1 ≠ a ∧ (visitPair (row i).2.1).2 ≠ a ∧
        ((row i).1 = true → 7/8 ≤ (visitPair (row i).2.1).2)) := by
  let P := Measure.pi (fun _ : Fin n => labeledObservationLaw)
  have hrow : ∀ᵐ o : LabeledObservation ∂labeledObservationLaw,
      (visitPair o.2.1).1 ≠ a ∧ (visitPair o.2.1).2 ≠ a ∧
        (o.1 = true → 7/8 ≤ (visitPair o.2.1).2) := by
    filter_upwards [stripe_labeled_visits_avoid_ae a, stripe_labeled_remote_distance_ae] with o ho hr
    exact ⟨ho.1, ho.2, fun hk => (hr hk).2⟩
  have hsample := ae_all_iff.mpr (fun i : Fin n =>
    ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((BT3L_GAUSS.map_eval_pi (fun _ : Fin n => labeledObservationLaw) i).symm ▸ hrow))
  exact Except.of_outer (le_of_eq (ae_iff.mp hsample))

/-- For every fixed tolerance, the forward comparison gives a measurable
exception of that size for all maximizing interpolations at the midpoint. -/
theorem eventual_stripe_forward_crossing {z ε : ℝ} (hz : 0 < z) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Except (Measure.pi (fun _ : Fin n => labeledObservationLaw)) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits (fun i => (row i).2), 1/2-z*(logScale n)⁻¹ < F (1/2)) := by
  let m := ∫ t, stripeWeight localBump t
  have hm : 0 < m := stripe_normalizer_pos
  have hε' := half_pos hε
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hk : 0 < 1/(768*m) := by positivity
  filter_upwards [eventual_stripe_penalized_empirical_drift hz hε',
    eventual_stripe_fitting_event hε', eventual_stripe_oracle_geometry hz,
    stripe_replacement_scale_geometry hz, eventual_stripe_damping_budget hz hk
      (by norm_num : (0 : ℝ) ≤ 64), eventual_stripe_damping_envelopes hz,
    hN.eventually_gt_atTop 2, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1]
    with n hdrift hfit hgeo hscale hbudget henv hn hL
  let N : ℝ := n
  let L := Real.log N
  let r := (logScale n)⁻¹
  let a := (z/2)*r
  let D := N^(-(1/5) : ℝ)
  let b := N^(-(19/100) : ℝ)
  let ρ := r/L^2
  let η := Real.exp (-D/ρ)
  let x := (1/2 : ℝ)-2*a
  let tL := (1/2 : ℝ)-a
  let tR := (1/2 : ℝ)+3*D
  let M := N*a*a^(1/10 : ℝ)/(192*m)
  let e := 64*(ρ*(1+b⁻¹^2)*Real.exp (-(a/2)/ρ))
  let forget := fun row : Fin n → LabeledObservation => fun i => (row i).2
  let P := Measure.pi (fun _ : Fin n => labeledObservationLaw)
  have hfor : Measurable forget :=
    measurable_pi_lambda _ (fun i => measurable_snd.comp (measurable_pi_apply i))
  obtain ⟨bad, hbad, hgood, hprob⟩ := hfit
  have hfit' : Except P (ENNReal.ofReal (ε/2)) (fun row =>
      ∀ F ∈ fits (forget row), ∀ t ∈ Ioo (0 : ℝ) 1, |F t-t| ≤ D) := by
    refine ⟨forget ⁻¹' bad, hfor hbad, fun row hr F hF => (hgood _ hr F hF).1, ?_⟩
    rw [← Measure.map_apply hfor hbad, labeledSample_forget n]
    exact hprob
  change 2 < N at hn
  change 1 ≤ L at hL
  have hN₀ : 0 < N := by linarith
  have hL₀ : 0 < L := by linarith
  have hNL : 1 ≤ N*L := calc
    1 ≤ N := by linarith
    _ ≤ N*L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hN₀.le
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hN₀ hL₀) _)
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hNL (by norm_num))
  have hρ : 0 < ρ := div_pos hr (sq_pos_of_pos hL₀)
  have hρ₁ : ρ ≤ 1 := (div_le_iff₀ (sq_pos_of_pos hL₀)).mpr
    (by nlinarith only [hr₁, hL, sq_nonneg (L-1)])
  have hD : 0 < D := Real.rpow_pos_of_pos hN₀ _
  have hηhalf : η ≤ 1/2 := by
    have hsmall : N*η/ρ ≤ 1/N := henv.2
    have hnum := (div_le_iff₀ hρ).mp hsmall
    have h₁ : N*η ≤ 1/N := hnum.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hρ₁ (by positivity : 0 ≤ 1/N))
    have h₂ : 1/N ≤ 1 := (div_le_iff₀ hN₀).mpr (by linarith)
    exact (le_of_mul_le_mul_left
      (h₁.trans (h₂.trans (by linarith : (1 : ℝ) ≤ N*(1/2)))) hN₀)
  obtain ⟨ha, ha₁, hb, _, hgeo⟩ := hgeo
  change 0 < a at ha
  change a ≤ 1/16 at ha₁
  have hfull : a+3*D ∈ Icc a (a+3*D) := ⟨by linarith, le_rfl⟩
  obtain ⟨hsmallD, hlocal⟩ := hgeo (a+3*D) hfull
  change a + 3*D - a ≤ 1/16 at hsmallD
  have hD₁ : 3*D ≤ 1/16 := by linarith
  have hlocal' (t : ℝ) (ht : t ∈ Ioc tL tR) :
      |t-1/2| ≤ b/4 ∧ (t-x)/2 ≤ b/4 := by
    exact hlocal t ⟨ht.1, by
      have h := ht.2
      change t ≤ 1/2+3*D at h
      change t ≤ 1/2-a+(a+3*D)
      linarith⟩
  have hlower : (0 : ℝ) < tL := by dsimp only [tL]; linarith
  have hupper : tR < 1 := by dsimp only [tR]; linarith
  have hgmargin : N*e+N*η/ρ < (1-η)*M := by
    have hM : 0 < M := by dsimp only [M]; positivity
    have heq : a/2 = (z/4)*r := by dsimp only [a]; ring
    have hcost : N*e+N*η/ρ ≤ M/4 := by
      calc
        _ = 64*(N*ρ*(1+b⁻¹^2)*Real.exp (-((z/4)*r)/ρ))+N*η/ρ := by
          dsimp only [e]
          rw [heq]
          ring
        _ ≤ (1/(768*m))*(N*a*a^(1/10 : ℝ)) := hbudget
        _ = M/4 := by dsimp only [M]; ring
    exact hcost.trans_lt ((show M/4 < (1/2)*M by linarith).trans_le
      (mul_le_mul_of_nonneg_right (by linarith) hM.le))
  refine ((hdrift.union hfit').union (stripe_forward_sample_geometry tL)).mono ?_ ?_
  · rw [add_zero, ← ENNReal.ofReal_add hε'.le hε'.le, add_halves]
  intro row ⟨⟨hdrift, hfit⟩, hsupp⟩ F hF
  have hfitF := hfit F hF
  have hcoarse : |F tR-tR| ≤ D := hfitF _ ⟨by dsimp only [tR]; linarith, hupper⟩
  obtain ⟨hη, hη₁, hstop, hstopR⟩ := stripe_damping_right_cutoff ha.le hD hρ
    (hD₁.trans (by norm_num)) hcoarse
  change 0 < η at hη
  change η < 1 at hη₁
  change LeanHalv.psi x ρ η 1 = 0 at hstop
  change LeanHalv.psi x ρ η (F tR) = 0 at hstopR
  have hpref : ∀ u ∈ Icc (1/2 : ℝ) tR, M ≤
      (∑ i, stripeFittedScore (Ioc tL u) b x F (row i)) -
      stripeDiscardedCount (Ioc tL u) b row/ρ := by
    intro u hu
    have hlt : u-tL ∈ Icc a (a+3*D) := by
      obtain ⟨hl, hr⟩ := hu
      change _ ≤ _ ∧ _ ≤ _
      change u ≤ 1/2+3*D at hr
      dsimp only [tL]
      constructor <;> linarith
    have hu' : 1/2-a+(u-tL) = u := by dsimp only [tL]; ring
    have hbnd := hdrift F hF (u-tL) hlt
    change N*(u-tL)*(u-tL)^(1/10 : ℝ)/(192*m) ≤
      (∑ i, stripeFittedScore (Ioc tL (1/2-a+(u-tL))) b x F (row i)) -
      stripeDiscardedCount (Ioc tL (1/2-a+(u-tL))) b row/ρ at hbnd
    rw [hu'] at hbnd
    refine le_trans ?_ hbnd
    dsimp only [M]
    have hlen := hlt.1
    have hlen₀ := ha.le.trans hlen
    gcongr
  have htrial (t : ℝ) (ht : t ∈ Ioc tL tR) :
      let w := (t+x)/2
      abs (w-t) ≤ b/4 ∧ w ∈ Icc (1/4) (5/8) ∧ a/2 ≤ w-x := by
    have hlo : 1/2-a < t := ht.1
    have hhi : t ≤ 1/2+3*D := ht.2
    dsimp only
    have hdiff : (t+x)/2-t = -(t-x)/2 := by ring
    have htx : 0 ≤ t-x := by dsimp only [x]; linarith
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · rw [hdiff, neg_div, abs_neg, abs_of_nonneg (div_nonneg htx (by norm_num))]
      exact (hlocal' t ht).2
    all_goals (dsimp only [x]; linarith)
  have hlocalF (t : ℝ) (ht : t ∈ Ioc tL tR) : F t ∈ Icc (1/4) (5/8) := by
    have hB := abs_le.mp (hfitF t ⟨hlower.trans ht.1, ht.2.trans_lt hupper⟩)
    have hlo : 1/2-a < t := ht.1
    have hhi : t ≤ 1/2+3*D := ht.2
    exact ⟨by linarith [hB.1], by linarith [hB.2]⟩
  have hcross := stripe_strict_crossing_of_rowwise_scores (x := x)
    (show (1/2 : ℝ) ≤ tR by dsimp only [tR]; linarith) hb
    (fun t ht => (hlocal' t ht).1) hρ hη.le hη₁.le hstop hF hpref hgmargin (by
      intro i
      obtain ⟨ha₁, ha₂, hs⟩ := hsupp i
      apply stripe_labeled_rowwise_score hb hρ hη.le (half_pos ha) hF.1.1 hstopR
        (fun t ht => (hlocal' t ht).1) htrial hfitF hlocalF hscale.2.2.1 (row i) ha₁ ha₂
      · intro hk
        let u := (visitPair (row i).2.1).2
        have hu : u ∈ Ioo (0 : ℝ) 1 := (row i).2.1.property.2 1
        have hfar : 7/8 ≤ u := hs hk
        have hf := (abs_le.mp (hfitF u hu)).1
        exact ⟨by change 1/2+3*D < u; linarith, by linarith⟩
      · exact ((fit_log_superlevel hF).1 i).2)
  have hx : x = 1/2-z*r := by dsimp only [x, a]; ring
  rwa [hx] at hcross

/-- The lower failure probability tends to zero under the original ordered
sample law, with the ordinary maximizing fibre. -/
theorem stripe_forward_lower_failure {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n => sampleLaw stripeSchedule id n (lowerFailure n (1/2-z/logScale n)))
      atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hεr : 0 < (min ε 1).toReal := ENNReal.toReal_pos (ne_of_gt (lt_min hε zero_lt_one))
    (ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top))
  filter_upwards [eventual_stripe_forward_crossing hz hεr] with n hn
  let forget := fun row : Fin n → LabeledObservation => fun i => (row i).2
  let P := Measure.pi (fun _ : Fin n => labeledObservationLaw)
  have hf : Measurable forget :=
    measurable_pi_lambda _ (fun i => measurable_snd.comp (measurable_pi_apply i))
  obtain ⟨B, _, hB, hprob⟩ := hn
  rw [← labeledSample_forget n, Measure.map_apply hf (lowerFailure_measurable _ _)]
  refine (measure_mono (t := B) ?_).trans (hprob.trans ?_)
  · rintro row ⟨F, hF, herr⟩
    exact Classical.byContradiction (fun hbad =>
      (not_le_of_gt (hB row hbad F hF)) (by simpa only [div_eq_mul_inv] using herr))
  · rw [ENNReal.ofReal_toReal (ne_of_lt ((min_le_right ε 1).trans_lt ENNReal.one_lt_top))]
    exact min_le_left _ _

#print axioms stripe_labeled_visits_avoid_ae
#print axioms stripe_forward_sample_geometry
#print axioms eventual_stripe_forward_crossing
#print axioms stripe_forward_lower_failure

end GW.LEANFULLB
