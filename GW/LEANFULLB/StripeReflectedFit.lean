import GW.LEANFULLB.StripeForward
import GW.LEANFULLB.StripeSample

/-! Transport of the fitting event and the two-sided conclusion under reflection. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG1 (Sample fits sampleLaw visitPair visitPair_embedding)
open LEANG3 (Except)
open LEANCEX (explicitStripe)
open LEANCEX2 (triangleMeasure)
open LEANH4 (stripeSchedule reflectFit reflectObservation reflectSample reflect_mem_fits
  lowerFailure collapse_of_reflected_tails LabeledObservation labeledObservationLaw labeledSample_forget)
open private reflectSchedule measurable_reflectSample measurable_reflectObservation from GW.LEANH4.Reflection

private theorem stripe_reflect_observation_involutive :
    Function.Involutive reflectObservation := by
  rintro ⟨v,j⟩
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Fin.rev_rev j)
  simp [reflectObservation, reflectSchedule]

private theorem stripe_reflect_sample_involutive {n : ℕ} :
    Function.Involutive (@reflectSample n) :=
  fun s => funext fun i => stripe_reflect_observation_involutive (s i)

/-- Keep the mixture label and reflect both visits and the observed mark. -/
def stripeReflectLabeled (o : LabeledObservation) : LabeledObservation :=
  (o.1, reflectObservation o.2)

theorem measurable_stripeReflectLabeled : Measurable stripeReflectLabeled :=
  measurable_fst.prodMk (measurable_reflectObservation.comp measurable_snd)

/-- The observed row law in the reflected, still labeled experiment. -/
noncomputable def stripeReflectedLabeledLaw : Measure LabeledObservation :=
  labeledObservationLaw.map stripeReflectLabeled

noncomputable instance : IsProbabilityMeasure stripeReflectedLabeledLaw :=
  isProbabilityMeasure_map measurable_stripeReflectLabeled.aemeasurable

/-- Reflecting independent rows gives the independent reflected row law. -/
theorem stripe_reflect_labeled_product (n : ℕ) :
    (Measure.pi (fun _ : Fin n => labeledObservationLaw)).map
      (fun s i => stripeReflectLabeled (s i)) =
      Measure.pi (fun _ : Fin n => stripeReflectedLabeledLaw) :=
  (measurePreserving_pi _ _ (fun _ => ⟨measurable_stripeReflectLabeled, rfl⟩)).map_eq

/-- Forgetting the reflected labels gives exactly the law used by the
two-sided transport theorem. -/
theorem stripe_reflected_labeled_forget (n : ℕ) :
    (Measure.pi (fun _ : Fin n => stripeReflectedLabeledLaw)).map
      (fun s i => (s i).2) = (sampleLaw stripeSchedule id n).map reflectSample := by
  let forget : (Fin n → LabeledObservation) → Sample n := fun s i => (s i).2
  let R : (Fin n → LabeledObservation) → (Fin n → LabeledObservation) :=
    fun s i => stripeReflectLabeled (s i)
  have hf : Measurable forget :=
    measurable_pi_lambda _ (fun i => measurable_snd.comp (measurable_pi_apply i))
  have hR : Measurable R :=
    measurable_pi_lambda _ (fun i => measurable_stripeReflectLabeled.comp (measurable_pi_apply i))
  change (Measure.pi (fun _ : Fin n => stripeReflectedLabeledLaw)).map forget = _
  rw [← stripe_reflect_labeled_product n, Measure.map_map hf hR, ← labeledSample_forget n,
    Measure.map_map measurable_reflectSample hf]
  rfl

/-- The pair in the reflected record is the reflection of the two visits,
in their new order. -/
def stripeReflectPair (p : ℝ × ℝ) : ℝ × ℝ := (1-p.2,1-p.1)

theorem stripe_reflect_labeled_pair (o : LabeledObservation) :
    visitPair (stripeReflectLabeled o).2.1 = stripeReflectPair (visitPair o.2.1) := rfl

/-- Exact marked-pair integration for a reflected observable, expressed
against the already checked baseline and singular pair laws. -/
theorem stripe_reflected_labeled_pair_lintegral {g : LabeledObservation → ℝ≥0∞} (hg : Measurable g)
    {q : Bool → (ℝ × ℝ) → Fin 3 → ℝ≥0∞} (hq : ∀ k i, Measurable (fun p => q k p i))
    (he : ∀ k v i, g (k,v,i) = q k (visitPair v) i) :
    (∫⁻ o, g o ∂stripeReflectedLabeledLaw) =
      ENNReal.ofReal (2/3 : ℝ) * (
        (∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i) *
          q false (stripeReflectPair p) i.rev ∂triangleMeasure) +
        (∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i) *
          q true (stripeReflectPair p) i.rev ∂explicitStripe)) := by
  have hp : Measurable stripeReflectPair :=
    (measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst)
  rw [stripeReflectedLabeledLaw, lintegral_map hg measurable_stripeReflectLabeled]
  apply stripe_labeled_pair_lintegral (hg.comp measurable_stripeReflectLabeled)
    (fun k i => (hq k i.rev).comp hp)
  intro k v i
  exact he k (reflectSchedule v) i.rev

/-- In the reflected stripe the remote visit is first. Its support has
the same cubic bound, now measured from zero. -/
theorem stripe_reflected_remote_distance_ae :
    ∀ᵐ o : LabeledObservation ∂stripeReflectedLabeledLaw,
      o.1 = true → (visitPair o.2.1).1 ≤ |(visitPair o.2.1).2-1/2|^3 ∧
        (visitPair o.2.1).1 ≤ 1/8 := by
  classical
  let p (o : LabeledObservation) := visitPair o.2.1
  have hp : Measurable p := visitPair_embedding.measurable.comp (measurable_fst.comp measurable_snd)
  have hset : MeasurableSet {o : LabeledObservation |
      o.1 = true → (p o).1 ≤ |(p o).2-1/2|^3 ∧ (p o).1 ≤ 1/8} := by
    have h₁ : MeasurableSet (Prod.fst ⁻¹' ({true} : Set Bool) : Set LabeledObservation) :=
      measurable_fst (measurableSet_singleton true)
    have h₂ : MeasurableSet {o : LabeledObservation |
        (p o).1 ≤ |(p o).2-1/2|^3 ∧ (p o).1 ≤ 1/8} :=
      (measurableSet_le (measurable_fst.comp hp)
        ((continuous_abs.measurable.comp ((measurable_snd.comp hp).sub_const (1/2))).pow_const 3)).inter
        (measurableSet_le (measurable_fst.comp hp) measurable_const)
    convert h₁.compl.union h₂ using 1
    ext o
    by_cases ht : o.1 = true <;> simp [ht]
  change ∀ᵐ o : LabeledObservation ∂labeledObservationLaw.map stripeReflectLabeled,
    o.1 = true → (p o).1 ≤ |(p o).2-1/2|^3 ∧ (p o).1 ≤ 1/8
  refine (ae_map_iff measurable_stripeReflectLabeled.aemeasurable hset).mpr ?_
  filter_upwards [stripe_labeled_remote_distance_ae] with o ho
  change o.1 = true → (p (stripeReflectLabeled o)).1 ≤
    |(p (stripeReflectLabeled o)).2-1/2|^3 ∧ (p (stripeReflectLabeled o)).1 ≤ 1/8
  intro hk
  obtain ⟨hd, hfar⟩ := ho hk
  rw [show p (stripeReflectLabeled o) = stripeReflectPair (p o) from stripe_reflect_labeled_pair o]
  change 1-(p o).2 ≤ |1-(p o).1-1/2|^3 ∧ 1-(p o).2 ≤ 1/8
  rw [show 1-(p o).1-1/2 = -((p o).1-1/2) by ring, abs_neg]
  exact ⟨hd, by change 7/8 ≤ (p o).2 at hfar; linarith⟩

/-- The local second visit in the reflected stripe contributes on
the middle and right marks. The left mark has only the remote visit. -/
noncomputable def stripeReflectedOracleMark (w : ℝ) (p : ℝ × ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then 1/(w-p.1) else -(1/(1-w))

/-- At the uniform truth the signed conditional mean is the local
displacement times the two positive reciprocal gaps. -/
theorem stripe_reflected_oracle_mark_mean (p : ℝ × ℝ) {w : ℝ}
    (h₁ : p.1 < w) (h₂ : w < 1) :
    (∑ i : Fin 3, stripeTrueMarkMass p i * stripeReflectedOracleMark w p i) =
      (p.2-w)*(1/(w-p.1)+1/(1-w)) := by
  simp [Fin.sum_univ_three, stripeTrueMarkMass, stripeReflectedOracleMark]
  field_simp [(sub_pos.mpr h₁).ne', (sub_pos.mpr h₂).ne']
  ring

/-- The two retained marks together have bounded conditional second
moment anywhere both comparison gaps are at least one eighth. -/
theorem stripe_reflected_oracle_mark_second_moment (p : ℝ × ℝ) {w : ℝ}
    (hp : 0 ≤ p.1) (horder : p.1 ≤ p.2) (hunit : p.2 ≤ 1)
    (h₁ : 1/8 ≤ w-p.1) (h₂ : 1/8 ≤ 1-w) :
    (∑ i : Fin 3, stripeTrueMarkMass p i * stripeReflectedOracleMark w p i ^ 2) ≤ 64 := by
  have bound (d : ℝ) (hd : 1/8 ≤ d) : (1/d)^2 ≤ 64 := by
    have hpos : 0 < d := (by norm_num : (0 : ℝ) < 1/8).trans_le hd
    have hi : 1/d ≤ 8 := (div_le_iff₀ hpos).mpr (by linarith)
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ 1/d) hi 2).trans_eq (by norm_num)
  simp [Fin.sum_univ_three, stripeTrueMarkMass, stripeReflectedOracleMark]
  have hm := mul_le_mul_of_nonneg_left (bound _ h₁) (sub_nonneg.mpr horder)
  have hr := mul_le_mul_of_nonneg_left (bound _ h₂) (sub_nonneg.mpr hunit)
  simp [one_div] at hm hr
  linarith

/-- Reflection exchanges the terminal and initial fitting bands. The
same measurable exception controls every reflected maximizing interpolation. -/
theorem eventual_stripe_reflected_fitting_event {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let D := (n : ℝ)^(-(1/5) : ℝ)
      let E := (n : ℝ)^(-(1/2) : ℝ)
      Except ((sampleLaw stripeSchedule id n).map reflectSample) (ENNReal.ofReal ε) (fun s =>
        ∀ F ∈ fits s, (∀ t ∈ Ioo (0 : ℝ) 1, |F t-t| ≤ D) ∧
          ∀ t ∈ Ioo (0 : ℝ) 1, t ≤ 64*D^3 → |F t-t| ≤ E) := by
  filter_upwards [eventual_stripe_fitting_event hε] with n hn
  dsimp only
  let P := sampleLaw stripeSchedule id n
  let D := (n : ℝ)^(-(1/5) : ℝ)
  let E := (n : ℝ)^(-(1/2) : ℝ)
  obtain ⟨B, hB, hfit, hprob⟩ := hn
  refine ⟨reflectSample ⁻¹' B, measurable_reflectSample hB, ?_, ?_⟩
  · intro s hs F hF
    obtain ⟨hcoarse, hband⟩ := hfit (reflectSample s) hs (reflectFit F) (reflect_mem_fits hF)
    have hsym (t : ℝ) : reflectFit F (1-t)-(1-t) = -(F t-t) := by
      unfold reflectFit
      rw [sub_sub_cancel]
      ring
    have hinterior (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 1-t ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
    constructor
    · intro t ht
      simpa only [hsym, abs_neg] using hcoarse (1-t) (hinterior t ht)
    · intro t ht hbandt
      simpa only [hsym, abs_neg] using hband (1-t) (hinterior t ht) (by
        change 1-64*D^3 ≤ 1-t
        linarith)
  · change P.map reflectSample (reflectSample ⁻¹' B) ≤ _
    rw [Measure.map_apply measurable_reflectSample (measurable_reflectSample hB), ← preimage_comp]
    have hinv : (@reflectSample n) ∘ reflectSample = id :=
      funext stripe_reflect_sample_involutive
    rwa [hinv, preimage_id]

/-- Once the reflected lower estimate is checked, the two-sided limit
and all the design claims of Proposition 7 follow. -/
theorem stripes_of_reflected_lower_failure
    (hreflect : ∀ z > (0 : ℝ),
      Tendsto (fun n => ((sampleLaw stripeSchedule id n).map reflectSample)
        (lowerFailure n (1/2-z/logScale n))) atTop (𝓝 0)) :
    stripesStatement := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hscale : ∀ᶠ n in atTop, 0 < logScale n := by
    filter_upwards [hN.eventually_gt_atTop 1] with n hn
    exact Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hn) (Real.log_pos hn)) _
  apply stripes_of_explicit_rate
  apply stripe_rate_of_ordered
  simpa only [scaledAt] using collapse_of_reflected_tails (fun n => sampleLaw stripeSchedule id n)
    hscale (fun _ hz => stripe_forward_lower_failure hz) hreflect

#print axioms measurable_stripeReflectLabeled
#print axioms stripe_reflect_labeled_product
#print axioms stripe_reflected_labeled_forget
#print axioms stripe_reflect_labeled_pair
#print axioms stripe_reflected_labeled_pair_lintegral
#print axioms stripe_reflected_remote_distance_ae
#print axioms stripe_reflected_oracle_mark_mean
#print axioms stripe_reflected_oracle_mark_second_moment
#print axioms eventual_stripe_reflected_fitting_event
#print axioms stripes_of_reflected_lower_failure

end GW.LEANFULLB
