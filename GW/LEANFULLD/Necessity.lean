import GW.LEANFULLD.Scales
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! From the one-sided envelope inequality to the necessary threshold
condition for every measurable maximizing interpolation. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLD

open LEANFULLC LEANINT3 LEANINT10

private theorem probability_cdf_strict_shift (P : ProbabilityMeasure ℝ) {a : ℝ}
    (ha : 0 < a) : ∃ z : ℝ, (P : Measure ℝ) (Iic z) < (P : Measure ℝ) (Iic (z+a)) := by
  by_contra! h
  let ν := (P : Measure ℝ)
  have hcdf (z : ℝ) : cdf ν (z+a) ≤ cdf ν z := by
    simp only [cdf_eq_real, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (h z)
  have heq (z : ℝ) (k : ℕ) : cdf ν (z + k*a) ≤ cdf ν z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (hcdf _).trans ih
  obtain ⟨z,hz⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const
    (show (0 : ℝ) < 1/2 by norm_num)).exists
  have ht : Tendsto (fun k : ℕ => z + (k : ℝ)*a) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha).eventually_ge_atTop
      (b-z)] with k hk
    rw [mul_comm]
    linarith
  obtain ⟨k,hk⟩ := (((tendsto_cdf_atTop ν).comp ht).eventually_const_lt
    (show (1/2 : ℝ) < 1 by norm_num)).exists
  exact (not_lt_of_ge ((heq z k).trans hz.le)) hk

theorem scaled_fit_le_upper_envelope {n : ℕ} {t : ℝ} (ht : t ∈ Ioo 0 1)
    {s : OriginalSample n} {F : ℝ → ℝ} (hF : F ∈ originalFits 0 1 s) :
    scaledError t n (F t) ≤ highestScaledFit t s := by
  apply le_csSup _ (mem_image_of_mem _ hF)
  refine ⟨((n : ℝ)*Real.log n)^(1/3 : ℝ)*(1-t), ?_⟩
  rintro _ ⟨G,hG,rfl⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hG.1.2 ht).2 t) (by positivity)

set_option maxHeartbeats 550000 in
theorem comb_necessity_of_one_sided {D : CombDesign} (hD : D.allowed)
    [IsProbabilityMeasure D.visitLaw] {t : ℝ} (ht : t ∈ Ioo 0 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hside : CombOneSided D t ν)
    (chooseFit : FitSelection) (hvalue : ∀ n, Measurable (fun s => chooseFit n s t))
    (hfit : MaximizingSelection 0 1 ν D.visitLaw chooseFit)
    (hlimit : HasChernoffLimit ν D.visitLaw t t (cherScale 1 D.kappa) chooseFit hvalue) :
    Tendsto D.threshold atTop (𝓝 0) := by
  by_contra hfail
  have hnonneg (j : ℕ) : 0 ≤ D.threshold j := by
    unfold CombDesign.threshold
    exact mul_nonneg (comb_stage_positive hD j).1.le (by positivity)
  have hfreq : ∃ d > (0 : ℝ), ∃ᶠ j in atTop, d ≤ D.threshold j := by
    by_contra! hn
    apply hfail
    apply tendsto_order.2
    exact ⟨fun b hb => Eventually.of_forall fun j => hb.trans_le (hnonneg j),
      fun b hb => (not_frequently.mp (hn b hb)).mono fun j hj => lt_of_not_ge hj⟩
  obtain ⟨d,hd,hdFreq⟩ := hfreq
  obtain ⟨indices,hindices,hindicesd⟩ := Nat.exists_strictMono_subsequence (fun N =>
    ((hdFreq.and_eventually (eventually_gt_atTop N)).exists.imp fun _ h => ⟨h.2,h.1⟩))
  let sizes := D.n ∘ indices
  have hsizes : Tendsto sizes atTop atTop := ((comb_sizes_strictMono hD).comp hindices).tendsto_atTop
  obtain ⟨c,hc,hshift⟩ := hside
  let W := chernoffLaw.map
    (measurable_const.mul measurable_id : Measurable (fun w : ℝ => cherScale 1 D.kappa*w)).aemeasurable
  obtain ⟨z,hz⟩ := probability_cdf_strict_shift W (mul_pos hc hd)
  let E (n : ℕ) (s : OriginalSample n) := scaledError t n (chooseFit n s t)
  have em (n : ℕ) : Measurable (E n) := measurable_const.mul ((hvalue n).sub measurable_const)
  let P (n : ℕ) : ProbabilityMeasure ℝ := ProbabilityMeasure.map
    (⟨originalSampleLaw ν D.visitLaw n, inferInstance⟩ : ProbabilityMeasure (OriginalSample n))
    (em n).aemeasurable
  have hweak : Tendsto (P ∘ sizes) atTop (𝓝 W) := hlimit.comp hsizes
  have hclosed : limsup (fun j => (P (sizes j) : Measure ℝ) (Iic z)) atTop ≤
      (W : Measure ℝ) (Iic z) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak isClosed_Iic
  have hdom (j : ℕ) : originalSampleLaw ν D.visitLaw (sizes j) {s | highestScaledFit t s ≤ z} ≤
      (P (sizes j) : Measure ℝ) (Iic z) := by
    have heval : (P (sizes j) : Measure ℝ) (Iic z) =
        originalSampleLaw ν D.visitLaw (sizes j) {s | E (sizes j) s ≤ z} := by
      exact ProbabilityMeasure.map_apply' _ _ measurableSet_Iic
    rw [heval]
    apply measure_mono_ae
    filter_upwards [hfit (sizes j)] with s hFs using fun hs =>
      (scaled_fit_le_upper_envelope ht hFs).trans hs
  have hW : (W : Measure ℝ) (Iic (z+c*d)) =
      (chernoffLaw : Measure ℝ) {u | cherScale 1 D.kappa * u ≤ z+c*d} :=
    ProbabilityMeasure.map_apply' _ _ measurableSet_Iic
  have hineq := hshift indices hindices d hd hindicesd z
  rw [← hW] at hineq
  have horder : liminf (fun j => (P (sizes j) : Measure ℝ) (Iic z)) atTop ≤
      limsup (fun j => (P (sizes j) : Measure ℝ) (Iic z)) atTop :=
    liminf_le_limsup
  have hle := hineq.trans ((liminf_le_liminf (Eventually.of_forall hdom)).trans
    (horder.trans hclosed))
  exact (not_lt_of_ge hle) hz

#print axioms scaled_fit_le_upper_envelope
#print axioms comb_necessity_of_one_sided

end GW.LEANFULLD
