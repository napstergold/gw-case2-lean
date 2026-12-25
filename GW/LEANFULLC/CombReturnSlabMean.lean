import GW.LEANFULLC.CombReturnSlabCover

/-! Integrating the sample event over the test radius and a return measure. -/

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX

noncomputable section

private theorem comb_return_slab_radius_integral {c h R : ℝ} {n : ℕ}
    (hc : 0 < c) (hn : 0 < n) (hh : 0 < h) (hscale : (n : ℝ)*h^3 = 1) :
    (∫⁻ x in Ioc h R, ENNReal.ofReal (484*Real.exp (-(c*(n : ℝ)*x^3)))) ≤
      ENNReal.ofReal (484*h/c) := by
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(c*(n : ℝ)*x^3)))) := by
    fun_prop
  calc
    _ ≤ ∫⁻ x in Ioi h, ENNReal.ofReal (484*Real.exp (-(c*(n : ℝ)*x^3))) :=
      lintegral_mono_set (fun _ hx => hx.1)
    _ = ENNReal.ofReal 484 * ∫⁻ x in Ioi h, ENNReal.ofReal (Real.exp (-(c*(n : ℝ)*x^3))) := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 484)]
      exact lintegral_const_mul _ hmeas
    _ ≤ ENNReal.ofReal 484 * ENNReal.ofReal (h*Real.exp (-c)/c) :=
      mul_le_mul_left' (comb_return_slab_tail_integral hc (Nat.cast_pos.2 hn) hh hscale) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 484)]
      apply ENNReal.ofReal_le_ofReal
      have he := Real.exp_le_one_iff.2 (neg_nonpos.2 hc.le)
      calc
        484*(h*Real.exp (-c)/c) ≤ 484*(h*1/c) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hh.le) hc.le) (by norm_num)
        _ = 484*h/c := by ring

def combReturnSlabIntegral {n : ℕ} (D : CombDesign) (ν : Measure ℝ)
    (h R : ℝ) (w : Sample n) : ℝ≥0∞ :=
  ∫⁻ p : ℝ × ℝ,
    {q : ℝ × ℝ | w ∈ combReturnBothSlabFailures D q.1 q.2}.indicator 1 p
    ∂ν.prod (volume.restrict (Ioc h R))

theorem measurable_combReturnSlabIntegral {D : CombDesign} (hD : D.allowed) {n : ℕ}
    (ν : Measure ℝ) [SFinite ν] (h R : ℝ) :
    Measurable (combReturnSlabIntegral (n := n) D ν h R) := by
  have hs : MeasurableSet {p : Sample n × (ℝ × ℝ) |
      p.1 ∈ combReturnBothSlabFailures D p.2.1 p.2.2} :=
    measurableSet_combReturnBothSlabFailures_preimage hD measurable_snd.fst measurable_snd.snd
      measurable_fst
  exact (measurable_one.indicator hs).lintegral_prod_right'

/-- The expectation of the common event integrated over radius and
second-visit location, with the mass of the return measure explicit. -/
theorem comb_return_slab_integral_mean {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {V : Set ℝ} (hV : MeasurableSet V)
    {n : ℕ} (hn : 0 < n) {h R : ℝ} (hh : 0 < h) (hR : R ≤ 1)
    (hscale : (n : ℝ)*h^3 = 1)
    (hband : ∀ u ∈ V, ∀ x ∈ Ioc h R, Ioc (u-x/2) (u+x/2) ⊆ combCheckpointBand) :
    (∫⁻ w, combReturnSlabIntegral D (ν.restrict V) h R w ∂sampleLaw μ id n) ≤
      ν V * ENNReal.ofReal (484*h/((11/51840000 : ℝ)*D.filler)) := by
  letI := sampleLaw_probability μ validCDF_id n
  let N := sampleLaw μ id n
  let η := volume.restrict (Ioc h R)
  let c := (11/51840000 : ℝ)*D.filler
  have hc : 0 < c := mul_pos (by norm_num) hD.2.2.2.2.2.2.2.2.1
  let E := {p : Sample n × (ℝ × ℝ) | p.1 ∈ combReturnBothSlabFailures D p.2.1 p.2.2}
  let f (w : Sample n) (p : ℝ × ℝ) : ℝ≥0∞ := E.indicator 1 (w,p)
  have hE : MeasurableSet E :=
    measurableSet_combReturnBothSlabFailures_preimage hD measurable_snd.fst measurable_snd.snd
      measurable_fst
  have hf : Measurable (uncurry f) := measurable_one.indicator hE
  change (∫⁻ w, ∫⁻ p, f w p ∂(ν.restrict V).prod η ∂N) ≤ _
  rw [lintegral_lintegral_swap hf.aemeasurable]
  have heq (p : ℝ × ℝ) : (∫⁻ w, f w p ∂N) = N (combReturnBothSlabFailures D p.1 p.2) := by
    have hm := measurableSet_combReturnBothSlabFailures_preimage (n := n) hD
      (measurable_const : Measurable (fun _ : Sample n => p.1))
      (measurable_const : Measurable (fun _ : Sample n => p.2)) measurable_id
    exact lintegral_indicator_one hm
  simp_rw [heq]
  have hm : Measurable (fun p : ℝ × ℝ => N (combReturnBothSlabFailures D p.1 p.2)) := by
    have hleft : Measurable (fun p => ∫⁻ w, f w p ∂N) := hf.lintegral_prod_left'
    simpa only [heq] using hleft
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (484*h/c) ∂ν.restrict V := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hV] with u hu
      refine (lintegral_mono_ae ?_).trans (comb_return_slab_radius_integral hc hn hh hscale)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      exact comb_return_both_slab_failures_probability hD μ hμ hn (hh.trans hx.1)
        (hx.2.trans hR) (hband u hu x hx)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- Markov's inequality gives the stochastic bound on the integrated
event, with the mass of the restricted return measure as its scale. -/
theorem comb_return_slab_integral_tail {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {V : Set ℝ} (hV : MeasurableSet V)
    {n : ℕ} (hn : 0 < n) {h R : ℝ} (hh : 0 < h) (hR : R ≤ 1)
    (hscale : (n : ℝ)*h^3 = 1)
    (hband : ∀ u ∈ V, ∀ x ∈ Ioc h R, Ioc (u-x/2) (u+x/2) ⊆ combCheckpointBand)
    {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞) :
    sampleLaw μ id n {w | t ≤ combReturnSlabIntegral D (ν.restrict V) h R w} ≤
      (ν V * ENNReal.ofReal (484*h/((11/51840000 : ℝ)*D.filler)))/t :=
  (meas_ge_le_lintegral_div (μ := sampleLaw μ id n) ((measurable_combReturnSlabIntegral (n := n)
    hD (ν.restrict V) h R).aemeasurable) ht ht').trans
    (ENNReal.div_le_div_right
      (comb_return_slab_integral_mean hD μ hμ ν hV hn hh hR hscale hband) _)

/-- Once the fitted error integral is bounded by the integrated
excursion event, the forcing estimate (S10.8) can be absorbed. -/
theorem comb_return_slab_absorb {A B a h δ C K U : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hsmall : C*a*K ≤ 1/2)
    (herror : A ≤ C*a*(B+h)+U) (hforce : B ≤ K*(A+δ*h)) :
    A ≤ 2*(C*a*(K*δ*h+h)+U) ∧
      B ≤ K*(2*(C*a*(K*δ*h+h)+U)+δ*h) := by
  have hmul := mul_le_mul_of_nonneg_left hforce (mul_nonneg hC ha)
  have habsorb := mul_le_mul_of_nonneg_right hsmall hA
  have hbound : A ≤ 2*(C*a*(K*δ*h+h)+U) := by
    linarith only [herror, hmul, habsorb]
  exact ⟨hbound, hforce.trans (mul_le_mul_of_nonneg_left (add_le_add_right hbound _) hK)⟩

#print axioms measurable_combReturnSlabIntegral
#print axioms comb_return_slab_integral_mean
#print axioms comb_return_slab_integral_tail
#print axioms comb_return_slab_absorb

end

end GW.LEANFULLC
