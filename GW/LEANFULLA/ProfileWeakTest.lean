import GW.LEANFULLA.ProfileOriginalWindow

/-! Bounded continuous tests of the extended-real likelihood ratio. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal

open private integrable_of_abs_le from GW.LEANFULLA.InformationPairing

noncomputable section

namespace GW.LEANFULLA

/-- A continuous test on the extended reals has a uniform modulus on the
finite reals. The two tails use continuity at the corresponding infinities. -/
theorem uniformContinuous_profile_test (g : BoundedContinuousFunction EReal ℝ) :
    UniformContinuous (fun x : ℝ => g (x : EReal)) := by
  let f (x : ℝ) := g (x : EReal)
  have hf : Continuous f := g.continuous.comp continuous_coe_real_ereal
  have ht : Tendsto (fun x : ℝ => (x : EReal)) atTop (𝓝 ⊤) := by
    apply EReal.tendsto_nhds_top_iff_real.mpr
    intro x
    simpa only [EReal.coe_lt_coe_iff] using eventually_gt_atTop x
  have hb : Tendsto (fun x : ℝ => (x : EReal)) atBot (𝓝 ⊥) := by
    apply EReal.tendsto_nhds_bot_iff_real.mpr
    intro x
    simpa only [EReal.coe_lt_coe_iff] using eventually_lt_atBot x
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨L,hL⟩ := eventually_atBot.1
    (Metric.tendsto_nhds.1 ((g.continuous.tendsto ⊥).comp hb) (ε/2) (half_pos hε))
  obtain ⟨U,hU⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 ((g.continuous.tendsto ⊤).comp ht) (ε/2) (half_pos hε))
  change ∀ x ≤ L, dist (g (x : EReal)) (g ⊥) < ε/2 at hL
  change ∀ x ≥ U, dist (g (x : EReal)) (g ⊤) < ε/2 at hU
  have hUC := (isCompact_Icc (a := L-1) (b := U+1)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨d,hd,hmod⟩ := Metric.uniformContinuousOn_iff.1 hUC ε hε
  refine ⟨min 1 d,lt_min one_pos hd,fun x y hxy => ?_⟩
  have hxy₁ := hxy.trans_le (min_le_left _ _)
  have hxy₂ := hxy.trans_le (min_le_right _ _)
  have hxyd : |x-y| < 1 := by simpa only [Real.dist_eq] using hxy₁
  by_cases hleft : x < L-1 ∨ y < L-1
  · have hx : x ≤ L := by rcases hleft with h | h <;> linarith only [h,(abs_lt.mp hxyd).1,(abs_lt.mp hxyd).2]
    have hy : y ≤ L := by rcases hleft with h | h <;> linarith only [h,(abs_lt.mp hxyd).1,(abs_lt.mp hxyd).2]
    exact (dist_triangle_right _ _ (g ⊥)).trans_lt (by linarith only [hL x hx,hL y hy])
  · by_cases hright : U+1 < x ∨ U+1 < y
    · have hx : U ≤ x := by rcases hright with h | h <;> linarith only [h,(abs_lt.mp hxyd).1,(abs_lt.mp hxyd).2]
      have hy : U ≤ y := by rcases hright with h | h <;> linarith only [h,(abs_lt.mp hxyd).1,(abs_lt.mp hxyd).2]
      exact (dist_triangle_right _ _ (g ⊤)).trans_lt (by linarith only [hU x hx,hU y hy])
    · exact hmod x
        ⟨le_of_not_gt fun h => hleft (Or.inl h),le_of_not_gt fun h => hright (Or.inl h)⟩ y
        ⟨le_of_not_gt fun h => hleft (Or.inr h),le_of_not_gt fun h => hright (Or.inr h)⟩ hxy₂

/-- Integrating a bounded test costs at most its modulus on the good event
plus twice its bound times the probability of the exception. -/
theorem profile_test_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (g : BoundedContinuousFunction EReal ℝ)
    {T : Ω → EReal} {F : Ω → ℝ} (hT : Measurable T) (hF : Measurable F)
    {τ δ d : ℝ} (hτ : 0 ≤ τ) (hδ : δ < d)
    (hmod : ∀ ⦃x y : ℝ⦄, dist x y < d → dist (g (x : EReal)) (g (y : EReal)) < τ)
    {r : ℝ} (hr : 0 ≤ r) (hclose : LEANG3.Except P (ENNReal.ofReal r) (fun w =>
      (↑(F w - δ) : EReal) ≤ T w ∧ T w ≤ (↑(F w+δ) : EReal))) :
    |(∫ w, g (T w) ∂P) - (∫ w, g (F w : EReal) ∂P)| ≤ τ + 2*‖g‖*r := by
  obtain ⟨B,hB,hgood,hprob⟩ := hclose
  let L (w : Ω) := g (T w)
  let U (w : Ω) := g (F w : EReal)
  have hL : Integrable L P := integrable_of_abs_le
    (g.continuous.measurable.comp hT)
    (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (T w))
  have hU : Integrable U P := integrable_of_abs_le
    (g.continuous.measurable.comp hF.coe_real_ereal)
    (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (F w : EReal))
  have hbound (w : Ω) : ‖L w - U w‖ ≤ τ + B.indicator (fun _ => 2*‖g‖) w := by
    by_cases h : w ∈ B
    · rw [indicator_of_mem h]
      rw [← dist_eq_norm]
      exact (g.dist_le_two_norm _ _).trans (le_add_of_nonneg_left hτ)
    · simp only [Set.indicator,if_neg h,add_zero]
      obtain ⟨hlo,hhi⟩ := hgood w h
      have htt : T w ≠ ⊤ := ne_of_lt (hhi.trans_lt (EReal.coe_lt_top _))
      have htb : T w ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le hlo)
      let s := (T w).toReal
      have hs : (s : EReal) = T w := EReal.coe_toReal htt htb
      rw [← hs,EReal.coe_le_coe_iff] at hlo hhi
      have hD : dist s (F w) ≤ δ := by
        rw [Real.dist_eq,abs_le]
        constructor <;> linarith only [hlo,hhi]
      rw [← dist_eq_norm,show L w = g (s : EReal) from congrArg g hs.symm]
      exact (hmod (hD.trans_lt hδ)).le
  have hI : Integrable (B.indicator (fun _ : Ω => 2*‖g‖)) P :=
    (integrable_const _).indicator hB
  rw [← integral_sub hL hU,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hL.sub hU).norm
    ((integrable_const τ).add hI) (ae_of_all _ hbound)).trans ?_)
  change (∫ w, τ + B.indicator (fun _ : Ω => 2*‖g‖) w ∂P) ≤ _
  rw [integral_add (integrable_const τ) hI,integral_const,measureReal_univ_eq_one,one_smul,
    integral_indicator_const _ hB,smul_eq_mul]
  have hp : P.real B ≤ r :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob).trans_eq (ENNReal.toReal_ofReal hr)
  rw [mul_comm (P.real B)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hp (mul_nonneg two_pos.le (norm_nonneg g))) _

#print axioms uniformContinuous_profile_test
#print axioms profile_test_integral_bound

end GW.LEANFULLA
