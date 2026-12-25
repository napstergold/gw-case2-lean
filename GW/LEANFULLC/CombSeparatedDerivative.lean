import GW.LEANFULLC.CombPopulationRow
import GW.LEANFULLC.CombRegularizedBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of the separated part of (S10.4). -/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

namespace GW.LEANFULLC

noncomputable section

private def separatedSlope (a : ℝ → ℝ) (x u : ℝ) : ℝ :=
  a u / (u-x)^2

private theorem separatedSlope_bound {a : ℝ → ℝ} {x u : ℝ}
    (hgap : (1/25 : ℝ) ≤ u-x) :
    ‖separatedSlope a x u‖ ≤ 625 * ‖a u‖ := by
  have hpos : 0 < u-x := lt_of_lt_of_le (by norm_num) hgap
  rw [separatedSlope, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (sq_nonneg (u-x))]
  calc
    _ ≤ |a u| / (1/25 : ℝ)^2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hgap 2)
    _ = _ := by ring

private theorem separated_derivative (i : Fin 3) {μ : Measure ℝ} {a : ℝ → ℝ}
    (ha : Integrable a μ) (hμ : ∀ᵐ u ∂μ, (68/100 : ℝ) ≤ u) :
    ContinuousOn (fun x => ∫ u, separatedSlope a x u ∂μ) (core i) ∧
    ∀ x ∈ core i,
      HasDerivAt (fun y => ∫ u, a u / (u-y) ∂μ)
        (∫ u, separatedSlope a x u ∂μ) x ∧
      |∫ u, a u / (u-x) ∂μ| ≤ 25 * (∫ u, ‖a u‖ ∂μ) ∧
      |∫ u, separatedSlope a x u ∂μ| ≤ 625 * (∫ u, ‖a u‖ ∂μ) := by
  have hm (x : ℝ) : AEStronglyMeasurable (fun u => a u / (u-x)) μ :=
    (ha.aemeasurable.div (measurable_id.sub measurable_const).aemeasurable).aestronglyMeasurable
  have hm' (x : ℝ) : AEStronglyMeasurable (separatedSlope a x) μ :=
    (ha.aemeasurable.div ((measurable_id.sub measurable_const).pow_const _).aemeasurable).aestronglyMeasurable
  have gap (x u : ℝ) (hx : x ∈ core i) (hu : (68/100 : ℝ) ≤ u) :
      ∀ y ∈ ball x (1/25 : ℝ), (1/25 : ℝ) ≤ u-y := by
    intro y hy
    rw [mem_ball, Real.dist_eq] at hy
    have hh := abs_lt.mp hy
    linarith only [hh.2, hu, (comb_core_range hx).2]
  have hgap (x u : ℝ) (hx : x ∈ core i) (hu : (68/100 : ℝ) ≤ u) :
      (1/25 : ℝ) ≤ u-x := gap x u hx hu x (mem_ball_self (by norm_num))
  have hb₀ (x) (hx : x ∈ core i) : ∀ᵐ u ∂μ, ‖a u / (u-x)‖ ≤ 25 * ‖a u‖ := by
    filter_upwards [hμ] with u hu
    have hg := hgap x u hx hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < u-x)]
    calc
      _ ≤ |a u| / (1/25 : ℝ) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hg
      _ = _ := by ring
  have hb₁ (x) (hx : x ∈ core i) : ∀ᵐ u ∂μ, ‖separatedSlope a x u‖ ≤ 625 * ‖a u‖ :=
    hμ.mono fun u hu => separatedSlope_bound (hgap x u hx hu)
  refine ⟨?_, ?_⟩
  · intro x hx
    have hn : ∀ᶠ y in 𝓝[core i] x, y ∈ core i := self_mem_nhdsWithin
    apply continuousWithinAt_of_dominated (bound := fun u => 625 * ‖a u‖)
    · exact Eventually.of_forall hm'
    · exact hn.mono hb₁
    · exact ha.norm.const_mul _
    · filter_upwards [hμ] with u hu
      have hpos := hgap x u hx hu
      exact ((continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2)
        (pow_ne_zero _ (by linarith : u-x ≠ 0))).continuousWithinAt :
        ContinuousWithinAt (fun y => a u / (u-y)^2) (core i) x)
  · intro x hx
    have h25 := ha.norm.const_mul (25 : ℝ)
    have h625 := ha.norm.const_mul (625 : ℝ)
    refine ⟨?_, ?_, ?_⟩
    · refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := μ) (F := fun y u => a u/(u-y)) (F' := separatedSlope a)
        (bound := fun u => 625 * ‖a u‖) (ε := (1/25 : ℝ)) (by norm_num)
        (Eventually.of_forall hm) (h25.mono' (hm x) (hb₀ x hx)) (hm' x)
        (hμ.mono fun u hu y hy => separatedSlope_bound (gap x u hx hu y hy))
        h625 ?_).2
      filter_upwards [hμ] with u hu y hy
      have hg := gap x u hx hu y hy
      have hn : u-y ≠ 0 := by linarith
      convert (hasDerivAt_const y (a u)).div ((hasDerivAt_const y u).sub (hasDerivAt_id y)) hn
        using 1
      simp [separatedSlope]
    · rw [← Real.norm_eq_abs, ← integral_const_mul]
      exact norm_integral_le_of_norm_le h25 (hb₀ x hx)
    · rw [← Real.norm_eq_abs, ← integral_const_mul]
      exact norm_integral_le_of_norm_le h625 (hb₁ x hx)

open private comb_link_extension_bound comb_schur_pairing from GW.LEANFULLC.CombPopulationLink
open private comb_schur_mul_integrable from GW.LEANFULLC.CombPopulationRow
open private core_value_bound from GW.LEANFULLC.CombRegularizedBounds

private theorem schur_partner_derivative (i : Fin 3) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100 : ℝ) (87/100))
    {p dp : ℝ → ℝ} {P Q : ℝ} (hp : Measurable p) (hP : 0 ≤ P)
    (hpB : ∀ x ∈ core i, p x ∈ Icc 0 P) (hdp : ∀ x ∈ core i, HasDerivAt p (dp x) x)
    (hdc : ContinuousOn dp (core i)) (hdB : ∀ x ∈ core i, |dp x| ≤ Q)
    {v : ℝ → ℝ} {V : ℝ} (hv : Measurable v) (hV : 0 ≤ V)
    (hvB : ∀ x ∈ core i, |v x| ≤ V) :
    ∃ d : ℝ → ℝ, ContinuousOn d (core i) ∧ ∀ x ∈ core i,
      HasDerivWithinAt (fun z => ∫ y, combSchurKernel i p μ z y * v y ∂combCoreLaw i)
        (d x) (core i) x ∧ |d x| ≤ (25*Q+625*P) * μ.real univ * V := by
  let a := fun u => combLinkTest (combCoreLaw i) p v u / combLinkDiagonal i p u
  let J := fun x => ∫ u, a u/(u-x) ∂μ
  let J' := fun x => ∫ u, separatedSlope a x u ∂μ
  have haB : ∀ᵐ u ∂μ, ‖a u‖ ≤ V := by
    filter_upwards [hμ] with u hu
    rw [Real.norm_eq_abs]
    exact comb_link_extension_bound i hp hv hP hV (fun x hx => (hpB x hx).1)
      (fun x hx => (abs_of_nonneg (hpB x hx).1).trans_le (hpB x hx).2) hvB hu
  have ha : Integrable a μ := (integrable_const V).mono'
    (((comb_link_test_measurable i hp hv).div (comb_link_diagonal_measurable i hp)).aestronglyMeasurable)
    haB
  have hmass : (∫ u, ‖a u‖ ∂μ) ≤ μ.real univ * V := by
    simpa only [integral_const, smul_eq_mul] using integral_mono_ae ha.norm (integrable_const V) haB
  obtain ⟨hcont, hD⟩ := separated_derivative i ha (hμ.mono fun _ hu => hu.1)
  have hcJ : ContinuousOn J (core i) := fun x hx => (hD x hx).1.continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (core i) := fun x hx => (hdp x hx).continuousAt.continuousWithinAt
  refine ⟨fun x => dp x * J x + p x * J' x, (hdc.mul hcJ).add (hpc.mul hcont), ?_⟩
  intro x hx
  constructor
  · apply ((hdp x hx).mul (hD x hx).1).hasDerivWithinAt.congr_of_mem
      (fun z hz => ?_) hx
    rw [comb_schur_pairing i hμ hp hv hpB hvB hz, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by dsimp [J, a]; ring
  · rw [show (25*Q+625*P) * μ.real univ * V =
      Q*(25*(μ.real univ * V)) + P*(625*(μ.real univ * V)) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hdB x hx)
        ((hD x hx).2.1.trans (mul_le_mul_of_nonneg_left hmass (by norm_num)))
        (abs_nonneg _) ((abs_nonneg _).trans (hdB x hx))
    · rw [abs_mul, abs_of_nonneg (hpB x hx).1]
      exact mul_le_mul (hpB x hx).2
        ((hD x hx).2.2.trans (mul_le_mul_of_nonneg_left hmass (by norm_num)))
        (abs_nonneg _) hP

private theorem hasDerivAt_of_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiable (by simp) x).hasDerivAt

/-- The eliminated partner term has a continuous derivative on the core.
The derivative bound is uniform over every choice of eliminated visits. -/
theorem comb_eliminated_partner_derivative {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ C ≥ 0, ∀ (removed : Set ℝ) (v : ℝ → ℝ) (V : ℝ),
      Measurable v → 0 ≤ V → (∀ x ∈ core i, |v x| ≤ V) →
      ∃ d : ℝ → ℝ, ContinuousOn d (core i) ∧
        ∀ x ∈ core i,
          HasDerivWithinAt (fun z => ∫ y, combEliminatedKernel D i removed z y * v y
            ∂combCoreLaw i) (d x) (core i) x ∧ |d x| ≤ C*V := by
  haveI := comb_profile_finite h i
  have hcopy := h
  obtain ⟨_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,_,hp,_,hpB,_⟩ := hcopy
  have hps : ContDiff ℝ ∞ (D.peakAt i) := hp.comp (contDiff_id.sub contDiff_const)
  have hpc := hps.continuous
  have hd := hps.continuous_deriv (by simp)
  obtain ⟨Q,hQ,hQB⟩ := core_value_bound i hd.continuousOn
  let P := 2/D.peakWidth
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let A := 25*Q+625*P
  let B := (625 : ℝ)*10
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A*(D.profileLink i).real univ + B*(combRectangleLink i).real univ,
    add_nonneg (mul_nonneg hA measureReal_nonneg) (mul_nonneg hB measureReal_nonneg), ?_⟩
  intro removed v V hv hV hvB
  let μ := (D.profileLink i).restrict removed
  have hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100 : ℝ) (87/100) :=
    (comb_profile_ae h i).filter_mono (ae_mono (Measure.restrict_le_self (s := removed)))
  have hpeak (x : ℝ) (_ : x ∈ core i) : D.peakAt i x ∈ Icc 0 P := hpB (x-coreStart i)
  have hten : ∀ x ∈ core i, (10 : ℝ) ∈ Icc 0 10 := by norm_num
  obtain ⟨dp,hcp,hdp⟩ := schur_partner_derivative i hμ hpc.measurable hP hpeak
    (fun x _ => hasDerivAt_of_smooth hps x) hd.continuousOn hQB hv hV hvB
  obtain ⟨dr,hcr,hdr⟩ := schur_partner_derivative i (comb_rectangle_ae i)
    (p := fun _ => 10) (dp := fun _ => 0) (P := 10) (Q := 0)
    measurable_const (by norm_num) hten
    (fun x _ => hasDerivAt_const x 10) continuousOn_const (by simp) hv hV hvB
  have hmass : μ.real univ ≤ (D.profileLink i).real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
  refine ⟨dp + dr, hcp.add hcr, ?_⟩
  intro x hx
  constructor
  · apply ((hdp x hx).1.add (hdr x hx).1).congr_of_mem (fun z hz => ?_) hx
    simp only [combEliminatedKernel, add_mul]
    exact integral_add (comb_schur_mul_integrable i hμ hpc.measurable hv hpeak hvB hz)
      (comb_schur_mul_integrable i (comb_rectangle_ae i) measurable_const hv hten hvB hz)
  · simp only [Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    apply add_le_add
    · exact (hdp x hx).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hA) hV)
    · simpa only [B, mul_zero, zero_add] using (hdr x hx).2

#print axioms comb_eliminated_partner_derivative

end

end GW.LEANFULLC
