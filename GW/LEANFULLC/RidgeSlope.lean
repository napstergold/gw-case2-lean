import GW.LEANFULLC.MeasurableResolvent
import GW.LEANANC.Derivative

/-! Differentiation of the rough ridge equation in its smoothed coordinate. -/

open Set MeasureTheory Filter
open scoped NNReal Topology

namespace GW.LEANFULLC

open LEANANC
private abbrev I := LEANANC.unitInterval
open private applyKernel_one from GW.LEANANC.Anchor

private theorem bounded_row_integrable {k : ℝ → ℝ} {M : ℝ}
    (hk : AEMeasurable k rowMeasure) (hM : ∀ᵐ v ∂rowMeasure, |k v| ≤ M) :
    Integrable k rowMeasure :=
  (integrable_const M).mono' hk.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hM)

/-- Differentiate the partner integral. The uniform row bound controls the
slope off the diagonal, including in the limit at the two endpoints. -/
private theorem ridge_apply_derivative
    {w dw : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {ε : ℝ} {A B L : ℝ≥0}
    (hε : 0 < ε) (hf : ContinuousOn f I)
    (hm : ∀ x ∈ I, AEMeasurable (w x) rowMeasure)
    (hdm : ∀ x ∈ I, AEMeasurable (dw x) rowMeasure)
    (hw : ∀ x ∈ I, ∀ v ∈ I, |w x v| ≤ (A : ℝ))
    (hdb : ∀ x ∈ I, ∀ v ∈ I, |dw x v| ≤ (B : ℝ))
    (hl : ∀ v ∈ I, LipschitzOnWith L (fun x => w x v) I)
    (hd : ∀ x ∈ I, ∀ v ∈ I, HasDerivWithinAt (fun y => w y v) (dw x v) I x)
    (hdc : ∀ v ∈ I, ContinuousOn (fun x => dw x v) I) :
    ContinuousOn (applyKernel (ridgeKernelSlope ε w dw) f) I ∧
      (∀ x ∈ I, HasDerivWithinAt (applyKernel (ridgeKernel ε w) f)
        (applyKernel (ridgeKernelSlope ε w dw) f x) I x) ∧
      (∀ x ∈ I, Integrable (fun v => ridgeKernel ε w x v * f v) rowMeasure) ∧
      (∀ x ∈ I, Integrable (fun v => ridgeKernelSlope ε w dw x v * f v) rowMeasure) := by
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hf.abs
  have hpos (x v : ℝ) : 0 < |x-v|+ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  have hdist (x : ℝ) : Continuous (fun v : ℝ => |x-v|+ε) :=
    (continuous_const.sub continuous_id).abs.add continuous_const
  have hfm : AEMeasurable f rowMeasure := hf.integrableOn_Icc.aemeasurable
  have hmq (x : ℝ) (hx : x ∈ I) : AEMeasurable (ridgeKernel ε w x) rowMeasure :=
    (hm x hx).div (hdist x).measurable.aemeasurable
  have hmd (x : ℝ) (hx : x ∈ I) : AEMeasurable (ridgeKernelSlope ε w dw x) rowMeasure :=
    (((hdm x hx).mul (hdist x).measurable.aemeasurable).sub
      ((hm x hx).mul (measurable_distance_sign x).aemeasurable)).div
        ((hdist x).pow 2).measurable.aemeasurable
  have hD (x : ℝ) (hx : x ∈ I) (v : ℝ) (hv : v ∈ I) :
      |ridgeKernelSlope ε w dw x v| ≤ (B : ℝ)/ε + (A : ℝ)/ε^2 := by
    set d := |x-v|+ε
    have hp : 0 < d := hpos x v
    have he : ε ≤ d := le_add_of_nonneg_left (abs_nonneg _)
    have hh : ridgeKernelSlope ε w dw x v =
        dw x v / d - w x v * (SignType.sign (x-v) : ℝ) / d^2 := by
      unfold ridgeKernelSlope
      change (dw x v * d - w x v * (SignType.sign (x-v) : ℝ)) / d^2 = _
      field_simp [hp.ne']
      ring
    rw [hh]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_mul, abs_of_pos hp, abs_of_pos (pow_pos hp 2)]
    apply add_le_add
    · exact (div_le_div_of_nonneg_right (hdb x hx v hv) hp.le).trans
        (div_le_div_of_nonneg_left B.coe_nonneg hε he)
    · apply (div_le_div_of_nonneg_right _ (sq_nonneg d)).trans
        (div_le_div_of_nonneg_left A.coe_nonneg (sq_pos_of_pos hε)
          (pow_le_pow_left₀ hε.le he 2))
      simpa using mul_le_mul (hw x hx v hv) (abs_sign_le_one (x-v)) (abs_nonneg _) A.coe_nonneg
  have hC (x : ℝ) (hx : x ∈ I) (v : ℝ) (hv : v ∈ I) (hne : v ≠ x) :
      ContinuousWithinAt (fun y => ridgeKernelSlope ε w dw y v) I x := by
    have hdist' : Continuous (fun y : ℝ => |y-v|+ε) :=
      (continuous_id.sub continuous_const).abs.add continuous_const
    exact ((((hdc v hv).continuousWithinAt hx).mul hdist'.continuousWithinAt).sub
      (((hl v hv).continuousOn x hx).mul (continuousAt_distance_sign hne.symm).continuousWithinAt)).div
        (hdist'.pow 2).continuousWithinAt (pow_ne_zero _ (hpos x v).ne')
  have hiK (y) (hy : y ∈ I) : Integrable (fun v => ridgeKernel ε w y v * f v) rowMeasure := by
    refine bounded_row_integrable ((hmq y hy).mul hfm) (M := ((A : ℝ)/ε)*|f r|)
      (ae_mem_interval.mono fun v hv => ?_)
    change |ridgeKernel ε w y v * f v| ≤ _
    rw [abs_mul, ridgeKernel, abs_div, abs_of_pos (hpos y v)]
    exact mul_le_mul
      ((div_le_div_of_nonneg_right (hw y hy v hv) (hpos y v).le).trans
        (div_le_div_of_nonneg_left A.coe_nonneg hε (le_add_of_nonneg_left (abs_nonneg _))))
      (hmax hv) (abs_nonneg _) (by positivity)
  have hboundD (x) (hx : x ∈ I) : ∀ᵐ v ∂rowMeasure,
      |ridgeKernelSlope ε w dw x v * f v| ≤ ((B : ℝ)/ε + A/ε^2) * |f r| :=
    ae_mem_interval.mono fun v hv => by
      rw [abs_mul]
      exact mul_le_mul (hD x hx v hv) (hmax hv) (abs_nonneg _) (by positivity)
  refine ⟨?_, ?_, hiK, fun x hx => bounded_row_integrable ((hmd x hx).mul hfm) (hboundD x hx)⟩
  · refine continuousOn_row_integral (M := ((B : ℝ)/ε + A/ε^2) * |f r|) ?_ ?_ ?_
    · exact fun x hx => ((hmd x hx).mul hfm).aestronglyMeasurable
    · exact fun x hx => by simpa only [Real.norm_eq_abs] using hboundD x hx
    · exact fun x hx => (ae_mem_interval.and (ae_off_diagonal x)).mono fun v hv =>
        (hC x hx v hv.1 hv.2).mul_const _
  · intro x hx
    refine hasDerivWithinAt_row_integral
      (L := Real.nnabs ((L : ℝ)/ε + A/ε^2) * Real.nnabs (f r)) hx hiK ?_ ?_
    · filter_upwards [ae_mem_interval] with v hv
      have hh := lipschitzOnWith_ridgeKernel hε (fun y hy => hw y hy v hv) (hl v hv)
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      rw [Real.dist_eq, ← sub_mul, abs_mul, NNReal.coe_mul, Real.coe_nnabs]
      calc
        _ ≤ (↑(Real.nnabs ((L : ℝ)/ε + A/ε^2)) * dist y z) * |f r| :=
          mul_le_mul (by simpa only [Real.dist_eq] using hh.dist_le_mul y hy z hz)
            (hmax hv) (abs_nonneg _) (by positivity)
        _ = _ := by simp only [Real.coe_nnabs]; ring
    · filter_upwards [ae_mem_interval, ae_off_diagonal x] with v hv hne
      exact (hasDerivWithinAt_ridgeKernel hε hne.symm (hd x hx v hv)).mul_const _

/-- The continuous solution to the regularized equation has a continuous
within-interval derivative. The original partner coordinate remains measurable. -/
theorem measurable_ridge_solution_derivative
    {w dw : ℝ → ℝ → ℝ} {β β' g g' f : ℝ → ℝ} {ε τ : ℝ} {A B L : ℝ≥0}
    (hε : 0 < ε) (hτ : 0 < τ) (hβ : ∀ x ∈ I, 0 ≤ β x) (hf : ContinuousOn f I)
    (hβ' : ∀ x ∈ I, HasDerivWithinAt β (β' x) I x)
    (hg' : ∀ x ∈ I, HasDerivWithinAt g (g' x) I x)
    (hcβ' : ContinuousOn β' I) (hcg' : ContinuousOn g' I)
    (hm : ∀ x ∈ I, AEMeasurable (w x) rowMeasure)
    (hdm : ∀ x ∈ I, AEMeasurable (dw x) rowMeasure)
    (hw : ∀ x ∈ I, ∀ v ∈ I, w x v ∈ Icc (0 : ℝ) A)
    (hdb : ∀ x ∈ I, ∀ v ∈ I, |dw x v| ≤ (B : ℝ))
    (hl : ∀ v ∈ I, LipschitzOnWith L (fun x => w x v) I)
    (hd : ∀ x ∈ I, ∀ v ∈ I, HasDerivWithinAt (fun y => w y v) (dw x v) I x)
    (hdc : ∀ v ∈ I, ContinuousOn (fun x => dw x v) I)
    (heq : ∀ x ∈ I, g x = (τ + β x) * f x +
      ∫ v, w x v * ((f x-f v)/(|x-v|+ε)) ∂rowMeasure) :
    ∃ b : ℝ → ℝ, ContinuousOn b I ∧ ∀ x ∈ I, HasDerivWithinAt f (b x) I x := by
  let K := ridgeKernel ε w
  let D := ridgeKernelSlope ε w dw
  have hpos (x v : ℝ) : 0 < |x-v|+ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  have hb (x) (hx : x ∈ I) (v) (hv : v ∈ I) : |w x v| ≤ (A : ℝ) := by
    rw [abs_of_nonneg (hw x hx v hv).1]
    exact (hw x hx v hv).2
  have hrow {u : ℝ → ℝ} (hu : ContinuousOn u I) :=
    ridge_apply_derivative hε hu hm hdm hb hdb hl hd hdc
  obtain ⟨hf_c,hf_d,hfi,_⟩ := hrow hf
  obtain ⟨hM_c,hM_d,hMi,_⟩ := hrow (continuousOn_const (c := (1 : ℝ)))
  change ContinuousOn (applyKernel D f) I at hf_c
  change ∀ x ∈ I, HasDerivWithinAt (applyKernel K f) (applyKernel D f x) I x at hf_d
  simp only [applyKernel_one] at hM_c hM_d
  have hden (x) (hx : x ∈ I) : 0 < denominator K β τ x := by
    have hn : 0 ≤ mass K x := integral_nonneg_of_ae (ae_mem_interval.mono fun v hv =>
      div_nonneg (hw x hx v hv).1 (hpos x v).le)
    unfold denominator
    linarith [hβ x hx]
  have heq' (x) (hx : x ∈ I) : denominator K β τ x * f x = g x + applyKernel K f x := by
    have hi : Integrable (K x) rowMeasure := by
      simpa only [mul_one] using hMi x hx
    have hj := hfi x hx
    have hId : (∫ v, w x v * ((f x-f v)/(|x-v|+ε)) ∂rowMeasure) =
        mass K x * f x - applyKernel K f x := by
      calc
        _ = ∫ v, K x v * f x - K x v * f v ∂rowMeasure := by
          apply integral_congr_ae
          exact ae_of_all _ fun v => by simp only [K, ridgeKernel, div_eq_mul_inv]; ring
        _ = _ := by rw [integral_sub (hi.mul_const _) hj, integral_mul_const]; rfl
    rw [heq x hx, hId, denominator]
    ring
  have hden' (x) (hx : x ∈ I) : HasDerivWithinAt (denominator K β τ)
      (β' x + mass D x) I x := ((hβ' x hx).add_const τ).add (hM_d x hx)
  have hnum' (x) (hx : x ∈ I) : HasDerivWithinAt (fun y => g y + applyKernel K f y)
      (g' x + applyKernel D f x) I x := (hg' x hx).add (hf_d x hx)
  have hcd : ContinuousOn (denominator K β τ) I := fun x hx => (hden' x hx).continuousWithinAt
  have hcn : ContinuousOn (fun y => g y + applyKernel K f y) I :=
    fun x hx => (hnum' x hx).continuousWithinAt
  refine ⟨_, (((hcg'.add hf_c).mul hcd).sub (hcn.mul (hcβ'.add hM_c))).div
    (hcd.pow 2) (fun x hx => pow_ne_zero _ (hden x hx).ne'), ?_⟩
  intro x hx
  exact ((hnum' x hx).div (hden' x hx) (hden x hx).ne').congr_of_mem
    (fun y hy => (eq_div_iff (hden y hy).ne').mpr (by rw [mul_comm, heq' y hy])) hx

#print axioms measurable_ridge_solution_derivative

end GW.LEANFULLC
