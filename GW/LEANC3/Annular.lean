import GW.LEANTILT2.Annular
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

open Set MeasureTheory
open scoped Interval

namespace GW.LEANC3

/-- Integrate the two fitted-to-true replacements on a separated annular
band. The local measure contributes only its length. The two remaining
one-dimensional budgets can use different bounds on the inner and outer
bands of the buffer. The same statement works for either orientation. -/
theorem remote_band_replacement
    (window remote : Measure ℝ) [IsFiniteMeasure window] [IsFiniteMeasure remote]
    {K gFit gTrue : ℝ × ℝ → ℝ} {e a b d : ℝ → ℝ} {C Δ δ M : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hK : ∀ᵐ p ∂window.prod remote, |K p| ≤ C)
    (hlocal : ∀ᵐ p ∂window.prod remote, |e p.1| ≤ Δ)
    (ha : ∀ᵐ p ∂window.prod remote, |a p.1 - b p.1| ≤ δ)
    (hb : ∀ᵐ p ∂window.prod remote, |b p.1| ≤ M)
    (hgap : ∀ᵐ p ∂window.prod remote, 0 < d p.2 ∧ d p.2 ≤ gFit p ∧ d p.2 ≤ gTrue p)
    (hshift : ∀ᵐ p ∂window.prod remote, |gFit p - gTrue p| ≤ Δ + |e p.2|)
    (hlin : Integrable (fun v => (Δ+|e v|) / d v) remote)
    (hquad : Integrable (fun v => ((Δ+|e v|) / d v)^2) remote) :
    |∫ p, K p * (e p.1 - e p.2) * (a p.1 / gFit p - b p.1 / gTrue p) ∂window.prod remote| ≤
      window.real univ * C *
        (δ * (∫ v, (Δ+|e v|) / d v ∂remote) + M * ∫ v, ((Δ+|e v|) / d v)^2 ∂remote) := by
  let r (v : ℝ) := (Δ+|e v|) / d v
  let budget (v : ℝ) := C * (δ * r v + M * r v ^ 2)
  have hi : Integrable budget remote :=
    ((hlin.const_mul δ).add (hquad.const_mul M)).const_mul C
  have hip : Integrable (fun p : ℝ × ℝ => budget p.2) (window.prod remote) := by
    simpa only [one_mul] using (integrable_const (μ := window) (1 : ℝ)).mul_prod hi
  have hp : ∀ᵐ p ∂window.prod remote,
      ‖K p * (e p.1 - e p.2) * (a p.1 / gFit p - b p.1 / gTrue p)‖ ≤ budget p.2 := by
    filter_upwards [hK, hlocal, ha, hb, hgap, hshift] with p hpK he hpa hpb hd hs
    rcases hd with ⟨hd,hdf,hdt⟩
    have hf := hd.trans_le hdf
    have ht := hd.trans_le hdt
    have he' : |e p.1 - e p.2| ≤ Δ + |e p.2| := by
      have htri := abs_sub_le (e p.1) 0 (e p.2)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      exact htri.trans (add_le_add_right he _)
    have hE : 0 ≤ Δ + |e p.2| := (abs_nonneg _).trans he'
    have hden : d p.2 * d p.2 ≤ gFit p * gTrue p := by gcongr
    have hlin' : δ / gFit p ≤ δ / d p.2 := div_le_div_of_nonneg_left hδ hd hdf
    have hquad' : M * (Δ+|e p.2|) / (gFit p * gTrue p) ≤
        M * (Δ+|e p.2|) / (d p.2*d p.2) :=
      div_le_div_of_nonneg_left (mul_nonneg hM hE) (mul_pos hd hd) hden
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul]
    calc
      _ ≤ C * ((Δ + |e p.2|) * |a p.1 / gFit p - b p.1 / gTrue p|) :=
        mul_le_mul hpK (mul_le_mul_of_nonneg_right he' (abs_nonneg _)) (by positivity) hC
      _ ≤ C * ((Δ+|e p.2|) *
          (δ / gFit p + M * (Δ+|e p.2|) / (gFit p*gTrue p))) := by
        apply mul_le_mul_of_nonneg_left _ hC
        simpa only [abs_mul, abs_of_nonneg hE] using
          LEANTILT2.remote_score_replacement hf ht hpb hpa hs hE
      _ ≤ C * ((Δ+|e p.2|) *
          (δ / d p.2 + M * (Δ+|e p.2|) / (d p.2*d p.2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hlin' hquad') hE) hC
      _ = budget p.2 := by dsimp only [budget,r]; ring
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hip hp).trans_eq ?_
  rw [integral_prod _ hip]
  simp only [integral_const, smul_eq_mul]
  change window.real univ * (∫ v, C * (δ * r v + M * r v ^ 2) ∂remote) = _
  rw [integral_const_mul, integral_add (show Integrable (fun v => δ * r v) remote from hlin.const_mul δ)
    (show Integrable (fun v => M * r v ^ 2) remote from hquad.const_mul M),
    integral_const_mul, integral_const_mul]
  exact (mul_assoc _ _ _).symm

private theorem integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hi : IntervalIntegrable (fun d : ℝ => (d⁻¹)^2) volume a b) :
    (∫ d in a..b, (d⁻¹)^2) = a⁻¹-b⁻¹ := by
  have hderiv (d : ℝ) (hd : d ∈ [[a,b]]) :
      HasDerivAt (fun d => -d⁻¹) ((d⁻¹)^2) d := by
    rw [uIcc_of_le hab] at hd
    simpa only [inv_pow, neg_neg] using (hasDerivAt_inv (ha.trans_le hd.1).ne').neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
  ring

/-- On a band with a pointwise fit bound, the linear budget costs the
logarithmic width and the quadratic budget costs the inverse inner radius.
Use E = Δ before the buffer and the coarse fit error for the outer
quadratic budget. -/
theorem radial_replacement_budgets
    {e : ℝ → ℝ} {a b Δ E : ℝ} (ha : 0 < a) (hab : a ≤ b) (hΔ : 0 ≤ Δ)
    (he : ∀ d ∈ Icc a b, |e d| ≤ E)
    (hi : IntervalIntegrable (fun d => (Δ+|e d|)/d) volume a b)
    (hi₂ : IntervalIntegrable (fun d => ((Δ+|e d|)/d)^2) volume a b) :
    (∫ d in a..b, (Δ+|e d|)/d) ≤ (Δ+E)*Real.log (b/a) ∧
    (∫ d in a..b, ((Δ+|e d|)/d)^2) ≤ (Δ+E)^2/a := by
  have hE : 0 ≤ E := (abs_nonneg _).trans (he a ⟨le_rfl,hab⟩)
  have hc : ContinuousOn (fun d : ℝ => d⁻¹) [[a,b]] := by
    apply continuousOn_id.inv₀
    rw [uIcc_of_le hab]
    exact fun d hd => (ha.trans_le hd.1).ne'
  have hint := hc.intervalIntegrable (μ := volume)
  have hqint := (hc.pow 2).intervalIntegrable (μ := volume)
  constructor
  · rw [← integral_inv_of_pos ha (ha.trans_le hab), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hi (hint.const_mul _) ?_
    intro d hd
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (add_le_add_left (he d hd) Δ) (ha.trans_le hd.1).le
  · calc
      _ ≤ ∫ d in a..b, (Δ+E)^2 * (d⁻¹)^2 := by
        refine intervalIntegral.integral_mono_on hab hi₂ (hqint.const_mul _) ?_
        intro d hd
        rw [← mul_pow, ← div_eq_mul_inv]
        exact pow_le_pow_left₀ (div_nonneg (by positivity) (ha.trans_le hd.1).le)
          (div_le_div_of_nonneg_right (add_le_add_left (he d hd) Δ) (ha.trans_le hd.1).le) 2
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, integral_inv_sq ha hab hqint, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (ha.trans_le hab).le)) (sq_nonneg _)

/-- The outer buffer uses the integrated squared fit error for the linear
replacement. This retains an inverse square root of the buffer radius. -/
theorem radial_error_l2 {e : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (he : MemLp e 2 (volume.restrict (Ioc a b))) :
    (∫ d in a..b, |e d|/d) ≤
      Real.sqrt (∫ d in a..b, (e d)^2) / Real.sqrt a := by
  let ν := volume.restrict (Ioc a b)
  have hc : ContinuousOn (fun d : ℝ => d⁻¹) [[a,b]] := by
    apply continuousOn_id.inv₀
    rw [uIcc_of_le hab]
    exact fun d hd => (ha.trans_le hd.1).ne'
  have hi := (hc.pow 2).intervalIntegrable (μ := volume)
  have hd : MemLp (fun d : ℝ => d⁻¹) 2 ν :=
    (memLp_two_iff_integrable_sq (measurable_inv.aestronglyMeasurable)).mpr hi.1
  have hd₀ : 0 ≤ᵐ[ν] (fun d : ℝ => d⁻¹) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun d hd => inv_nonneg.mpr (ha.trans hd.1).le
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (ae_of_all _ fun d => abs_nonneg (e d)) hd₀
    (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using he.norm)
    (by simpa only [ENNReal.ofReal_ofNat] using hd)
  have hcalc : (∫ d : ℝ, (d⁻¹)^2 ∂ν) = a⁻¹-b⁻¹ := by
    rw [← intervalIntegral.integral_of_le hab]
    exact integral_inv_sq ha hab hi
  simp only [intervalIntegral.integral_of_le hab, div_eq_mul_inv]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, sq_abs, hcalc] at hCS
  refine hCS.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt (sub_le_self _ (inv_nonneg.mpr (ha.trans_le hab).le))

#print axioms radial_error_l2
#print axioms radial_replacement_budgets
#print axioms remote_band_replacement

end GW.LEANC3
