import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inverse

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANMIX

/-- Pushing the adjacent-pair measure forward by the CDF in both coordinates
multiplies the old density at the inverse pair by the two inverse derivatives.
Here `s` is the quantile triangle and `Q` is the inverse CDF on its coordinates. -/
theorem adjacent_density_quantile_map {F Q q : ℝ → ℝ} {s : Set (ℝ × ℝ)}
    {k : ℝ × ℝ → ℝ≥0∞} (hs : MeasurableSet s) (hF : Measurable F)
    (hQ : ∀ x ∈ s, HasDerivAt Q (q x.1) x.1 ∧ HasDerivAt Q (q x.2) x.2)
    (hInv : ∀ x ∈ s, Prod.map F F (Prod.map Q Q x) = x) :
    (((volume : Measure (ℝ × ℝ)).restrict (Prod.map Q Q '' s)).withDensity k).map
        (Prod.map F F) =
      (volume.restrict s).withDensity
        (fun x => ENNReal.ofReal |q x.1 * q x.2| * k (Prod.map Q Q x)) := by
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let D (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight (q x.1)).prodMap ((1 : ℝ →L[ℝ] ℝ).smulRight (q x.2))
  have hD (x : ℝ × ℝ) (hx : x ∈ s) :
      HasFDerivWithinAt (Prod.map Q Q) (D x) s x :=
    (HasFDerivAt.prodMap x (hQ x hx).1.hasFDerivAt (hQ x hx).2.hasFDerivAt).hasFDerivWithinAt
  have hinj : InjOn (Prod.map Q Q) s := by
    intro x hx y hy hxy
    simpa only [hInv x hx, hInv y hy] using congrArg (Prod.map F F) hxy
  have hdet (x : ℝ × ℝ) : (D x).det = q x.1 * q x.2 := by
    simp [D, ContinuousLinearMap.det, LinearMap.det_prodMap]
  have hmap : Measurable (Prod.map F F) := (hF.comp measurable_fst).prodMk (hF.comp measurable_snd)
  ext a ha
  rw [Measure.map_apply hmap ha, withDensity_apply _ (hmap ha), withDensity_apply _ ha,
    Measure.restrict_restrict (hmap ha), Measure.restrict_restrict ha]
  have himage : Prod.map F F ⁻¹' a ∩ Prod.map Q Q '' s = Prod.map Q Q '' (a ∩ s) := by
    ext z
    constructor
    · rintro ⟨hz, x, hx, rfl⟩
      exact ⟨x, ⟨by simpa only [mem_preimage, hInv x hx] using hz, hx⟩, rfl⟩
    · rintro ⟨x, ⟨hxa, hxs⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, hInv x hxs] using hxa, ⟨x, hxs, rfl⟩⟩
  rw [himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (ha.inter hs)
    (fun x hx => (hD x hx.2).mono inter_subset_right) (hinj.mono inter_subset_right) k]
  simp only [hdet]

/-- Quantile change on the open ordered triangle. The Jacobian uses the
original event density evaluated at the two inverse coordinates. -/
theorem adjacent_density_in_quantiles {F Q f : ℝ → ℝ}
    {k : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F)
    (hInv : ∀ y ∈ Ioo (0 : ℝ) 1, F (Q y) = y)
    (hQ : ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousAt Q y)
    (hf : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f (Q y)) (Q y) ∧ 0 < f (Q y)) :
    let triangle : Set (ℝ × ℝ) := {x | x.1 ∈ Ioo 0 1 ∧ x.2 ∈ Ioo 0 1 ∧ x.1 < x.2}
    (((volume : Measure (ℝ × ℝ)).restrict (Prod.map Q Q '' triangle)).withDensity k).map
        (Prod.map F F) =
      (volume.restrict triangle).withDensity
        (fun x => ENNReal.ofReal (1 / (f (Q x.1) * f (Q x.2))) * k (Prod.map Q Q x)) := by
  intro triangle
  have hs : MeasurableSet triangle :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hderiv (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt Q (f (Q y))⁻¹ y := by
    have hnear : ∀ᶠ z in 𝓝 y, z ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hy
    exact HasDerivAt.of_local_left_inverse (hQ y hy) (hf y hy).1 (hf y hy).2.ne'
      (hnear.mono fun _ hx => hInv _ hx)
  rw [adjacent_density_quantile_map (q := fun y => (f (Q y))⁻¹) hs hF
    (fun x hx => ⟨hderiv x.1 hx.1, hderiv x.2 hx.2.1⟩)
    (fun x hx => Prod.ext (hInv x.1 hx.1) (hInv x.2 hx.2.1))]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [abs_of_pos (mul_pos (inv_pos.mpr (hf x.1 hx.1).2) (inv_pos.mpr (hf x.2 hx.2.1).2)),
    ← mul_inv, one_div]

/-- At an interior target the two inverse derivatives in the diagonal
Jacobian give the reciprocal square of the original event density. -/
theorem diagonal_inverse_jacobian {F Q : ℝ → ℝ} {y f q : ℝ}
    (hF : HasDerivAt F f (Q y)) (hQ : HasDerivAt Q q y) (hf : 0 < f)
    (hInv : (fun x => F (Q x)) =ᶠ[𝓝 y] id) :
    |q * q| = 1 / f ^ 2 := by
  have hprod : f * q = 1 :=
    ((hF.comp y hQ).congr_of_eventuallyEq hInv.symm).unique (hasDerivAt_id y)
  have hq : q = 1 / f := (eq_div_iff hf.ne').2 (by simpa [mul_comm] using hprod)
  rw [abs_of_nonneg (mul_self_nonneg q), hq, ← pow_two, div_pow, one_pow]

end GW.LEANMIX
