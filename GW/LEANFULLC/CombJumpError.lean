import GW.LEANFULLC.CombRegularizedBounds
import GW.LEANFULLC.CombPopulationRow
import GW.LEANFULLC.JumpSmoothingError

/-! The singular-row approximation in S10.2 on a physical core. -/

open MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

noncomputable section

open LEANANC (rowMeasure ae_mem_interval)
private abbrev I := LEANANC.unitInterval

open private core_integral_affine from GW.LEANFULLC.CombResolvent
open private comb_weight_bounds comb_weight_continuous from GW.LEANFULLC.CombRegularized

/-- Restoring the unregularized denominator and replacing a core test by
a close Lipschitz approximation incurs the stated logarithmic cost.
Only the values on the core enter the estimate. -/
theorem comb_core_jump_error {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {u v : ℝ → ℝ} {ε : ℝ} {L : ℝ≥0} (hε : 0 < ε) (hε₁ : ε ≤ 1/10)
    (hu : LipschitzOnWith L u (core i)) (hv : LipschitzOnWith L v (core i))
    (hclose : ∀ x ∈ core i, |u x-v x| ≤ (L:ℝ)*ε) {x : ℝ} (hx : x ∈ core i) :
    |(∫ y, combInternalComponent D i (x,y) * ((u x-u y)/|x-y|) ∂combCoreLaw i) -
      (∫ y, combCoreWeight D i x y * ((v x-v y)/(|x-y|+ε)) ∂combCoreLaw i)| ≤
      6 * D.kappa * L * ε * Real.log (1/ε) := by
  let T := fun s : ℝ => coreStart i+(1/10:ℝ)*s
  let X := 10*(x-coreStart i)
  have hX : X ∈ I := by
    change 0 ≤ X ∧ X ≤ 1
    change coreStart i ≤ x ∧ x ≤ coreStart i+1/10 at hx
    dsimp [X]
    constructor <;> linarith only [hx.1,hx.2]
  have hTX : T X = x := by dsimp [T,X]; ring
  have hT : MapsTo T I (core i) := by
    intro s hs
    change 0 ≤ s ∧ s ≤ 1 at hs
    change coreStart i ≤ T s ∧ T s ≤ coreStart i+1/10
    dsimp [T]
    constructor <;> linarith only [hs.1,hs.2]
  let K : ℝ≥0 := L/10
  have hKr : (K : ℝ) = (L : ℝ)/10 := by simp [K]
  have hTL : LipschitzWith (1/10) T := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq, show T s-T t = (1/10:ℝ)*(s-t) by dsimp [T]; ring,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/10)]
    norm_num
  have huT : LipschitzOnWith K (u ∘ T) I := by
    simpa only [K,div_eq_mul_inv,one_mul] using hu.comp hTL.lipschitzOnWith hT
  have hvT : LipschitzOnWith K (v ∘ T) I := by
    simpa only [K,div_eq_mul_inv,one_mul] using hv.comp hTL.lipschitzOnWith hT
  obtain ⟨u',hu',hue⟩ := huT.extend_real
  obtain ⟨v',hv',hve⟩ := hvT.extend_real
  let w := fun t => combCoreWeight D i x (T t)
  have hm : Measurable w := (comb_weight_continuous h i).measurable.comp
    (measurable_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)).measurable)
  have hw (y : ℝ) (_ : y ∈ I) : |w y| ≤ D.kappa := by
    have hb := comb_weight_bounds h i x (T y)
    exact (abs_of_nonneg hb.1).trans_le hb.2
  have he : 0 < 10*ε := by positivity
  have he₁ : 10*ε ≤ 1 := by linarith only [hε₁]
  have hclose' (y) (hy : y ∈ I) : |u' y-v' y| ≤ (K:ℝ)*(10*ε) := by
    rw [← hue hy, ← hve hy, hKr]
    change |u (T y)-v (T y)| ≤ ((L:ℝ)/10)*(10*ε)
    rw [show ((L:ℝ)/10)*(10*ε) = (L:ℝ)*ε by ring]
    exact hclose (T y) (hT hy)
  have hk := (comb_kappa_pos h).le
  have hb := rough_jump_smoothing_error hX he he₁ hk hm hw hv' hu' hclose'
  have hi (a : ℝ → ℝ) (a' : ℝ → ℝ) (ha : EqOn (a ∘ T) a' I) (δ : ℝ) :
      (∫ y, combCoreWeight D i x y * ((a x-a y)/(|x-y|+δ)) ∂combCoreLaw i) =
        ∫ y, w y * ((a' X-a' y)/(|X-y|+10*δ)) ∂rowMeasure := by
    rw [core_integral_affine, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_mem_interval] with y hy
    have hd : |x-T y|+δ = (1/10:ℝ)*(|X-y|+10*δ) := by
      rw [← hTX, show T X-T y = (1/10:ℝ)*(X-y) by dsimp [T]; ring,
        abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/10)]
      ring
    have hxe : a' X = a x := (ha hX).symm.trans (by simp [hTX])
    rw [hxe, ← ha hy, hd, div_mul_eq_div_div]
    change (1/10:ℝ) * (w y * ((a x-a (T y))/(1/10)/(|X-y|+10*δ))) = _
    simp only [Function.comp_apply]
    ring
  have hzero :
      (∫ y, combInternalComponent D i (x,y) * ((u x-u y)/|x-y|) ∂combCoreLaw i) =
        ∫ y, w y * ((u' X-u' y)/|X-y|) ∂rowMeasure := by
    simpa only [combInternalComponent,combCoreWeight,mul_assoc,mul_zero,add_zero] using hi u u' hue 0
  rw [hzero, hi v v' hve ε]
  have hlog : Real.log (2/(10*ε)) ≤ Real.log (1/ε) := by
    apply Real.log_le_log (by positivity)
    apply (div_le_div_iff₀ he hε).2
    linarith only [hε]
  refine hb.trans ?_
  rw [hKr]
  calc
    _ ≤ 6 * D.kappa * ((L:ℝ)/10) * (10*ε) * Real.log (1/ε) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

#print axioms comb_core_jump_error

end

end GW.LEANFULLC
