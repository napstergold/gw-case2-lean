import GW.LEANFULLC.CombRegularizedBounds

/-! Comparison, uniqueness on the core, and the signed mass bound for
the actual regularized inverse. -/

open MeasureTheory Set

namespace GW.LEANFULLC

open private comb_regularized_difference_integrable from GW.LEANFULLC.CombRegularizedBounds

private theorem comb_regularized_apply_linear {D : CombDesign} (h : D.allowed) (i : Fin 3)
    (removed : Set ℝ) {ε : ℝ} (hε : 0 < ε)
    {v w : ℝ → ℝ} (hv : Continuous v) (hw : Continuous w)
    (a b : ℝ) {x : ℝ} (hx : x ∈ core i) :
    combRegularizedApply D i removed ε (fun y => a*v y+b*w y) x =
      a*combRegularizedApply D i removed ε v x + b*combRegularizedApply D i removed ε w x := by
  let K := combRegularizedKernel D i removed ε x
  let f := fun y => K y*(v x-v y)
  let g := fun y => K y*(w x-w y)
  have hf : Integrable f (combCoreLaw i) :=
    (comb_regularized_difference_integrable h i removed hε hv).2 x hx
  have hg : Integrable g (combCoreLaw i) :=
    (comb_regularized_difference_integrable h i removed hε hw).2 x hx
  have hlin : (fun y => K y*((a*v x+b*w x)-(a*v y+b*w y))) = fun y => a*f y+b*g y := by
    funext y
    dsimp [f,g]
    ring
  let β := combCoreMargin D i removed x
  change β*(a*v x+b*w x) + (∫ y, K y*((a*v x+b*w x)-(a*v y+b*w y)) ∂combCoreLaw i) =
    a*(β*v x + (∫ y, f y ∂combCoreLaw i)) + b*(β*w x + (∫ y, g y ∂combCoreLaw i))
  rw [hlin,integral_add (hf.const_mul a) (hg.const_mul b),integral_const_mul,integral_const_mul]
  ring

theorem comb_regularized_inverse_unique {D : CombDesign} (h : D.allowed) (i : Fin 3)
    (removed : Set ℝ) {ε : ℝ} (hε : 0 < ε) {g v w : ℝ → ℝ}
    (hv : Continuous v) (hw : Continuous w)
    (hev : ∀ x ∈ core i, g x = combRegularizedApply D i removed ε v x)
    (hew : ∀ x ∈ core i, g x = combRegularizedApply D i removed ε w x) :
    EqOn v w (core i) := by
  have heq (x : ℝ) (hx : x ∈ core i) :
      (0:ℝ) = combRegularizedApply D i removed ε (fun y => 1*v y+(-1)*w y) x := by
    rw [comb_regularized_apply_linear h i removed hε hv hw 1 (-1) hx,← hev x hx,← hew x hx]
    ring
  have hcont : Continuous (fun y => (1:ℝ)*v y+(-1)*w y) :=
    (continuous_const.mul hv).add (continuous_const.mul hw)
  intro x hx
  have hb := comb_regularized_inverse_maximum h i removed hε (A := 0) (by norm_num)
    (g := fun _ => 0) (by simp) hcont.continuousOn heq x hx
  have hz := abs_eq_zero.mp (le_antisymm (hb.trans_eq (mul_zero _)) (abs_nonneg _))
  linarith only [hz]

theorem comb_regularized_inverse_signed_mass {D : CombDesign} (h : D.allowed) (i : Fin 3)
    (removed : Set ℝ) {ε : ℝ} (hε : 0 < ε) {g v : ℝ → ℝ}
    (hg : ContinuousOn g (core i)) (hv : Continuous v)
    (hev : ∀ x ∈ core i, g x = combRegularizedApply D i removed ε v x) :
    (∫ x, |v x| ∂combCoreLaw i) ≤ 50*(∫ x, |g x| ∂combCoreLaw i) := by
  obtain ⟨w,hw,hew⟩ := comb_regularized_resolvent h i removed hε hg.abs
  obtain ⟨_,_,hm⟩ := comb_regularized_inverse_mass_minimum h i
  obtain ⟨_,hwMass,_⟩ := hm removed hε (fun x _ => abs_nonneg (g x)) hw hew
  have hcompare (a : ℝ) (ha : |a| ≤ 1) (x : ℝ) (hx : x ∈ core i) :
      0 ≤ w x+a*v x := by
    have hEq (y : ℝ) (hy : y ∈ core i) :
        |g y|+a*g y = combRegularizedApply D i removed ε (fun z => 1*w z+a*v z) y := by
      rw [comb_regularized_apply_linear h i removed hε hw hv 1 a hy,← hew y hy,← hev y hy,one_mul]
    have hforcing (y : ℝ) (_ : y ∈ core i) : 0 ≤ |g y|+a*g y := by
      have hd : |a*g y| ≤ |g y| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) ha
      linarith only [neg_le_abs (a*g y),hd]
    have hcont : Continuous (fun y => (1:ℝ)*w y+a*v y) :=
      (continuous_const.mul hw).add (continuous_const.mul hv)
    simpa only [one_mul] using (hm removed hε hforcing hcont hEq).1 x hx
  have habs (x : ℝ) (hx : x ∈ core i) : |v x| ≤ w x := by
    have hlo := hcompare 1 (by norm_num) x hx
    have hhi := hcompare (-1) (by norm_num) x hx
    exact abs_le.mpr ⟨by linarith only [hlo],by linarith only [hhi]⟩
  have hvi : Integrable (fun x => |v x|) (combCoreLaw i) := hv.abs.continuousOn.integrableOn_Icc
  have hwi : Integrable w (combCoreLaw i) := hw.continuousOn.integrableOn_Icc
  exact (integral_mono_ae hvi hwi ((comb_core_ae i).mono habs)).trans hwMass

end GW.LEANFULLC
