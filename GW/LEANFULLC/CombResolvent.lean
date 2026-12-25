import GW.LEANFULLC.CombRegularized
import GW.LEANFULLC.MeasurableResolvent

/-! Transfer the positive contraction to a physical core and apply it
to the signed forcing in (S10.4). -/

open MeasureTheory Set
open scoped Interval

namespace GW.LEANFULLC

noncomputable section

open LEANANC (extend rowMeasure)

private abbrev I := LEANANC.unitInterval

private theorem core_integral_affine (i : Fin 3) (f : ℝ → ℝ) :
    (∫ x, f x ∂combCoreLaw i) =
      (1/10:ℝ) * ∫ s, f (coreStart i + (1/10:ℝ)*s) ∂rowMeasure := by
  rw [combCoreLaw, core, rowMeasure, LEANANC.unitInterval,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : coreStart i ≤ coreStart i+1/10),
    ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  simpa only [mul_zero,add_zero,mul_one,smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1)
      f (1/10) (coreStart i)).symm

private theorem core_resolvent (i : Fin 3)
    {β g : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {c M A : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hβ : ∀ x ∈ core i, c ≤ β x) (hcβ : ContinuousOn β (core i))
    (hcg : ContinuousOn g (core i)) (hg : ∀ x ∈ core i, |g x| ≤ A)
    (hKm : Measurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hKc : ∀ y ∈ core i, ContinuousOn (fun x => K x y) (core i))
    (hK : ∀ x ∈ core i, ∀ y ∈ core i, K x y ∈ Icc 0 M) :
    ∃ v : ℝ → ℝ, Continuous v ∧
      ∀ x ∈ core i, g x = β x * v x + ∫ y, K x y * (v x - v y) ∂combCoreLaw i := by
  let T := fun s : ℝ => coreStart i + (1/10:ℝ)*s
  let U := fun x : ℝ => 10*(x-coreStart i)
  have hTU (x : ℝ) : T (U x) = x := by dsimp [T,U]; ring
  have hUT (s : ℝ) : U (T s) = s := by dsimp [T,U]; ring
  have hT : MapsTo T I (core i) := by
    intro s hs
    change 0 ≤ s ∧ s ≤ 1 at hs
    change coreStart i ≤ T s ∧ T s ≤ coreStart i+1/10
    dsimp [T]
    constructor <;> linarith only [hs.1,hs.2]
  have hU : MapsTo U (core i) I := by
    intro x hx
    change coreStart i ≤ x ∧ x ≤ coreStart i+1/10 at hx
    change 0 ≤ U x ∧ U x ≤ 1
    dsimp [U]
    constructor <;> linarith only [hx.1,hx.2]
  have hcT : Continuous T := continuous_const.add (continuous_const.mul continuous_id)
  have hcU : Continuous U := continuous_const.mul (continuous_id.sub continuous_const)
  let s := A/c
  have hs : 0 ≤ s := div_nonneg hA hc.le
  have hsA : s*c = A := div_mul_cancel₀ A hc.ne'
  let b := fun t => β (T t)-c/2
  let G := fun t => g (T t)+s*β (T t)
  let L := fun t w => (1/10:ℝ)*K (T t) (T w)
  have hb (t) (ht : t ∈ I) : 0 ≤ b t := by
    change 0 ≤ β (T t)-c/2
    linarith only [hc,hβ _ (hT ht)]
  have hcB : ContinuousOn b I :=
    (hcβ.comp hcT.continuousOn hT).sub continuousOn_const
  have hcG : ContinuousOn G I :=
    (hcg.comp hcT.continuousOn hT).add (continuousOn_const.mul (hcβ.comp hcT.continuousOn hT))
  have hG (t) (ht : t ∈ I) : G t ∈ Icc 0 ((4*s)*b t) := by
    have hh := abs_le.mp (hg _ (hT ht))
    have hm := mul_le_mul_of_nonneg_left (hβ _ (hT ht)) hs
    change 0 ≤ g (T t)+s*β (T t) ∧ g (T t)+s*β (T t) ≤ (4*s)*(β (T t)-c/2)
    constructor <;> nlinarith only [hh.1,hh.2,hm,hsA]
  have hcL (w) (hw : w ∈ I) : ContinuousOn (fun t => L t w) I :=
    continuousOn_const.mul ((hKc _ (hT hw)).comp hcT.continuousOn hT)
  have hmL (t : ℝ) (_ : t ∈ I) : AEMeasurable (L t) rowMeasure :=
    (measurable_const.mul (hKm.comp (measurable_const.prodMk hcT.measurable))).aemeasurable
  have hL (t) (ht : t ∈ I) (w) (hw : w ∈ I) :
      L t w ∈ Icc 0 ((1/10:ℝ)*M) :=
    ⟨mul_nonneg (by norm_num) (hK _ (hT ht) _ (hT hw)).1,
      mul_le_mul_of_nonneg_left (hK _ (hT ht) _ (hT hw)).2 (by norm_num)⟩
  obtain ⟨v,_,heq⟩ := measurable_resolvent (show 0 < c/2 by positivity)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/10) hM) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hs)
      hb hcB hcG hG hcL hmL hL
  let V := fun x => extend v (U x)-s
  have hcV : Continuous V :=
    ((v.continuous.comp continuous_projIcc).comp hcU).sub continuous_const
  refine ⟨V,hcV,fun x hx => ?_⟩
  have hEq := heq (U x) (hU hx)
  have hrow : (∫ y, K x y*(V x-V y) ∂combCoreLaw i) =
      ∫ w, L (U x) w*(extend v (U x)-extend v w) ∂rowMeasure := by
    rw [core_integral_affine,← integral_const_mul]
    congr 1
    funext w
    change (1/10:ℝ) * (K x (T w)*(V x-V (T w))) =
      ((1/10:ℝ)*K (T (U x)) (T w))*(extend v (U x)-extend v w)
    simp only [V,hTU,hUT,sub_sub_sub_cancel_right,mul_assoc]
  rw [hrow]
  change g (T (U x)) + s*β (T (U x)) =
    (β (T (U x))-c/2+c/2)*extend v (U x) +
      ∫ w, L (U x) w*(extend v (U x)-extend v w) ∂rowMeasure at hEq
  rw [hTU, sub_add_cancel] at hEq
  dsimp [V]
  linarith only [hEq, mul_sub (β x) (extend v (U x)) s, mul_comm s (β x)]

/-- The regularized equation has a continuous solution for every
continuous forcing on the core. No differentiability or sign
restriction on the forcing is needed for existence. -/
theorem comb_regularized_resolvent {D : CombDesign} (h : D.allowed) (i : Fin 3)
    (removed : Set ℝ) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → ℝ} (hg : ContinuousOn g (core i)) :
    ∃ v : ℝ → ℝ, Continuous v ∧
      ∀ x ∈ core i, g x = combRegularizedApply D i removed ε v x := by
  have hn : (core i).Nonempty := nonempty_Icc.mpr (by linarith)
  obtain ⟨x₀,hx₀,hmax⟩ := isCompact_Icc.exists_isMaxOn hn hg.abs
  obtain ⟨M,hM⟩ := comb_regularized_kernel_bounds h i hε
  have hK₀ := hM removed x₀ x₀ hx₀ hx₀
  have hM₀ : 0 ≤ M := (by norm_num : (0:ℝ) ≤ 1/105).trans (hK₀.1.trans hK₀.2)
  exact core_resolvent i (by norm_num : (0:ℝ) < 1/50) hM₀ (abs_nonneg _)
    (fun _ hx => comb_actual_core_row_margin h i removed hx) (comb_core_margin_continuous h i removed)
    hg (fun _ hx => hmax hx) (comb_regularized_kernel_measurable h i removed ε)
    (fun _ hy => comb_regularized_kernel_continuous h i removed hε hy)
    (fun x hx y hy => ⟨(by norm_num : (0:ℝ) ≤ 1/105).trans (hM removed x y hx hy).1,
      (hM removed x y hx hy).2⟩)

end

end GW.LEANFULLC
