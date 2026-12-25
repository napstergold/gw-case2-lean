import GW.LEANFULLC.CombDiagonalDerivative
import GW.LEANFULLC.RidgeLipschitz

/-! The logarithmic slope bound for the inverse in (S10.4). -/

open MeasureTheory Set
open scoped NNReal ContDiff

namespace GW.LEANFULLC

noncomputable section

open LEANANC (rowMeasure)
private abbrev I := LEANANC.unitInterval

open private core_integral_affine from GW.LEANFULLC.CombResolvent
open private core_value_bound from GW.LEANFULLC.CombRegularizedBounds
open private comb_weight_bounds from GW.LEANFULLC.CombRegularized
open private hasDerivAt_of_smooth from GW.LEANFULLC.CombSeparatedDerivative

set_option maxHeartbeats 800000 in
/-- The regularized solution has a continuous derivative on the closed
core and the slope bound used in S10.2. The constant is independent of
the cutoff, the forcing, and the regularization. -/
theorem comb_regularized_inverse_lipschitz {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ C > 0, ∀ (removed : Set ℝ) {ε : ℝ}, 0 < ε → ε ≤ 1/10 →
      ∀ {g dg v : ℝ → ℝ} {G V : ℝ}, 0 ≤ G → 0 ≤ V →
        ContinuousOn dg (core i) → (∀ x ∈ core i, HasDerivWithinAt g (dg x) (core i) x) →
        (∀ x ∈ core i, |dg x| ≤ G) →
        Continuous v → (∀ x ∈ core i, |v x| ≤ V) →
        (∀ x ∈ core i, g x = combRegularizedApply D i removed ε v x) →
        (∃ b : ℝ → ℝ, ContinuousOn b (core i) ∧
          ∀ x ∈ core i, HasDerivWithinAt v (b x) (core i) x) ∧
        ∀ x ∈ core i, ∀ y ∈ core i,
          |v y-v x| ≤ C*(G + V*(1+Real.log (1/ε)))*|y-x| := by
  obtain ⟨dM,P,hP,hcM,hdM⟩ := comb_core_diagonal_derivative h i
  obtain ⟨Q,hQ,hQd⟩ := comb_eliminated_partner_derivative h i
  have hcopy := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hb,_,hbB,_,_,_,_,_⟩ := hcopy
  let p := D.bumpAt i
  have hps : ContDiff ℝ ∞ p := hb.comp (contDiff_id.sub contDiff_const)
  have hp := hps.continuous
  have hpc := hps.continuous_deriv (by simp)
  obtain ⟨J,hJ,hJB⟩ := core_value_bound i hpc.continuousOn
  have hk := (comb_kappa_pos h).le
  let A : ℝ≥0 := ⟨D.kappa, hk⟩
  let B : ℝ≥0 := ⟨D.kappa * J / 10, by positivity⟩
  have hB : 0 ≤ (B : ℝ) := B.coe_nonneg
  refine ⟨50*(1+P+Q+40*B), by positivity, ?_⟩
  intro removed ε hε hε₁ g dg v G V hG hV hcg hdg hdgB hv hvB heq
  obtain ⟨dD,hcD,hdD⟩ := hQd removed v V hv.measurable hV hvB
  let W := fun x => ∫ y, combEliminatedKernel D i removed x y * v y ∂combCoreLaw i
  let T := fun s : ℝ => coreStart i + (1/10:ℝ)*s
  let U := fun x : ℝ => 10*(x-coreStart i)
  have hTU (x : ℝ) : T (U x) = x := by dsimp [T,U]; ring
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
  have hTd (x : ℝ) : HasDerivAt T (1/10 : ℝ) x := by
    simpa only [add_zero, zero_add, mul_one] using
      (hasDerivAt_const x (coreStart i)).add ((hasDerivAt_id x).const_mul (1/10 : ℝ))
  have hUd (x : ℝ) : HasDerivAt U 10 x := by
    simpa only [sub_zero,mul_one] using ((hasDerivAt_id x).sub_const (coreStart i)).const_mul (10 : ℝ)
  have hcT : Continuous T := continuous_iff_continuousAt.mpr fun x => (hTd x).continuousAt
  have hcU : Continuous U := continuous_iff_continuousAt.mpr fun x => (hUd x).continuousAt
  let f := v ∘ T
  let β := fun x => combCoreDiagonal D i (T x) - 1/50
  let β' := fun x => dM (T x) * (1/10)
  let z := (g + W) ∘ T
  let z' := fun x => (dg (T x)+dD (T x)) * (1/10)
  let w := fun x y => combCoreWeight D i (T x) (T y)
  let dw := fun x y => (D.kappa * (deriv p (T x) * (1/10)) * p (T y))
  have hβ (x) (hx : x ∈ I) : 0 ≤ β x := by
    have hr := comb_actual_core_row_margin h i removed (hT hx)
    have ha : 0 ≤ ∫ y, combEliminatedKernel D i removed (T x) y ∂combCoreLaw i :=
      integral_nonneg_of_ae ((comb_core_ae i).mono fun y hy =>
        (by norm_num : (0:ℝ) ≤ 1/105).trans (comb_actual_core_kernel_floor h i removed (hT hx) hy))
    change 0 ≤ combCoreDiagonal D i (T x) - 1/50
    linarith only [hr,ha]
  have hβd (x) (hx : x ∈ I) : HasDerivWithinAt β (β' x) I x :=
    (((hdM _ (hT hx)).1.comp x (hTd x).hasDerivWithinAt hT)).sub_const _
  have hzd (x) (hx : x ∈ I) : HasDerivWithinAt z (z' x) I x :=
    ((hdg _ (hT hx)).add (hdD _ (hT hx)).1).comp x (hTd x).hasDerivWithinAt hT
  have hcβ' : ContinuousOn β' I :=
    (hcM.comp hcT.continuousOn hT).mul continuousOn_const
  have hcz' : ContinuousOn z' I :=
    ((hcg.add hcD).comp hcT.continuousOn hT).mul continuousOn_const
  have hw (x) (_ : x ∈ I) (y) (_ : y ∈ I) : w x y ∈ Icc (0:ℝ) A :=
    comb_weight_bounds h i (T x) (T y)
  have hwd (x y : ℝ) : HasDerivAt (fun s => w s y) (dw x y) x :=
    (((hasDerivAt_of_smooth hps (T x)).comp x (hTd x)).const_mul D.kappa).mul_const (p (T y))
  have hwb (x) (hx : x ∈ I) (y) (_ : y ∈ I) : |dw x y| ≤ (B : ℝ) := by
    have hy : p (T y) ∈ Icc (0:ℝ) 1 := hbB (T y-coreStart i)
    change |D.kappa * (deriv p (T x) * (1/10)) * p (T y)| ≤ D.kappa * J / 10
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg hy.1, abs_of_pos (by norm_num : (0:ℝ)<1/10)]
    calc
      _ ≤ D.kappa * (J*(1/10)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hJB _ (hT hx)) (by norm_num)) hk) hy.2 hy.1 (by positivity)
      _ = _ := by ring
  have hwl (y) (hy : y ∈ I) : LipschitzOnWith B (fun x => w x y) I := by
    apply (convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x _ => (hwd x y).hasDerivWithinAt)
    intro x hx
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact hwb x hx y hy
  have hwm (x) (_ : x ∈ I) : AEMeasurable (w x) rowMeasure :=
    (continuous_const.mul (hp.comp hcT)).measurable.aemeasurable
  have hdwm (x) (_ : x ∈ I) : AEMeasurable (dw x) rowMeasure :=
    (continuous_const.mul (hp.comp hcT)).measurable.aemeasurable
  have hwdc (y) (_ : y ∈ I) : ContinuousOn (fun x => dw x y) I :=
    ((continuous_const.mul ((hpc.comp hcT).mul continuous_const)).mul continuous_const).continuousOn
  have hEq (x) (hx : x ∈ I) : z x = (1/50+β x) * f x +
      ∫ y, w x y * ((f x-f y)/(|x-y|+10*ε)) ∂rowMeasure := by
    have he := heq _ (hT hx)
    rw [comb_regularized_row_form h i removed hε hv (hT hx)] at he
    rw [core_integral_affine i (fun y => combCoreWeight D i (T x) y *
      ((v (T x)-v y)/(|T x-y|+ε)))] at he
    have hdist (y : ℝ) : |T x-T y|+ε = (1/10:ℝ)*(|x-y|+10*ε) := by
      rw [show T x-T y = (1/10:ℝ)*(x-y) by dsimp [T]; ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/10)]
      ring
    have hi : (1/10:ℝ) * (∫ y, w x y * ((f x-f y)/(|T x-T y|+ε)) ∂rowMeasure) =
        ∫ y, w x y * ((f x-f y)/(|x-y|+10*ε)) ∂rowMeasure := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change (1/10:ℝ) * (w x y * ((f x-f y)/(|T x-T y|+ε))) =
          w x y * ((f x-f y)/(|x-y|+10*ε))
        rw [hdist]
        simp only [div_eq_mul_inv, mul_inv_rev]
        norm_num; ring
    change g (T x) = combCoreDiagonal D i (T x)*f x - W (T x) +
      (1/10:ℝ) * (∫ y, w x y * ((f x-f y)/(|T x-T y|+ε)) ∂rowMeasure) at he
    rw [hi] at he
    change g (T x)+W (T x) = (1/50+(combCoreDiagonal D i (T x)-1/50))*f x + _
    rw [show (1/50:ℝ)+(combCoreDiagonal D i (T x)-1/50) = combCoreDiagonal D i (T x) by ring]
    linarith only [he]
  have hτ : (0:ℝ) < 1/50 := by norm_num
  have he₀ : 0 < 10*ε := by positivity
  have he₁ : 10*ε ≤ 1 := by linarith only [hε₁]
  have hf : ContinuousOn f I := (hv.comp hcT).continuousOn
  obtain ⟨b,hbc,hbd⟩ := measurable_ridge_solution_derivative he₀ hτ hβ hf hβd hzd
    hcβ' hcz' hwm hdwm hw hwb hwl (fun x _ y _ => (hwd x y).hasDerivWithinAt) hwdc hEq
  constructor
  · refine ⟨fun x => b (U x)*10, (hbc.comp hcU.continuousOn hU).mul continuousOn_const, ?_⟩
    intro x hx
    exact ((hbd _ (hU hx)).comp x (hUd x).hasDerivWithinAt hU).congr_of_mem
      (fun y _ => by simp [f,hTU]) hx
  · have hβB (x) (hx : x ∈ I) : |β' x| ≤ P*(1/10) := by
      dsimp [β']
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/10)]
      exact mul_le_mul_of_nonneg_right (hdM _ (hT hx)).2 (by norm_num)
    have hzB (x) (hx : x ∈ I) : |z' x| ≤ (G+Q*V)*(1/10) := by
      dsimp [z']
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/10)]
      exact mul_le_mul_of_nonneg_right
        ((abs_add_le _ _).trans (add_le_add (hdgB _ (hT hx)) (hdD _ (hT hx)).2)) (by norm_num)
    have hLip := measurable_ridge_lipschitz he₀ he₁ hτ hV hβ hbd hbc
      (fun x hx => hvB _ (hT hx)) hβd hzd hβB hzB hwm hdwm hw hwb hwl
      (fun x _ y _ => (hwd x y).hasDerivWithinAt) hwdc hEq
    intro x hx y hy
    specialize hLip (U x) (hU hx) (U y) (hU hy)
    have hu : |U y-U x| = 10*|y-x| := by
      rw [show U y-U x = 10*(y-x) by dsimp [U]; ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
    simp only [f,Function.comp_apply,hTU,hu] at hLip
    have hlog₀ : 0 ≤ Real.log (1/ε) :=
      Real.log_nonneg ((le_div_iff₀ hε).2 (by linarith only [hε₁]))
    have hlog : Real.log (2/(10*ε)) ≤ Real.log (1/ε) := by
      apply Real.log_le_log (by positivity)
      apply (div_le_div_iff₀ he₀ hε).2
      linarith only [hε]
    have hlogmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 40*(B:ℝ)*V by positivity)
    have hLV : 0 ≤ V*Real.log (1/ε) := mul_nonneg hV hlog₀
    have hC : (G+Q*V)*(1/10) + P*(1/10)*V + 4*(B:ℝ)*V*Real.log (2/(10*ε))
        ≤ (1+P+Q+40*B)*(G+V*(1+Real.log (1/ε)))*(1/10) := by
      calc
        _ ≤ (G + (P+Q)*V + 40*(B:ℝ)*V*Real.log (1/ε))*(1/10) := by
          linarith only [hlogmul]
        _ ≤ _ := by
          have hnon : 0 ≤ (P+Q+40*(B:ℝ))*G + (1+40*(B:ℝ))*V +
              (1+P+Q)*(V*Real.log (1/ε)) := by positivity
          nlinarith only [hnon]
    refine hLip.trans ?_
    have hC' := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hC hτ.le) (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) (abs_nonneg (y-x)))
    refine hC'.trans_eq ?_
    ring

#print axioms comb_regularized_inverse_lipschitz

end

end GW.LEANFULLC
