import GW.LEANFULLC.ReflectedSmoothing
import GW.LEANFULLC.RidgeLipschitz

/-! The slope estimate for the first-variable convolution in (R6). -/

open Set MeasureTheory
open scoped NNReal

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval)
private abbrev I := LEANANC.unitInterval

set_option maxHeartbeats 600000 in
theorem reflected_ridge_slope :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {δ τ ε F M N G : ℝ}, 0 < δ → 0 < τ → 0 < ε → ε ≤ 1 → 0 ≤ F →
        0 ≤ M → 0 ≤ N → 0 ≤ G →
      ∀ {K : ℝ × ℝ → ℝ} {β g f : ℝ → ℝ}, Measurable K → Measurable β → Measurable g →
        (∀ p ∈ I ×ˢ I, K p ∈ Icc 0 M) →
        (∀ x ∈ I, β x ∈ Icc 0 N) → (∀ x ∈ I, |g x| ≤ G) →
        ContinuousOn f I → (∀ x ∈ I, |f x| ≤ F) →
      let w := fun x v => reflectedSmooth δ (fun y => K (y,v)) x
      let βδ := reflectedSmooth δ β
      let gδ := reflectedSmooth δ g
      (∀ x ∈ I, gδ x = (τ + βδ x)*f x +
        ∫ v, w x v * ((f x-f v)/(|x-v|+ε)) ∂rowMeasure) →
      ∀ x ∈ I, ∀ y ∈ I, |f y-f x| ≤
        (C*(G+N*F+4*M*F*Real.log (2/ε))/(τ*δ))*|y-x| := by
  obtain ⟨C,hC,hder⟩ := reflectedSmooth_deriv_bound
  refine ⟨C,hC,?_⟩
  intro δ τ ε F M N G hδ hτ hε hε₁ hF hM hN hG K β g f hmK hmβ hmg
    hbK hbβ hbg hf hfb w βδ gδ heq
  let A : ℝ≥0 := ⟨M,hM⟩
  let B : ℝ≥0 := ⟨C*M/δ, by positivity⟩
  have hKb (v : ℝ) (hv : v ∈ I) (y : ℝ) (hy : y ∈ I) : |K (y,v)| ≤ M := by
    rw [abs_of_nonneg (hbK (y,v) ⟨hy,hv⟩).1]
    exact (hbK (y,v) ⟨hy,hv⟩).2
  have hβb (y : ℝ) (hy : y ∈ I) : |β y| ≤ N := by
    rw [abs_of_nonneg (hbβ y hy).1]
    exact (hbβ y hy).2
  have hKm (v : ℝ) : Measurable (fun y => K (y,v)) :=
    hmK.comp (measurable_id.prodMk measurable_const)
  have hws (v : ℝ) (hv : v ∈ I) : ContDiff ℝ 1 (fun x => w x v) :=
    reflectedSmooth_contDiff hδ (hKm v) (hKb v hv)
  have hβs : ContDiff ℝ 1 βδ := reflectedSmooth_contDiff hδ hmβ hβb
  have hgs : ContDiff ℝ 1 gδ := reflectedSmooth_contDiff hδ hmg hbg
  have hw (x) (_ : x ∈ I) (v) (hv : v ∈ I) : w x v ∈ Icc (0 : ℝ) A := by
    have hl := reflectedSmooth_mono hδ (x := x) (b := fun _ => 0)
      measurable_const (hKm v) (B := 0) (fun _ _ => abs_zero.le) (hKb v hv)
      (fun _ _ => (hbK _ ⟨reflectUnit_mem _,hv⟩).1)
    have hu := reflectedSmooth_mono hδ (x := x) (c := fun _ => M)
      (hKm v) measurable_const (C := |M|) (hKb v hv) (fun _ _ => le_rfl)
      (fun _ _ => (hbK _ ⟨reflectUnit_mem _,hv⟩).2)
    rw [reflectedSmooth_const hδ] at hl hu
    exact ⟨hl,hu⟩
  have hβ (x) (_ : x ∈ I) : 0 ≤ βδ x := by
    have hh := reflectedSmooth_mono hδ (x := x) (b := fun _ => 0) measurable_const hmβ
      (B := 0) (fun _ _ => abs_zero.le) hβb (fun _ _ => (hbβ _ (reflectUnit_mem _)).1)
    rwa [reflectedSmooth_const hδ] at hh
  let dw (x v : ℝ) := deriv (fun z => w z v) x
  have hwm (x) (_ : x ∈ I) : AEMeasurable (w x) rowMeasure :=
    (reflectedSmooth_measurable_partner hmK x).aemeasurable
  have hdwm (x) (_ : x ∈ I) : AEMeasurable (dw x) rowMeasure := by
    let K' := (univ ×ˢ I : Set (ℝ × ℝ)).indicator K
    have hmK' : Measurable K' := hmK.indicator (MeasurableSet.univ.prod measurableSet_Icc)
    have hK' (y : ℝ) (hy : y ∈ I) (v : ℝ) : |K' (y,v)| ≤ M := by
      dsimp only [K']
      by_cases hv : v ∈ I
      · rw [indicator_of_mem (show (y,v) ∈ univ ×ˢ I from ⟨mem_univ _,hv⟩)]
        exact hKb v hv y hy
      · rw [indicator_of_not_mem (fun hz => hv hz.2), abs_zero]
        exact hM
    refine (reflectedSmooth_deriv_measurable_partner hδ hmK' hK' x).aemeasurable.congr
      (ae_mem_interval.mono fun v hv => ?_)
    have hh : (fun y => K' (y,v)) = fun y => K (y,v) := by
      funext y
      exact indicator_of_mem (show (y,v) ∈ univ ×ˢ I from ⟨mem_univ _,hv⟩) _
    change deriv (reflectedSmooth δ (fun y => K' (y,v))) x =
      deriv (reflectedSmooth δ (fun y => K (y,v))) x
    rw [hh]
  have hwb (x) (_ : x ∈ I) (v) (hv : v ∈ I) : |dw x v| ≤ (B : ℝ) :=
    hder hδ (hKm v) (hKb v hv) x
  have hwd (x) (_ : x ∈ I) (v) (hv : v ∈ I) :
      HasDerivWithinAt (fun z => w z v) (dw x v) I x :=
    (((hws v hv).differentiable le_rfl) x).hasDerivAt.hasDerivWithinAt
  have hwc (v) (hv : v ∈ I) : ContinuousOn (fun x => dw x v) I :=
    ((hws v hv).continuous_deriv le_rfl).continuousOn
  have hLip (v) (hv : v ∈ I) : LipschitzOnWith B (fun x => w x v) I :=
    (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx => hwd x hx v hv) (fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
        exact hwb x hx v hv)
  have hβd (x) (_ : x ∈ I) : HasDerivWithinAt βδ (deriv βδ x) I x :=
    ((hβs.differentiable le_rfl) x).hasDerivAt.hasDerivWithinAt
  have hgd (x) (_ : x ∈ I) : HasDerivWithinAt gδ (deriv gδ x) I x :=
    ((hgs.differentiable le_rfl) x).hasDerivAt.hasDerivWithinAt
  obtain ⟨b,hbc,hfd⟩ := measurable_ridge_solution_derivative hε hτ hβ hf hβd hgd
    (hβs.continuous_deriv le_rfl).continuousOn (hgs.continuous_deriv le_rfl).continuousOn
    hwm hdwm hw hwb hLip hwd hwc heq
  intro x hx y hy
  refine (measurable_ridge_lipschitz hε hε₁ hτ hF hβ hfd hbc hfb hβd hgd
    (fun z _ => hder hδ hmβ hβb z) (fun z _ => hder hδ hmg hbg z)
    hwm hdwm hw hwb hLip hwd hwc heq x hx y hy).trans_eq ?_
  change ((C*G/δ + (C*N/δ)*F + 4*(C*M/δ)*F*Real.log (2/ε))/τ)*|y-x| = _
  field_simp [hδ.ne',hτ.ne']
  ring

#print axioms reflected_ridge_slope

end GW.LEANFULLC
