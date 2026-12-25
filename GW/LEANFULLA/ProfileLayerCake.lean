import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Layer cake for a difference of squared nonnegative slopes. -/

open Filter Function MeasureTheory Set
open scoped Interval

noncomputable section

namespace GW.LEANFULLA

/-- The part of the level integral lying between the two heights. -/
def profileSquareLayer (F G : ℝ → ℝ) (v x : ℝ) : ℝ :=
  (Ico (G x) (F x)).indicator (fun t => 2*t) v

private theorem measurable_profileSquareLayer {F G : ℝ → ℝ}
    (hF : Measurable F) (hG : Measurable G) :
    Measurable (uncurry (profileSquareLayer F G)) := by
  have hA : MeasurableSet {p : ℝ × ℝ | G p.2 ≤ p.1 ∧ p.1 < F p.2} :=
    (measurableSet_le (hG.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (hF.comp measurable_snd))
  have h : uncurry (profileSquareLayer F G) =
      {p : ℝ × ℝ | G p.2 ≤ p.1 ∧ p.1 < F p.2}.indicator (fun p => 2*p.1) := by
    funext p
    simp only [uncurry,profileSquareLayer,Set.indicator,mem_Ico,mem_setOf_eq]
  rw [h]
  exact (measurable_fst.const_mul 2).indicator hA

private theorem profile_squareLayer_nonneg {F G : ℝ → ℝ} (hG : ∀ x, 0 ≤ G x) (v x : ℝ) :
    0 ≤ profileSquareLayer F G v x := by
  unfold profileSquareLayer
  by_cases h : v ∈ Ico (G x) (F x)
  · rw [indicator_of_mem h]
    exact mul_nonneg two_pos.le ((hG x).trans h.1)
  · simp only [Set.indicator,if_neg h,le_rfl]

private theorem integral_profileSquareLayer {F G : ℝ → ℝ} {x : ℝ} (h : G x ≤ F x) :
    ∫ v, profileSquareLayer F G v x = (F x)^2-(G x)^2 := by
  simp only [profileSquareLayer]
  rw [integral_indicator measurableSet_Ico,setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le h,intervalIntegral.integral_const_mul]
  rw [integral_id]
  ring

private theorem integral_profileSquareLayer_zero {F G : ℝ → ℝ} {x : ℝ} (h : F x ≤ G x) :
    ∫ v, profileSquareLayer F G v x = 0 := by
  simp only [profileSquareLayer,Ico_eq_empty h.not_lt,indicator_empty,Pi.zero_apply,integral_zero]

/-- If the reverse layer vanishes almost everywhere, Fubini identifies
the integral of the square difference with the forward layer masses. -/
theorem integral_profile_square_difference {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hG₀ : ∀ x, 0 ≤ G x) {M : ℝ → ℝ} (hM : Integrable M volume)
    (hforward : ∀ᵐ v ∂(volume : Measure ℝ),
      Integrable (profileSquareLayer F G v) volume ∧ (∫ x, profileSquareLayer F G v x) = M v)
    (hreverse : ∀ᵐ v ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ),
      profileSquareLayer G F v x = 0) :
    Integrable (fun x => (F x)^2-(G x)^2) volume ∧
      (∫ x, (F x)^2-(G x)^2) = ∫ v, M v := by
  have hforwardM := measurable_profileSquareLayer hF hG
  have hreverseM := measurable_profileSquareLayer hG hF
  have hInt : Integrable (uncurry (profileSquareLayer F G)) (volume.prod volume) := by
    apply (integrable_prod_iff hforwardM.aestronglyMeasurable).2
    refine ⟨hforward.mono (fun _ h => h.1),hM.congr ?_⟩
    filter_upwards [hforward] with v hv
    change M v = ∫ x, ‖profileSquareLayer F G v x‖
    have hnorm : (fun x => ‖profileSquareLayer F G v x‖) = profileSquareLayer F G v := by
      funext x
      rw [Real.norm_eq_abs,abs_of_nonneg (profile_squareLayer_nonneg hG₀ v x)]
    rw [hnorm]
    exact hv.2.symm
  have hR : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ v ∂(volume : Measure ℝ),
      profileSquareLayer G F v x = 0 :=
    (Measure.ae_ae_comm (p := fun v x => profileSquareLayer G F v x = 0)
      ((measurableSet_singleton (0:ℝ)).preimage hreverseM)).mp hreverse
  have hEq : (fun x => ∫ v, profileSquareLayer F G v x) =ᵐ[(volume : Measure ℝ)]
      fun x => (F x)^2-(G x)^2 := by
    filter_upwards [hR] with x hx
    by_cases h : G x ≤ F x
    · exact integral_profileSquareLayer h
    · have h' := le_of_not_ge h
      have h0 : ∫ v, profileSquareLayer G F v x = 0 :=
        by simpa only [integral_zero] using integral_congr_ae hx
      have hsq := (integral_profileSquareLayer h').symm.trans h0
      rw [integral_profileSquareLayer_zero h']
      linarith only [hsq]
  refine ⟨hInt.swap.integral_prod_left.congr hEq,?_⟩
  calc
    _ = ∫ x, ∫ v, profileSquareLayer F G v x := (integral_congr_ae hEq).symm
    _ = ∫ v, ∫ x, profileSquareLayer F G v x := (integral_integral_swap hInt).symm
    _ = ∫ v, M v := integral_congr_ae (hforward.mono fun _ h => h.2)

theorem profileSquareLayer_eq_zero_of_nonpos {F G : ℝ → ℝ} (hG : ∀ x, 0 ≤ G x)
    {v : ℝ} (hv : v ≤ 0) : profileSquareLayer F G v = 0 := by
  funext x
  by_cases h : v ∈ Ico (G x) (F x)
  · rw [profileSquareLayer,indicator_of_mem h,
      le_antisymm hv ((hG x).trans h.1),mul_zero,Pi.zero_apply]
  · simp only [profileSquareLayer,Set.indicator,if_neg h,Pi.zero_apply]

#print axioms profileSquareLayer_eq_zero_of_nonpos
#print axioms integral_profile_square_difference

end GW.LEANFULLA
