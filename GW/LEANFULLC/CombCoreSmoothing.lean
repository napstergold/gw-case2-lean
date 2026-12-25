import GW.LEANFULLC.CombLinkIntegrals
import GW.LEANFULLC.AnchorTest

/-! Constant extension and smoothing of a signed core test in S10.2. -/

open Set
open scoped NNReal

namespace GW.LEANFULLC

private theorem shift_lipschitz {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (c : ℝ) : LipschitzWith L (fun x => f x+c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using hf.dist_le_mul x y

/-- Smoothing at radius `ε` preserves the signed height and the
Lipschitz bound of the constantly extended test. -/
theorem comb_core_smoothing_orders (i : Fin 3) :
    ∃ A ≥ (0:ℝ), ∀ {v : ℝ → ℝ} {L : ℝ≥0} {V ε : ℝ},
      0 < ε → 0 ≤ V → LipschitzOnWith L v (core i) →
      (∀ x ∈ core i, |v x| ≤ V) →
      ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ LipschitzWith L u ∧
        (∀ x, |u x| ≤ V) ∧ (∀ x ∈ core i, |u x-v x| ≤ (L:ℝ)*ε) ∧
        ∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ A*V*(ε⁻¹)^j := by
  obtain ⟨A,hA,hsm⟩ := bounded_anchor_smoothing_orders
  refine ⟨max 1 (2*A),by positivity,?_⟩
  intro v L V ε hε hV hv hvB
  let p := projIcc (coreStart i) (coreStart i+1/10) (by linarith)
  let f := fun x => v (p x)
  have hp : LipschitzWith 1 p := LipschitzWith.projIcc _
  have hf : LipschitzWith L f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    refine (hv.dist_le_mul (p x) (p x).property (p y) (p y).property).trans ?_
    have hdist := hp.dist_le_mul x y
    rw [NNReal.coe_one,one_mul,Subtype.dist_eq] at hdist
    exact mul_le_mul_of_nonneg_left hdist L.coe_nonneg
  have hfb (x : ℝ) : f x + V ∈ Icc 0 (2*V) := by
    have hh := abs_le.mp (hvB _ (p x).property)
    change 0 ≤ v (p x) + V ∧ v (p x) + V ≤ 2*V
    constructor <;> linarith only [hh.1,hh.2]
  obtain ⟨u,huc,hul,hub,huclose,hud⟩ := hsm hε (show 0 ≤ 2*V by positivity)
    (shift_lipschitz hf V) hfb
  refine ⟨fun x => u x - V, huc.sub contDiff_const,
    by simpa only [sub_eq_add_neg] using shift_lipschitz hul (-V), ?_, ?_, ?_⟩
  · intro x
    have hh := hub x
    change |u x-V| ≤ V
    exact abs_le.mpr ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  · intro x hx
    have hh := huclose x
    have hfx : f x = v x := by
      dsimp [f,p]
      rw [projIcc_of_mem _ hx]
    change |u x-(f x+V)| ≤ (L:ℝ)*ε at hh
    rw [hfx] at hh
    rw [show u x-V-v x = u x-(v x+V) by ring]
    exact hh
  · intro j hj x
    by_cases h : j = 0
    · subst j
      simp only [iteratedDeriv_zero, pow_zero, mul_one]
      exact (abs_le.mpr ⟨by linarith only [(hub x).1],by linarith only [(hub x).2]⟩).trans
        ((one_mul V).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hV))
    · rw [show (fun y => u y-V) = fun y => -V+u y by funext y; ring,
        iteratedDeriv_const_add (Nat.pos_of_ne_zero h)]
      calc
        _ ≤ A*(2*V)*(ε⁻¹)^j := hud j hj x
        _ = (2*A)*V*(ε⁻¹)^j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hV) (by positivity)

/-- The order-independent version used in the approximation estimates. -/
theorem comb_core_smoothing (i : Fin 3) :
    ∃ A ≥ (0:ℝ), ∀ {v : ℝ → ℝ} {L : ℝ≥0} {V ε : ℝ},
      0 < ε → ε ≤ 1 → 0 ≤ V → LipschitzOnWith L v (core i) →
      (∀ x ∈ core i, |v x| ≤ V) →
      ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ LipschitzWith L u ∧
        (∀ x, |u x| ≤ V) ∧ (∀ x ∈ core i, |u x-v x| ≤ (L:ℝ)*ε) ∧
        ∀ j, 0 < j → j ≤ 3 → ∀ x, |iteratedDeriv j u x| ≤ A*V*(ε⁻¹)^3 := by
  obtain ⟨A,hA,hs⟩ := comb_core_smoothing_orders i
  refine ⟨A,hA,?_⟩
  intro v L V ε hε hε₁ hV hv hvB
  obtain ⟨u,huc,hul,huB,huclose,huD⟩ := hs hε hV hv hvB
  refine ⟨u,huc,hul,huB,huclose,?_⟩
  intro j _ hj x
  exact (huD j hj x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ((one_le_inv₀ hε).mpr hε₁) hj) (mul_nonneg hA hV))

#print axioms comb_core_smoothing_orders

#print axioms comb_core_smoothing

end GW.LEANFULLC
