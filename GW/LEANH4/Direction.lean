import GW.LEANH1.Sampling
import GW.LEANHALV.Comparison

/-! The directional likelihood inequality on the ordinary, occupied-cell fit fibre. -/

open Set
open scoped BigOperators

namespace GW.LEANH4

open LEANMIX LEANG1 LEANH1 LeanHalv

/-- Cell-probability derivative in a direction on the quantile scale. -/
def cellDerivative (V : ℝ → ℝ) : Cell → ℝ
  | .inl t => V t
  | .inr (.inl (t, u)) => V u - V t
  | .inr (.inr u) => -V u

private theorem density_affine (F V : ℝ → ℝ) (θ : ℝ) (o : Observation) :
    density (fun t => F t + θ * V t) o = density F o + θ * cellDerivative V (reduce o) := by
  unfold density
  rcases reduce o with t | ⟨t, u⟩ | u <;> simp [cellMass, cellDerivative] <;> ring

/-- Any feasible straight path has a nonpositive likelihood directional
score. Positivity before the right endpoint follows by convexity
from the positive fitted masses and the nonnegative masses at the endpoint. -/
theorem fit_direction_nonpos {n : ℕ} {s : Sample n} {F V : ℝ → ℝ}
    (hF : F ∈ fits s) {ρ : ℝ} (hρ : 0 < ρ)
    (hfeasible : ∀ θ ∈ Icc 0 ρ, ValidCDF (fun t => F t + θ * V t)) :
    ∑ i, cellDerivative V (reduce (s i)) / density F (s i) ≤ 0 := by
  let p (i : Fin n) := density F (s i)
  let d (i : Fin n) := cellDerivative V (reduce (s i))
  have hp (i : Fin n) : 0 < p i := ((fit_log_superlevel hF).1 i).2
  have hend (i : Fin n) : 0 ≤ p i + ρ * d i := by
    rw [← density_affine F V ρ (s i)]
    exact cellMass_nonneg (hfeasible ρ ⟨hρ.le, le_rfl⟩) (s i).1 (s i).2
  let g (θ : ℝ) := ∑ i, Real.log (p i + θ * d i)
  have hlog : ∀ θ ∈ Ico 0 ρ, g θ ≤ g 0 := by
    intro θ hθ
    have hθ' : θ ∈ Icc 0 ρ := ⟨hθ.1, hθ.2.le⟩
    have hm (i : Fin n) : 0 < p i + θ * d i := by
      have he : p i + θ * d i =
          (1 - θ / ρ) * p i + (θ / ρ) * (p i + ρ * d i) := by
        field_simp
        ring
      rw [he]
      exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr ((div_lt_one hρ).2 hθ.2)) (hp i))
        (mul_nonneg (div_nonneg hθ.1 hρ.le) (hend i))
    have hprod : ∏ i, (p i + θ * d i) ≤ ∏ i, p i := by
      have hmle := hF.2 _ (hfeasible θ hθ')
      change (∏ i, density (fun t => F t + θ * V t) (s i)) ≤ ∏ i, p i at hmle
      simpa only [density_affine] using hmle
    dsimp only [g]
    simp only [zero_mul, add_zero]
    rw [← Real.log_prod _ _ (fun i _ => (hm i).ne'),
      ← Real.log_prod _ _ (fun i _ => (hp i).ne')]
    exact Real.log_le_log (Finset.prod_pos fun i _ => hm i) hprod
  let pNat (i : ℕ) := if hi : i < n then p ⟨i, hi⟩ else 0
  let dNat (i : ℕ) := if hi : i < n then d ⟨i, hi⟩ else 0
  have hpNat (i : ℕ) (hi : i ∈ Finset.range n) : 0 < pNat i := by
    simpa only [pNat, dif_pos (Finset.mem_range.mp hi)] using hp ⟨i, Finset.mem_range.mp hi⟩
  have hlogNat (θ : ℝ) (hθ : θ ∈ Ico 0 ρ) :
      (∑ i ∈ Finset.range n, Real.log (pNat i + θ * dNat i)) ≤
        ∑ i ∈ Finset.range n, Real.log (pNat i) := by
    simpa only [← Fin.sum_univ_eq_sum_range, pNat, dNat, Fin.is_lt, dif_pos,
      g, zero_mul, add_zero] using hlog θ hθ
  simpa only [← Fin.sum_univ_eq_sum_range, pNat, dNat, Fin.is_lt, dif_pos] using
    loglik_derivative_nonpos hρ hpNat hlogNat

/-- The paper's damped upward direction satisfies the finite-sample
optimality inequality on all monotone interpolations. -/
theorem fit_damped_direction_nonpos {n : ℕ} {s : Sample n} {F : ℝ → ℝ}
    (hF : F ∈ fits s) {tL x ρ η : ℝ} (hρ : 0 < ρ) (hstop : psi x ρ η 1 = 0) :
    ∑ i, cellDerivative (direction F tL x ρ η) (reduce (s i)) / density F (s i) ≤ 0 := by
  apply fit_direction_nonpos hF hρ
  intro θ hθ
  have hmono := monotone_level_update (x := x) (η := η) hρ hθ.1 hθ.2
  refine ⟨?_, ?_⟩
  · intro a b hab
    by_cases ha : tL ≤ a
    · simpa only [direction, if_pos ha, if_pos (ha.trans hab)] using hmono (hF.1.1 hab)
    · have hb : 0 ≤ direction F tL x ρ η b := by
        unfold direction
        split_ifs
        · exact psi_nonneg ..
        · exact le_rfl
      simp only [direction, if_neg ha, mul_zero, add_zero]
      exact (hF.1.1 hab).trans (le_add_of_nonneg_right (mul_nonneg hθ.1 hb))
  · intro t ht
    obtain ⟨hl, hu⟩ := hF.1.2 t ht
    by_cases hb : tL ≤ t
    · simp only [direction, if_pos hb, mem_Icc]
      refine ⟨hl.trans (le_add_of_nonneg_right (mul_nonneg hθ.1 (psi_nonneg ..))), ?_⟩
      simpa [hstop] using hmono hu
    · simpa [direction, hb] using hF.1.2 t ht

#print axioms fit_direction_nonpos
#print axioms fit_damped_direction_nonpos

end GW.LEANH4
