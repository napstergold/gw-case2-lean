import GW.LEANFULLC.CombEarlyPrefixReindex
import GW.LEANFULLC.CombReturnDyadic
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Algebra.Order.Chebyshev

/-! The four conditional prefix means give the exterior constant in S10.4. -/

open MeasureTheory Finset

namespace GW.LEANFULLC

noncomputable section

/-- One oriented exterior contributes at most (10^8/s) in conditional
mean. The two directions give the paper's (C_V=2\cdot 10^8). -/
theorem comb_early_conditional_exterior_mean {D : CombDesign} (hD : D.allowed) {n : ℕ}
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ j, u j ∈ combCheckpointBand)
    {s : ℝ} (hs : 0 < s) :
    let μ := Measure.pi fun j => combReturnRowKernel D (label j) (u j)
    let Z := fun k w => ∑ i : Option (Fin 3), combReturnPrefixProcess D i label u k w
    let V := combReturnPrefixMax Z n (s/16)
    Integrable V μ ∧ ∫ w, V w ∂μ ≤ 10^8/s := by
  classical
  intro μ Z V
  let W i := combReturnPrefixMax (combReturnPrefixProcess D i label u) n (s/64)
  have hd : 0 < s/64 := by positivity
  have hW i := comb_return_conditional_prefix_penalty_mean hD i label u hu hd
  have hc : Fintype.card (Option (Fin 3)) = 4 := by simp
  have hsum : (∑ _i : Option (Fin 3), s/64) = s/16 := by
    rw [sum_const,card_univ,hc,nsmul_eq_mul]
    norm_num
    ring
  have hVw (w : Fin n → ℝ × Bool) : V w ≤ ∑ i, W i w := by
    simpa only [V, Z, W, hsum] using comb_early_prefix_sum_le
      (Finset.univ : Finset (Option (Fin 3))) (fun i => combReturnPrefixProcess D i label u)
      (fun _ => s/64) n w
  have hWI : Integrable (fun w => ∑ i, W i w) μ :=
    integrable_finset_sum _ fun i _ => (hW i).1
  have hVm : Measurable V := measurable_combReturnPrefixMax
    (fun k => Finset.measurable_sum _ fun i _ => measurable_combReturnPrefixProcess D i label u k) _ _
  have hVi : Integrable V μ := hWI.mono' hVm.aestronglyMeasurable (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (combReturnPrefixMax_nonneg Z n _ w)]
    exact hVw w)
  refine ⟨hVi, (integral_mono hVi hWI hVw).trans ?_⟩
  rw [integral_finset_sum _ (fun i _ => (hW i).1)]
  calc
    _ ≤ ∑ _i : Option (Fin 3), 108000*Real.pi/(s/64) := sum_le_sum fun i _ => (hW i).2
    _ = (27648000*Real.pi)/s := by
      rw [sum_const,card_univ,hc,nsmul_eq_mul]
      ring
    _ ≤ _ := (div_le_div_iff_of_pos_right hs).2 (by nlinarith only [Real.pi_lt_d2])

/-- The truncated combined maximum has squared mean bounded by
four times the sum of the four individual squared bounds. Taking
zero drift also covers the buffer. -/
theorem comb_early_conditional_prefix_second_moment {D : CombDesign} (hD : D.allowed)
    {n : ℕ} (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ j, u j ∈ combCheckpointBand)
    {H : ℕ} (hH : 0 < H) {d : ℝ} (hd : 0 ≤ d) :
    let μ := Measure.pi fun j => combReturnRowKernel D (label j) (u j)
    let Z := fun k w => ∑ i : Option (Fin 3), combReturnPrefixProcess D i label u k w
    let V := combReturnPrefixMax Z (min n H) d
    Integrable (fun w => V w ^ 2) μ ∧ (∫ w, V w ^ 2 ∂μ) ≤ 864000*(H:ℝ) := by
  classical
  intro μ Z V
  let N := min n H
  let W i := combReturnPrefixMax (combReturnPrefixProcess D i label u) N (d/4)
  have hd' : 0 ≤ d/4 := by positivity
  have hW i := comb_return_prefix_second_moment
    (measurable_combReturnPrefixProcess D i label u)
    (comb_return_conditional_has_prefix_tail hD i label u hu) hH hd'
  have hc : Fintype.card (Option (Fin 3)) = 4 := by simp
  have hsum : (∑ _i : Option (Fin 3), d/4) = d := by
    rw [sum_const,card_univ,hc,nsmul_eq_mul]
    norm_num
    ring
  have hVw (w : Fin n → ℝ × Bool) : V w ≤ ∑ i, W i w := by
    simpa only [V, Z, W, N, hsum] using comb_early_prefix_sum_le
      (Finset.univ : Finset (Option (Fin 3))) (fun i => combReturnPrefixProcess D i label u)
      (fun _ => d/4) N w
  let M (w : Fin n → ℝ × Bool) := 4*∑ i : Option (Fin 3), W i w ^ 2
  have hdom w : V w ^ 2 ≤ M w := by
    have hh := pow_le_pow_left₀ (combReturnPrefixMax_nonneg Z _ _ w) (hVw w) 2
    have hS := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Option (Fin 3) => W i w)
    rw [card_univ,hc,Nat.cast_ofNat] at hS
    exact hh.trans hS
  have hMI : Integrable M μ := (integrable_finset_sum _ fun i _ => (hW i).1).const_mul 4
  have hVm : Measurable V := measurable_combReturnPrefixMax
    (fun k => Finset.measurable_sum _ fun i _ => measurable_combReturnPrefixProcess D i label u k) _ _
  have hVi : Integrable (fun w => V w ^ 2) μ :=
    hMI.mono' (hVm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hdom w)
  refine ⟨hVi, (integral_mono hVi hMI hdom).trans ?_⟩
  dsimp only [M]
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => (hW i).1)]
  calc
    _ ≤ 4*∑ _i : Option (Fin 3), 54000*(H:ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hW i).2) (by norm_num)
    _ = _ := by
      rw [sum_const,card_univ,hc,nsmul_eq_mul]
      ring

#print axioms comb_early_conditional_exterior_mean
#print axioms comb_early_conditional_prefix_second_moment

end

end GW.LEANFULLC
