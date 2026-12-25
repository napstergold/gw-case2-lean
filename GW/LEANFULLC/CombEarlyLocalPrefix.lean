import GW.LEANFULLC.CombEarlyExterior

/-! A local discrepancy maximum uses one prefix process. The buffer
uses all four. Both bounds include lengths of zero. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

private theorem comb_return_prefix_process_zero {m : ℕ} (D : CombDesign)
    (i : Option (Fin 3)) (l : Fin m → Fin 3) (u : Fin m → ℝ) (w : Fin m → ℝ × Bool) :
    combReturnPrefixProcess D i l u 0 w = 0 := by
  cases i <;> simp [combReturnPrefixProcess,combReturnPrefixDiscrepancy,combReturnPrefix]

theorem comb_early_local_prefix_moment {D : CombDesign} (hD : D.allowed) {n m : ℕ}
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ i, u i ∈ combCheckpointBand)
    (e : Fin m ↪ Fin n) (J : Finset (Option (Fin 3))) :
    let μ := Measure.pi fun i => combReturnRowKernel D (label i) (u i)
    let M (w : Fin n → ℝ × Bool) := combReturnPrefixMax
      (fun a z => ∑ i ∈ J, combReturnPrefixProcess D i (label ∘ e) (u ∘ e) a z) m 0 (w ∘ e)
    MemLp M 2 μ ∧ (∫ w, M w ^ 2 ∂μ) ≤ (J.card:ℝ)^2*(54000*m) := by
  classical
  intro μ M
  let ν (a : Fin n) := combReturnRowKernel D (label a) (u a)
  letI (a : Fin n) := comb_return_row_markov hD (label a)
  letI (a : Fin n) : IsProbabilityMeasure (ν a) := by dsimp only [ν]; infer_instance
  let ρ := Measure.pi (fun a : Fin m => ν (e a))
  let l := label ∘ e
  let v := u ∘ e
  let P i := combReturnPrefixProcess D i l v
  let W i := combReturnPrefixMax (P i) m 0
  let H := combReturnPrefixMax (fun a z => ∑ i ∈ J, P i a z) m 0
  have hproj : MeasurePreserving (fun (w : Fin n → ℝ × Bool) => w ∘ e) μ ρ :=
    comb_early_product_projection ν e
  have hmeas : Measurable H := measurable_combReturnPrefixMax
    (fun a => Finset.measurable_sum _ fun i _ => measurable_combReturnPrefixProcess D i l v a) _ _
  have hW i : Integrable (fun w => W i w ^ 2) ρ ∧ (∫ w, W i w ^ 2 ∂ρ) ≤ 54000*(m:ℝ) := by
    by_cases hm : 0 < m
    · have h := comb_return_prefix_second_moment (measurable_combReturnPrefixProcess D i l v)
        (comb_return_conditional_has_prefix_tail hD i l v (fun a => hu (e a))) hm (le_refl (0:ℝ))
      simpa only [W,P,min_self] using h
    · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm
      simp [W,P,combReturnPrefixMax,comb_return_prefix_process_zero]
  let U (w : Fin m → ℝ × Bool) := (J.card:ℝ)*∑ i ∈ J, W i w ^ 2
  have hU : Integrable U ρ := (integrable_finset_sum J fun i _ => (hW i).1).const_mul _
  have hdom (w : Fin m → ℝ × Bool) : H w ^ 2 ≤ U w := by
    have hle : H w ≤ ∑ i ∈ J, W i w := by
      simpa only [H,W,sum_const_zero] using
        comb_early_prefix_sum_le J P (fun _ => 0) m w
    exact (pow_le_pow_left₀ (combReturnPrefixMax_nonneg _ _ _ _) hle 2).trans
      sq_sum_le_card_mul_sum_sq
  have hI : Integrable (fun w => H w ^ 2) ρ := hU.mono' (hmeas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hdom w)
  have hLp := (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hI
  refine ⟨hLp.comp_measurePreserving hproj, ?_⟩
  have he : (∫ w, M w ^ 2 ∂μ) = ∫ w, H w ^ 2 ∂ρ := by
    rw [← hproj.map_eq]
    exact (integral_map hproj.measurable.aemeasurable (hmeas.pow_const 2).aestronglyMeasurable).symm
  rw [he]
  refine (integral_mono hI hU hdom).trans ?_
  dsimp only [U]
  rw [integral_const_mul, integral_finset_sum J (fun i _ => (hW i).1), pow_two, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _i ∈ J, 54000*(m:ℝ) := sum_le_sum fun i _ => (hW i).2
    _ = _ := by rw [sum_const,nsmul_eq_mul]

#print axioms comb_early_local_prefix_moment

end

end GW.LEANFULLC
