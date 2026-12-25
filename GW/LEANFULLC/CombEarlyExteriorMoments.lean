import GW.LEANFULLC.CombEarlyExterior

/-! Conditional means, second moments and the error from truncating
either of the two exterior stretches. -/

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

private theorem prefix_max_mono {Ω : Type*} (Z : ℕ → Ω → ℝ) {k m : ℕ}
    (hkm : k ≤ m) (d : ℝ) (w : Ω) :
    combReturnPrefixMax Z k d w ≤ combReturnPrefixMax Z m d w := by
  unfold combReturnPrefixMax
  apply ciSup_le
  intro j
  exact le_ciSup (f := fun i : Fin (m+1) => max (Z i w-(i.val:ℝ)*d) 0)
    (Finite.bddAbove_range _) (j.castLE (by omega))

private theorem prefix_max_eq_of_no_cross {Ω : Type*} (Z : ℕ → Ω → ℝ) (m H : ℕ)
    (d : ℝ) (w : Ω) (h : ∀ j : Fin (m+1), H ≤ j.val → Z j w ≤ (j.val:ℝ)*d) :
    combReturnPrefixMax Z m d w = combReturnPrefixMax Z (min m H) d w := by
  apply le_antisymm _ (prefix_max_mono Z (min_le_left _ _) d w)
  unfold combReturnPrefixMax at ⊢
  apply ciSup_le
  intro j
  by_cases hj : j.val ≤ min m H
  · exact le_ciSup (f := fun i : Fin (min m H+1) => max (Z i w-(i.val:ℝ)*d) 0)
      (Finite.bddAbove_range _) ⟨j.val,Nat.lt_succ_iff.mpr hj⟩
  · have hH : H ≤ j.val := by
      have := j.isLt
      omega
    rw [max_eq_right (sub_nonpos.2 (h j hH))]
    exact combReturnPrefixMax_nonneg Z _ _ w

theorem comb_early_stretch_moments {D : CombDesign} (hD : D.allowed) {n m : ℕ}
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ j, u j ∈ combCheckpointBand)
    (e : Fin m ↪ Fin n) {H : ℕ} (hH : 0 < H) {s : ℝ} (hs : 0 < s) :
    let μ := Measure.pi fun i => combReturnRowKernel D (label i) (u i)
    let V := combEarlyStretch D label u e H (s/16)
    MemLp V 2 μ ∧ (∫ w, V w ∂μ) ≤ 10^8/s ∧ (∫ w, V w ^ 2 ∂μ) ≤ 864000*(H:ℝ) := by
  intro μ V
  letI (i : Fin n) := comb_return_row_markov hD (label i)
  letI (i : Fin n) : IsProbabilityMeasure (combReturnRowKernel D (label i) (u i)) := inferInstance
  let ν := Measure.pi fun i : Fin m => combReturnRowKernel D (label (e i)) (u (e i))
  let Z (j : ℕ) (x : Fin m → CombRankRow) := ∑ i : Option (Fin 3),
    combReturnPrefixProcess D i (label ∘ e) (u ∘ e) j x
  let W := combReturnPrefixMax Z (min m H) (s/16)
  have hM : Measurable W :=
    measurable_combReturnPrefixMax (fun j => Finset.measurable_sum _ fun i _ =>
      measurable_combReturnPrefixProcess D i _ _ j) _ _
  have hproj : MeasurePreserving (fun (w : Fin n → CombRankRow) => w ∘ e) μ ν :=
    comb_early_product_projection (fun i => combReturnRowKernel D (label i) (u i)) e
  have hV (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ w, g (V w) ∂μ) = ∫ w, g (W w) ∂ν := by
    rw [← hproj.map_eq]
    exact (integral_map hproj.measurable.aemeasurable (hg.comp hM).aestronglyMeasurable).symm
  have hL := comb_early_conditional_prefix_second_moment hD (label ∘ e) (u ∘ e)
    (fun i => hu (e i)) hH (show 0 ≤ s/16 by positivity)
  change Integrable (fun w => W w ^ 2) ν ∧ _ at hL
  have hW : MemLp W 2 ν := (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).2 hL.1
  refine ⟨hW.comp_measurePreserving hproj, ?_, ?_⟩
  · have hmean := comb_early_conditional_exterior_mean hD (label ∘ e) (u ∘ e)
      (fun i => hu (e i)) hs
    have heq := hV id measurable_id
    simp only [id_eq] at heq
    rw [heq]
    exact (integral_mono (hW.integrable one_le_two) hmean.1
      (prefix_max_mono Z (min_le_left _ _) (s/16))).trans hmean.2
  · exact (hV (fun x => x^2) (measurable_id.pow_const _)).le.trans hL.2

private theorem four_penalties (d : ℝ) : (∑ _i : Option (Fin 3), d/4) = d := by
  have hc : Fintype.card (Option (Fin 3)) = 4 := by simp
  rw [sum_const,card_univ,hc,nsmul_eq_mul]
  norm_num
  ring

theorem comb_early_stretch_truncation {D : CombDesign} (hD : D.allowed) {n m : ℕ}
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ j, u j ∈ combCheckpointBand)
    (e : Fin m ↪ Fin n) {H : ℕ} (hH : 0 < H) {d : ℝ} (hd : 0 < d) :
    let μ := Measure.pi fun i => combReturnRowKernel D (label i) (u i)
    μ {w | combEarlyStretch D label u e m d w ≠ combEarlyStretch D label u e H d w} ≤
      4 * ENNReal.ofReal (60 * Real.exp (-((H : ℝ)*(d/4)^2/3600))) := by
  classical
  intro μ
  letI (i : Fin n) := comb_return_row_markov hD (label i)
  letI (i : Fin n) : IsProbabilityMeasure (combReturnRowKernel D (label i) (u i)) := inferInstance
  let ν := Measure.pi fun i : Fin m => combReturnRowKernel D (label (e i)) (u (e i))
  let P (i : Option (Fin 3)) := combReturnPrefixProcess D i (label ∘ e) (u ∘ e)
  let Z (j : ℕ) (x : Fin m → CombRankRow) := ∑ i, P i j x
  let f (w : Fin n → CombRankRow) := w ∘ e
  letI (i : Fin m) : IsProbabilityMeasure (combReturnRowKernel D ((label ∘ e) i) ((u ∘ e) i)) :=
    inferInstanceAs (IsProbabilityMeasure (combReturnRowKernel D (label (e i)) (u (e i))))
  have hproj : MeasurePreserving f μ ν :=
    comb_early_product_projection (fun i => combReturnRowKernel D (label i) (u i)) e
  let E (i : Option (Fin 3)) :=
    {w | ∃ j : Fin (m+1), H ≤ j.val ∧ (j.val : ℝ)*(d/4) ≤ P i j w}
  have hm (i : Option (Fin 3)) : MeasurableSet (E i) := by
    simp only [E,setOf_exists,setOf_and]
    apply MeasurableSet.iUnion
    intro j
    exact MeasurableSet.inter (MeasurableSet.const _)
      (measurableSet_le measurable_const (measurable_combReturnPrefixProcess D i _ _ j))
  have hsub : {w | combEarlyStretch D label u e m d w ≠ combEarlyStretch D label u e H d w}
      ⊆ f ⁻¹' (⋃ i, E i) := by
    intro w hw
    by_contra hn
    apply hw
    unfold combEarlyStretch
    rw [min_self]
    apply prefix_max_eq_of_no_cross
    intro j hj
    have hterm (i : Option (Fin 3)) : P i j (f w) ≤ (j.val:ℝ)*(d/4) := by
      refine le_of_not_ge fun hge => ?_
      exact hn (mem_iUnion.2 ⟨i,j,hj,hge⟩)
    calc
      Z j (f w) ≤ ∑ _i : Option (Fin 3), (j.val:ℝ)*(d/4) := sum_le_sum fun i _ => hterm i
      _ = (j.val:ℝ)*d := by rw [← mul_sum, four_penalties]
  calc
    _ ≤ μ (f ⁻¹' (⋃ i, E i)) := measure_mono hsub
    _ = ν (⋃ i, E i) := hproj.measure_preimage (MeasurableSet.iUnion hm).nullMeasurableSet
    _ ≤ ∑ i, ν (E i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Option (Fin 3), ENNReal.ofReal (60*Real.exp (-((H:ℝ)*(d/4)^2/3600))) :=
      sum_le_sum fun i _ => comb_return_prefix_late_crossing
        (comb_return_conditional_has_prefix_tail hD i (label ∘ e) (u ∘ e) (fun j => hu (e j)))
        hH (show 0 < d/4 by positivity)
    _ = _ := by
      have hc : Fintype.card (Option (Fin 3)) = 4 := by simp
      rw [sum_const,card_univ,hc,nsmul_eq_mul]
      norm_num

#print axioms comb_early_stretch_moments
#print axioms comb_early_stretch_truncation

end

end GW.LEANFULLC
