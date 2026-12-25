import GW.LEANFULLC.CombEarlyToothMoments
import GW.LEANFULLC.CombEarlyLocalPrefix
import GW.LEANFULLC.CombEarlyLocalAverage

/-! Conditional second moments for the errors from one cell. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

def combEarlyOracleSum {n : ℕ} (u : Fin n → ℝ) (J : Finset (Fin n))
    (w : Fin n → CombRankRow) : ℝ :=
  ∑ i ∈ J, combReturnScore (w i).2 (u i) (w i).1

def combEarlyToothMinimum {n : ℕ} (u : Fin n → ℝ) {e l : ℕ}
    (E : Fin e ↪ Fin n) (L : Fin l ↪ Fin n) (w : Fin n → CombRankRow) : ℝ :=
  max 0 (min (combEarlyOracleSum u (univ.map E) w) (-combEarlyOracleSum u (univ.map L) w))

def combEarlyDiscrepancyMax {n m : ℕ} (D : CombDesign) (label : Fin n → Fin 3)
    (u : Fin n → ℝ) (e : Fin m ↪ Fin n) (i : Fin 3) (w : Fin n → CombRankRow) : ℝ :=
  combReturnPrefixMax (combReturnPrefixProcess D (some i) (label ∘ e) (u ∘ e)) m 0 (w ∘ e)

theorem measurable_combEarlyOracleSum {n : ℕ} (u : Fin n → ℝ) (J : Finset (Fin n)) :
    Measurable (combEarlyOracleSum u J) :=
  Finset.measurable_sum _ fun i _ => (measurable_combReturnScore _).comp (measurable_pi_apply i)

theorem measurable_combEarlyDiscrepancyMax {n m : ℕ} (D : CombDesign)
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (e : Fin m ↪ Fin n) (i : Fin 3) :
    Measurable (combEarlyDiscrepancyMax D label u e i) :=
  (measurable_combReturnPrefixMax
    (measurable_combReturnPrefixProcess D (some i) (label ∘ e) (u ∘ e)) _ _).comp
    (measurable_pi_lambda _ fun a => measurable_pi_apply (e a))

theorem comb_early_discrepancy_max_moment {D : CombDesign} (hD : D.allowed) {n m : ℕ}
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ i, u i ∈ combCheckpointBand)
    (e : Fin m ↪ Fin n) (i : Fin 3) :
    let μ := Measure.pi fun a => combReturnRowKernel D (label a) (u a)
    let R := combEarlyDiscrepancyMax D label u e i
    MemLp R 2 μ ∧ (∫ w, R w ^ 2 ∂μ) ≤ 54000*m := by
  simpa only [combEarlyDiscrepancyMax, sum_singleton, card_singleton, Nat.cast_one, one_pow, one_mul]
    using comb_early_local_prefix_moment hD label u hu e {some i}

theorem comb_early_buffer_moment {D : CombDesign} (hD : D.allowed) {n m : ℕ}
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ i, u i ∈ combCheckpointBand)
    (e : Fin m ↪ Fin n) :
    let μ := Measure.pi fun a => combReturnRowKernel D (label a) (u a)
    let W := combEarlyStretch D label u e m 0
    MemLp W 2 μ ∧ (∫ w, W w ^ 2 ∂μ) ≤ 864000*m := by
  intro μ W
  have hw : W = fun w => combReturnPrefixMax (fun a z =>
      ∑ i : Option (Fin 3), combReturnPrefixProcess D i (label ∘ e) (u ∘ e) a z) m 0 (w ∘ e) := by
    funext w
    simp only [W, combEarlyStretch, min_self]
  rw [hw]
  have hm := comb_early_local_prefix_moment hD label u hu e univ
  have hc : (((univ : Finset (Option (Fin 3))).card : ℝ)^2)*(54000*m) = 864000*m := by
    simp only [card_univ, Fintype.card_option, Fintype.card_fin]
    norm_num
    ring
  exact ⟨hm.1,hm.2.trans_eq hc⟩

set_option maxHeartbeats 600000 in
/-- All four estimates use the count scale of the same cell. -/
theorem comb_early_cell_conditional_moments {D : CombDesign} (hD : D.allowed)
    {n e g l b : ℕ} (label : Fin n → Fin 3) (u : Fin n → ℝ)
    (hu : ∀ i, u i ∈ combCheckpointBand) (E : Fin e ↪ Fin n) (G : Fin g ↪ Fin n)
    (L : Fin l ↪ Fin n) (B : Fin b ↪ Fin n) (hEL : Disjoint (univ.map E) (univ.map L))
    {N : ℝ} (hN : 1568/3 ≤ N) (he₀ : N/8 ≤ e) (he₁ : (e:ℝ) ≤ N)
    (hl₀ : N/8 ≤ l) (hl₁ : (l:ℝ) ≤ N)
    (hg : (g:ℝ) ≤ D.filler*D.theta*N) (hb : (b:ℝ) ≤ D.filler*N/4) :
    let μ := Measure.pi fun i => combReturnRowKernel D (label i) (u i)
    let Y := combEarlyToothMinimum u E L
    let X w := |combEarlyOracleSum u (univ.map G) w|
    let R w := combEarlyDiscrepancyMax D label u E 1 w +
      combEarlyDiscrepancyMax D label u G 0 w + combEarlyDiscrepancyMax D label u L 2 w
    let W := combEarlyStretch D label u B b 0
    (MemLp Y 2 μ ∧ (1/1000:ℝ)*Real.sqrt N ≤ (∫ w, Y w ∂μ) ∧
      (∫ w, Y w^2 ∂μ) ≤ 196*N) ∧
    (MemLp X 2 μ ∧ (∫ w, X w ^ 2 ∂μ) ≤ 196*(D.filler*D.theta*N)) ∧
    (MemLp R 2 μ ∧ (∫ w, R w ^ 2 ∂μ) ≤ 490000*N) ∧
    (MemLp W 2 μ ∧ (∫ w, W w ^ 2 ∂μ) ≤ 250000*(D.filler*N)) := by
  classical
  intro μ Y X R W
  letI (i : Fin n) := comb_return_row_markov hD (label i)
  letI (i : Fin n) : IsProbabilityMeasure (combReturnRowKernel D (label i) (u i)) := inferInstance
  let R₁ := combEarlyDiscrepancyMax D label u E 1
  let R₀ := combEarlyDiscrepancyMax D label u G 0
  let R₂ := combEarlyDiscrepancyMax D label u L 2
  have hN₀ : 0 ≤ N := by linarith only [hN]
  have hcard {m : ℕ} (f : Fin m ↪ Fin n) : ((univ.map f).card:ℝ) = m := by simp
  have hY := comb_early_tooth_moments hD label u hu _ _ hEL hN
    (by simpa only [hcard] using he₀) (by simpa only [hcard] using he₁)
    (by simpa only [hcard] using hl₀)
  have hX := comb_early_score_sum_variance hD label u hu (univ.map G)
  have hgl : (g:ℝ) ≤ N := hg.trans (mul_le_of_le_one_left hN₀
    (mul_le_one₀ (hD.2.2.2.2.2.2.2.2.2.1.trans (by norm_num)) hD.2.2.1.le
      (hD.2.2.2.1.trans (by norm_num))))
  obtain ⟨hR₁,hR₁m⟩ := comb_early_discrepancy_max_moment hD label u hu E 1
  obtain ⟨hR₀,hR₀m⟩ := comb_early_discrepancy_max_moment hD label u hu G 0
  obtain ⟨hR₂,hR₂m⟩ := comb_early_discrepancy_max_moment hD label u hu L 2
  obtain ⟨hW,hWm⟩ := comb_early_buffer_moment hD label u hu B
  have hR : MemLp R 2 μ := (hR₁.add hR₀).add hR₂
  refine ⟨hY,⟨(hX.1.mono_exponent (p := 2) (by norm_num)).abs,?_⟩,⟨hR,?_⟩,hW,?_⟩
  · change (∫ w, |combEarlyOracleSum u (univ.map G) w|^2 ∂μ) ≤ _
    simp only [sq_abs]
    exact (hX.2.2.2.trans_eq (congrArg (196*·) (hcard G))).trans
      (mul_le_mul_of_nonneg_left hg (by norm_num))
  · calc
      _ ≤ ∫ w, 3*(R₁ w ^ 2+R₀ w ^ 2+R₂ w ^ 2) ∂μ :=
        integral_mono hR.integrable_sq
          (((hR₁.integrable_sq.add hR₀.integrable_sq).add hR₂.integrable_sq).const_mul _)
          (fun w => by
            change (R₁ w+R₀ w+R₂ w)^2 ≤ _
            nlinarith only [sq_nonneg (R₁ w-R₀ w),sq_nonneg (R₁ w-R₂ w),sq_nonneg (R₀ w-R₂ w)])
      _ ≤ _ := by
        rw [integral_const_mul, integral_add (f := fun w => R₁ w ^ 2+R₀ w ^ 2)
          (g := fun w => R₂ w ^ 2) (hR₁.integrable_sq.add hR₀.integrable_sq) hR₂.integrable_sq,
          integral_add hR₁.integrable_sq hR₀.integrable_sq]
        linarith only [hR₁m,hR₀m,hR₂m,he₁,hgl,hl₁,hN₀]
  · exact hWm.trans (by linarith only [hb,hN₀,mul_nonneg hD.2.2.2.2.2.2.2.2.1.le hN₀])

#print axioms comb_early_cell_conditional_moments

end

end GW.LEANFULLC
