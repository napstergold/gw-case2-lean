import GW.LEANFULLA.FixedOracleWindow

/-! One oscillation bound for all the windows on the common sample. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX

/-- The single-window mesh estimates give a common mesh radius and a
bound for the probability of any bad oscillation. -/
theorem eventual_mixed_joint_oracle_oscillation {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {d : ℕ} {y z : Fin d → ℝ} (hy : ∀ j, y j ∈ Ioo 0 1)
    {α : ℝ} (hα : 1/3 < α) (hα' : α < 1) {R : ℕ} (hR : 0 < R)
    {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ n : ℕ in atTop,
      (mixedOracleRowsProbability hμ n : Measure MixedOracleRows)
        (⋃ j : Fin d, LEANFCLT3.oscFailure
          (fun w (t : LEANG4.Window (R : ℝ)) => mixedOracleWindow (y j) α (z j) R w.1 w.2 t)
          r a) ≤ ε := by
  classical
  let P n := (mixedOracleRowsProbability hμ n : Measure MixedOracleRows)
  let C : ℝ≥0∞ := (d : ℝ≥0∞) + 1
  have hC₀ : C ≠ 0 := by simp [C]
  have hCtop : C ≠ ∞ := by simp [C]
  have hbudget : 0 < ε / C := ENNReal.div_pos hε.ne' hCtop
  let F (j : Fin d) (w : MixedOracleRows) (t : LEANG4.Window (R : ℝ)) :=
    mixedOracleWindow (y j) α (z j) R w.1 w.2 t
  have hloc (j : Fin d) : ∃ r > 0, ∀ᶠ n : ℕ in atTop,
      P n (LEANFCLT3.oscFailure (F j) r a) ≤ ε / C :=
    (mixed_oracle_window_limit hμ (hy j) hα hα' hR (z j)).oscillation a ha (ε / C) hbudget
  choose ρ hρ hsmall using hloc
  let values : Option (Fin d) → ℝ := fun j => j.elim 1 ρ
  let grid : Finset (Option (Fin d)) := Finset.univ
  have hgrid : grid.Nonempty := ⟨none, Finset.mem_univ _⟩
  let r := grid.inf' hgrid values
  have hr : 0 < r := (Finset.lt_inf'_iff hgrid).2 (fun j _ => by
    cases j with
    | none => exact zero_lt_one
    | some j => exact hρ j)
  have hrρ j : r ≤ ρ j := Finset.inf'_le values (Finset.mem_univ (some j))
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_all.mpr hsmall] with n hn
  calc
    _ ≤ ∑ j : Fin d, P n (LEANFCLT3.oscFailure (F j) r a) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin d, ε / C := by
      apply Finset.sum_le_sum
      intro j _
      refine (measure_mono ?_).trans (hn j)
      intro w hw hg
      exact hw (fun s t hst => hg s t (hst.trans_le (hrρ j)))
    _ = (ε / C) * (d : ℝ≥0∞) := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ (ε / C) * C := mul_le_mul_left' (le_add_of_nonneg_right (zero_le 1)) _
    _ = ε := ENNReal.div_mul_cancel hC₀ hCtop

#print axioms eventual_mixed_joint_oracle_oscillation

end GW.LEANFULLA
