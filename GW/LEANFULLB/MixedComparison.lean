import GW.LEANFULLB.Interpolation
import GW.LEANFULLA.Brackets
import GW.LEANFBALL.FittingBalls

/-! The finite prefix comparison only uses the occupied cells.
An auxiliary visit in a tail cell lets us apply the two-visit comparison
without changing the likelihood or restricting the maximizing CDFs. -/

open Set

namespace GW.LEANFULLB

open LEANG1 LEANMIX

private def twoVisits {t u : ℝ} (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    (htu : t < u) : Schedule 1 :=
  ⟨![t, u], ⟨by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact ((by decide : ¬ (0 : Fin 2) < 0) hij).elim
    · exact htu
    · exact ((by decide : ¬ (1 : Fin 2) < 0) hij).elim
    · exact ((by decide : ¬ (1 : Fin 2) < 1) hij).elim,
    by intro i; fin_cases i; exact ht; exact hu⟩⟩

/-- Every legal occupied cell is also the reduction of one two-visit
observation. The extra visit in a tail does not enter its likelihood. -/
theorem exists_observation_reduce_eq (c : Cell) (hc : c ∈ LEANFULLA.legalCells) :
    ∃ o : Observation, reduce o = c := by
  rcases c with t | ⟨t,u⟩ | u
  · change t ∈ Ioo (0 : ℝ) 1 at hc
    have hu : (t+1)/2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
    exact ⟨(twoVisits hc hu (by linarith [hc.2]), 0), rfl⟩
  · change (t,u) ∈ orderedTriangle 0 1 at hc
    exact ⟨(twoVisits hc.1 hc.2.1 hc.2.2, 1), occupied_middle _ 0⟩
  · change u ∈ Ioo (0 : ℝ) 1 at hc
    have ht : u/2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hc.1, by linarith [hc.2]⟩
    exact ⟨(twoVisits ht hc (half_lt_self hc.1), 2), occupied_last _⟩

/-- A legal cell row admits a two-visit representation whose compact
fitting fibre contains every maximizer of the actual mixed likelihood. -/
theorem exists_sample_reduce_eq {n : ℕ} (row : Rows Cell n)
    (hrow : ∀ i, row i ∈ LEANFULLA.legalCells) :
    ∃ s : Sample n, reduce ∘ s = row ∧
      ∀ F ∈ maximizingCDFs row, F ∈ fits s := by
  choose s hs using fun i => exists_observation_reduce_eq (row i) (hrow i)
  have h : reduce ∘ s = row := funext hs
  exact ⟨s, h, fun F hF => (maximizingCDFs_reduce_iff_fits s hF.1).mp (h.symm ▸ hF)⟩

/-- The two finite prefix margins imply the single-scale comparison for
an ordinary mixed-design maximizing CDF. The statistical margins are
premises here. -/
theorem mixed_single_scale_of_prefix_margins {n : ℕ} {row : Rows Cell n}
    {s : Sample n} (hs : reduce ∘ s = row) {F : ℝ → ℝ}
    (hF : F ∈ maximizingCDFs row) {y Δ : ℝ}
    (right : LEANJ4C.SamplePrefixMargin s F y (y - Δ/4))
    (left : LEANJ4C.SamplePrefixMargin (LEANH4.reflectSample s) (LEANH4.reflectFit F)
      (1-y) (1-y-Δ/4)) :
    |F y-y| < Δ/4 := by
  exact LEANFBALL.single_scale_of_prefix_margins
    ((maximizingCDFs_reduce_iff_fits s hF.1).mp (hs.symm ▸ hF)) right left

#print axioms exists_observation_reduce_eq
#print axioms exists_sample_reduce_eq
#print axioms mixed_single_scale_of_prefix_margins

end GW.LEANFULLB
