import Mathlib.Topology.MetricSpace.Holder

/-! Sorting the visits allows regularity on the ordered triangle to be used
on the probability square. -/

open Set
open scoped NNReal

namespace GW.LEANFULLC

def closedOrdered (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2}

def orderedStrip (a b width : ℝ) : Set (ℝ × ℝ) :=
  closedOrdered a b ∩ {p | p.2 - p.1 ≤ width}

def diagonalStrip (width : ℝ) : Set (ℝ × ℝ) :=
  (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) ∩ {p | |p.2 - p.1| ≤ width}

def sortVisits (p : ℝ × ℝ) : ℝ × ℝ :=
  (min p.1 p.2, max p.1 p.2)

theorem lipschitzWith_sortVisits : LipschitzWith 1 sortVisits := by
  simpa only [sortVisits, max_self] using lipschitzWith_min.prodMk lipschitzWith_max

theorem sortVisits_mem {a b : ℝ} {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc a b) :
    sortVisits p ∈ closedOrdered a b :=
  ⟨⟨le_min hp.1.1 hp.2.1, (min_le_left _ _).trans hp.1.2⟩,
    ⟨hp.1.1.trans (le_max_left _ _), max_le hp.1.2 hp.2.2⟩,
    (min_le_left _ _).trans (le_max_left _ _)⟩

theorem sortVisits_eq_self {p : ℝ × ℝ} (hp : p.1 ≤ p.2) : sortVisits p = p := by
  rcases p with ⟨x, y⟩
  exact Prod.ext (min_eq_left hp) (max_eq_right hp)

theorem sortVisits_gap (p : ℝ × ℝ) : (sortVisits p).2 - (sortVisits p).1 = |p.2 - p.1| := by
  rcases le_total p.1 p.2 with h | h
  · simp [sortVisits, min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  · simp [sortVisits, min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

/-- A narrow strip on the probability scale stays in the physical strip,
even when the visits are reflected across the diagonal. -/
theorem sorted_clock_maps_strip {a b width δ : ℝ} {L : ℝ≥0} {Q : ℝ → ℝ}
    (hQ : LipschitzWith L Q) (hmap : MapsTo Q (Icc 0 1) (Icc a b))
    (hδ : (L : ℝ) * δ ≤ width) :
    MapsTo (sortVisits ∘ Prod.map Q Q) (diagonalStrip δ) (orderedStrip a b width) := by
  intro p hp
  refine ⟨sortVisits_mem ⟨hmap hp.1.1, hmap hp.1.2⟩, ?_⟩
  change (sortVisits (Q p.1, Q p.2)).2 - (sortVisits (Q p.1, Q p.2)).1 ≤ width
  rw [sortVisits_gap]
  have h := hQ.dist_le_mul p.2 p.1
  rw [Real.dist_eq, Real.dist_eq] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hp.2 L.coe_nonneg).trans hδ)

/-- Both coordinates can use the same Lipschitz constant, since the
product metric takes the larger of their two distances. -/
theorem lipschitzWith_sorted_clock {L : ℝ≥0} {Q : ℝ → ℝ} (hQ : LipschitzWith L Q) :
    LipschitzWith L (sortVisits ∘ Prod.map Q Q) := by
  have hpair : LipschitzWith L (Prod.map Q Q) := by
    simpa only [mul_one, max_self] using
      (hQ.comp LipschitzWith.prod_fst).prodMk (hQ.comp LipschitzWith.prod_snd)
  simpa only [one_mul] using lipschitzWith_sortVisits.comp hpair

#print axioms sorted_clock_maps_strip
#print axioms lipschitzWith_sorted_clock

end GW.LEANFULLC
