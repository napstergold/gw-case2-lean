import GW.LEANFULLC.CombCollarMeasure

/-! A two-sided collar bound also applies to the filler, whose
eliminated region subtracts the old strip intervals. -/

open Set MeasureTheory
open scoped ENNReal

namespace GW.LEANFULLC

def combIntervalBoundary {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ε : ℝ) : Set ℝ :=
  ⋃ j ∈ s, Icc (a j-ε) (a j+ε) ∪ Icc (b j-ε) (b j+ε)

/-- The two endpoint collars of each interval cost at most four
times the radius, including overlaps and degenerate intervals. -/
theorem comb_interval_boundary_measure {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    volume (combIntervalBoundary s a b ε) ≤ ENNReal.ofReal (4*ε*s.card) := by
  let J := fun j => Icc (a j-ε) (a j+ε) ∪ Icc (b j-ε) (b j+ε)
  have hlen (j : ι) : volume (J j) ≤ ENNReal.ofReal (4*ε) := by
    refine (measure_union_le _ _).trans_eq ?_
    rw [Real.volume_Icc, Real.volume_Icc,
      show a j+ε-(a j-ε) = 2*ε by ring, show b j+ε-(b j-ε) = 2*ε by ring,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc
    _ ≤ ∑ j ∈ s, volume (J j) := measure_biUnion_finset_le s J
    _ ≤ ∑ _j ∈ s, ENNReal.ofReal (4*ε) := Finset.sum_le_sum fun j _ => hlen j
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

private theorem comb_endpoint_predicates {c x y ε : ℝ}
    (hy : |y-x| ≤ ε) (hx : x ∉ Icc (c-ε) (c+ε)) :
    (c ≤ y ↔ c ≤ x) ∧ (y ≤ c ↔ x ≤ c) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  rcases lt_or_ge x (c-ε) with h | h
  · have hx' : x < c := by linarith only [h₁,h₂,h]
    have hy' : y < c := by linarith only [h₂,h]
    simp [hx'.le, hy'.le, not_le.mpr hx', not_le.mpr hy']
  · have h' : c+ε < x := lt_of_not_ge (fun ht => hx ⟨h,ht⟩)
    have hx' : c < x := by linarith only [h₁,h₂,h']
    have hy' : c < y := by linarith only [h₁,h']
    simp [hx'.le, hy'.le, not_le.mpr hx', not_le.mpr hy']

/-- A displacement by at most the smoothing radius cannot cross
an endpoint when the original point lies outside the collars.
The two predicate equalities also apply to open or half-open
pieces and to Boolean combinations such as the filler region. -/
theorem comb_interval_boundary_stable {ι : Type*} {s : Finset ι} {a b : ι → ℝ}
    {ε x y : ℝ} (hx : x ∉ combIntervalBoundary s a b ε) (hy : |y-x| ≤ ε) :
    ∀ j ∈ s, ((a j ≤ y ↔ a j ≤ x) ∧ (y ≤ a j ↔ x ≤ a j)) ∧
      ((b j ≤ y ↔ b j ≤ x) ∧ (y ≤ b j ↔ x ≤ b j)) := by
  intro j hj
  exact ⟨comb_endpoint_predicates hy (fun h => hx (mem_iUnion₂.mpr ⟨j,hj,Or.inl h⟩)),
    comb_endpoint_predicates hy (fun h => hx (mem_iUnion₂.mpr ⟨j,hj,Or.inr h⟩))⟩

#print axioms comb_interval_boundary_measure
#print axioms comb_interval_boundary_stable

end GW.LEANFULLC
