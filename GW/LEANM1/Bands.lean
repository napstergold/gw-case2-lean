import GW.LEANL1.Centered

/-! Summation on a shared event for a finite set of partner bands. -/

open MeasureTheory
open scoped ENNReal BigOperators

namespace GW.LEANM1

open GW.LEANEMP (centeredCount)

/-- Centering commutes with finite band decomposition. The good event is
simultaneous in the class index, which may be chosen after sampling. -/
theorem centered_bands {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (Q : Measure Ω) (P : Measure X) {n N : ℕ} (sample : Fin n → Ω → X)
    (g : Fin N → ι → X → ℝ) (tail : Fin N → ℝ≥0∞) (bound : Fin N → ℝ)
    (hint : ∀ j k, Integrable (g j k) P)
    (hband : ∀ j, ∃ bad : Set Ω, MeasurableSet bad ∧ Q bad ≤ tail j ∧
      ∀ ω ∉ bad, ∀ k, |centeredCount P (fun i => sample i ω) (g j k)| ≤ bound j) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ Q bad ≤ ∑ j, tail j ∧
      ∀ ω ∉ bad, ∀ k, |centeredCount P (fun i => sample i ω)
        (fun x => ∑ j, g j k x)| ≤ ∑ j, bound j := by
  classical
  choose bad hbad htail hgood using hband
  refine ⟨⋃ j, bad j, MeasurableSet.iUnion hbad, ?_, ?_⟩
  · exact (measure_iUnion_le _).trans (by rw [tsum_fintype]; exact Finset.sum_le_sum fun j _ => htail j)
  · intro ω hω k
    have hlinear : centeredCount P (fun i => sample i ω) (fun x => ∑ j, g j k x) =
        ∑ j, centeredCount P (fun i => sample i ω) (g j k) := by
      simp only [centeredCount, integral_finset_sum _ (fun j _ => hint j k),
        Finset.mul_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i j => g j k (sample i ω))]
    rw [hlinear]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
      hgood j ω (fun hj => hω (Set.mem_iUnion.mpr ⟨j, hj⟩)) k)

/-- Finite geometric decay gives a bound independent of the last band.
It handles both losses and geometric allocations of failure probability. -/
theorem band_geometric_sum {N : ℕ} {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hq₁ : q < 1) {b : Fin N → ℝ} (hb : ∀ j, b j ≤ A * q^(j : ℕ)) :
    (∑ j, b j) ≤ A / (1-q) := by
  calc
    _ ≤ ∑ j : Fin N, A * q^(j : ℕ) := Finset.sum_le_sum fun j _ => hb j
    _ = A * ∑ j ∈ Finset.range N, q^j := by
      rw [Finset.mul_sum]
      exact Fin.sum_univ_eq_sum_range (fun j => A * q^j) N
    _ ≤ _ := by
      have hd := sub_pos.mpr hq₁
      apply (le_div_iff₀ hd).2
      rw [mul_assoc, show 1-q = -(q-1) by ring, mul_neg, geom_sum_mul]
      nlinarith [mul_nonneg hA (pow_nonneg hq N)]

/-- Geometric deviations and confidence allocations yield one exception
whose loss and probability budgets are independent of the number of bands. -/
theorem centered_bands_geometric {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (Q : Measure Ω) (P : Measure X) {n N : ℕ} (sample : Fin n → Ω → X)
    (g : Fin N → ι → X → ℝ) {A p q s : ℝ}
    (hA : 0 ≤ A) (hp : 0 ≤ p) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hs : 0 ≤ s) (hs₁ : s < 1) (hint : ∀ j k, Integrable (g j k) P)
    (hband : ∀ j : Fin N, ∃ bad : Set Ω, MeasurableSet bad ∧
      Q bad ≤ ENNReal.ofReal (p * s^(j : ℕ)) ∧
      ∀ ω ∉ bad, ∀ k, |centeredCount P (fun i => sample i ω) (g j k)| ≤ A * q^(j : ℕ)) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ Q bad ≤ ENNReal.ofReal (p / (1-s)) ∧
      ∀ ω ∉ bad, ∀ k, |centeredCount P (fun i => sample i ω)
        (fun x => ∑ j, g j k x)| ≤ A / (1-q) := by
  obtain ⟨bad, hbad, hmass, hdev⟩ := centered_bands Q P sample g _ _ hint hband
  refine ⟨bad, hbad, hmass.trans ?_, fun ω hω k =>
    (hdev ω hω k).trans (band_geometric_sum hA hq hq₁ fun _ => le_rfl)⟩
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hp (pow_nonneg hs _))]
  exact ENNReal.ofReal_le_ofReal (band_geometric_sum hp hs hs₁ fun _ => le_rfl)

#print axioms centered_bands
#print axioms band_geometric_sum
#print axioms centered_bands_geometric

end GW.LEANM1
