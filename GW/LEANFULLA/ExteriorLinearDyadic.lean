import GW.LEANFULLA.ExteriorBandGeometry

/-! Sum the expected linearized error over dyadic partner distances. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)

private theorem exterior_sqrt_dyadic_sum {A d : ℝ} (hA : 0 ≤ A) (hd : 0 < d) (K : ℕ)
    (cost : ℕ → ℝ) (hcost : ∀ i < K, cost i ≤ 384 * Real.sqrt (A/(d*2^i))) :
    ∑ i ∈ Finset.range K, cost i ≤
      384 * Real.sqrt (A/d) / (1 - (2 : ℝ) ^ (-(1/2 : ℝ))) := by
  have hscale (x : ℝ) (hx : 0 ≤ x) :
      384 * Real.sqrt (A/x) = (384 * Real.sqrt A) * x ^ (-(1/2 : ℝ)) := by
    rw [Real.sqrt_div hA, Real.rpow_neg hx, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_assoc]
  rw [hscale d hd.le]
  refine LEANP13.dyadic_band_cost hd (by norm_num : (0:ℝ) < 1/2) (by positivity) K cost fun i hi => ?_
  exact (hcost i hi).trans_eq (hscale _ (by positivity))

/-- On one orientation, the clipped partners can include either band
endpoint. The mean bound is uniform in the number of bands. -/
theorem mixed_linearized_dyadic_expectation (μ : Design)
    [IsProbabilityMeasure (cellLaw μ)] (n : ℕ)
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (upper : Bool) {l u y m d : ℝ} (hlu : l ≤ u)
    (hm : 0 < m) (hmd : m ≤ d) (hl : y-d ≤ l) (hu : u ≤ y+d)
    (K : ℕ) (B : ℕ → Set ℝ) (hB : ∀ i < K, MeasurableSet (B i))
    (hside : ∀ i < K, let e := d*(2:ℝ)^i
      B i ⊆ if upper then Icc (y-2*e) (y-e) else Icc (y+e) (y+2*e)) :
    ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
      (∀ s (S : Set ℝ) (F : ℝ → ℝ), OrdConnected S → Monotone F →
        (∀ i < K, ∀ v ∈ B i, |F v-v| ≤ m) →
        ∑ i ∈ Finset.range K,
          |linearExteriorDiscrepancy μ s upper (Icc l u ∩ S) (B i) y F| ≤ V s) ∧
      (∫ s, V s ∂cellSampleLaw μ n) ≤
        384 * Real.sqrt (n*(3*M)*(u-l)*m/d) / (1 - (2 : ℝ) ^ (-(1/2 : ℝ))) := by
  classical
  let P := cellSampleLaw μ n
  let A := (n:ℝ)*(3*M)*(u-l)*m
  let e (i : ℕ) := d*(2:ℝ)^i
  have hd := hm.trans_le hmd
  have he i : d ≤ e i := le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))
  have hlu' := sub_nonneg.mpr hlu
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hband i (hi : i < K) : ∃ W : CellSample n → ℝ, Measurable W ∧ Integrable W P ∧
      (∀ s (S : Set ℝ) (F : ℝ → ℝ), OrdConnected S → Monotone F →
        (∀ v ∈ B i, |F v-v| ≤ m) →
        |linearExteriorDiscrepancy μ s upper (Icc l u ∩ S) (B i) y F| ≤ W s) ∧
      (∫ s, W s ∂P) ≤ 384 * Real.sqrt (A/e i) := by
    have he₀ := hd.trans_le (he i)
    have hl' : y-e i ≤ l := by linarith [he i]
    have hu' : u ≤ y+e i := by linarith [he i]
    have h := hside i hi
    change B i ⊆ (if upper then Icc (y-2*e i) (y-e i) else Icc (y+e i) (y+2*e i)) at h
    cases upper
    · exact mixed_linearized_clipped_band_expectation μ n hJ hbase hM hcap false hlu
        (by linarith) hm (hmd.trans (he i)) (by linarith) hl' hu'
        (Or.inl ⟨le_rfl,le_rfl⟩) (hB i hi) h
    · exact mixed_linearized_clipped_band_expectation μ n hJ hbase hM hcap true hlu
        (by linarith) hm (hmd.trans (he i)) (by linarith) hl' hu'
        (Or.inr ⟨le_rfl,le_rfl⟩) (hB i hi) h
  choose W hWm hWI hWdom hWmean using hband
  let U (i : ℕ) := if hi : i < K then W i hi else fun _ => 0
  have hU i hi : U i = W i hi := dif_pos hi
  have hUI i (hi : i ∈ Finset.range K) : Integrable (U i) P :=
    hU i (Finset.mem_range.mp hi) ▸ hWI i (Finset.mem_range.mp hi)
  refine ⟨fun s => ∑ i ∈ Finset.range K, U i s,
    Finset.measurable_sum _ (fun i hi => hU i (Finset.mem_range.mp hi) ▸
      hWm i (Finset.mem_range.mp hi)), integrable_finset_sum _ hUI, ?_, ?_⟩
  · intro s S F hS hF herr
    apply Finset.sum_le_sum
    intro i hi
    rw [hU i (Finset.mem_range.mp hi)]
    exact hWdom i (Finset.mem_range.mp hi) s S F hS hF (herr i (Finset.mem_range.mp hi))
  · rw [integral_finset_sum _ hUI]
    apply exterior_sqrt_dyadic_sum hA hd
    intro i hi
    rw [hU i hi]
    exact hWmean i hi

#print axioms mixed_linearized_dyadic_expectation

end GW.LEANFULLA
