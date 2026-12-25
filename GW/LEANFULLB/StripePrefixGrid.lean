import GW.LEANI4.Brackets

/-! Equal-probability brackets for prefixes of a coordinate in the unit interval. -/

open Classical MeasureTheory ProbabilityTheory Set

namespace GW.LEANFULLB

private theorem cdf_unit_endpoints {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hunit : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1) :
    cdf μ 0 = 0 ∧ cdf μ 1 = 1 := by
  have h0 : μ (Iic 0) = 0 := by
    have h : ∀ᵐ x ∂μ, x ∉ Iic (0 : ℝ) := hunit.mono fun _ hx => not_le_of_gt hx.1
    simpa only [not_not, setOf_mem_eq] using ae_iff.mp h
  have h1 : μ (Iic 1) = 1 := by
    rw [← measure_univ (μ := μ)]
    exact measure_congr (hunit.mono fun x hx =>
      propext (show x ∈ Iic 1 ↔ x ∈ univ from iff_of_true hx.2.le (mem_univ x)))
  simp [cdf_eq_real, measureReal_def, h0, h1]

set_option maxHeartbeats 500000 in
/-- Each cutoff can be bracketed by two of at most `m+1` deterministic
cutoffs whose probability gap is at most `1/m`. The CDF may have flat parts. -/
theorem exists_stripe_prefix_grid {μ : Measure ℝ} [IsProbabilityMeasure μ] [NoAtoms μ]
    (hunit : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1) {m : ℕ} (hm : 0 < m) :
    ∃ g : Fin (m+1) → ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∃ i j,
      g i ≤ t ∧ t ≤ g j ∧ μ.real (Ioc (g i) (g j)) ≤ 1/(m : ℝ) := by
  obtain ⟨h0, h1⟩ := cdf_unit_endpoints hunit
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hgrid (k : ℕ) (hk : k ≤ m) :
      ∃ x ∈ Icc (0 : ℝ) 1, cdf μ x = (k : ℝ)/m ∧ (k = 0 → x = 0) ∧ (k = m → x = 1) := by
    by_cases hk0 : k = 0
    · subst k
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h0], fun _ => rfl,
        fun h => (hm.ne' h.symm).elim⟩
    · by_cases hkm : k = m
      · subst k
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [h1, hmR.ne'], fun h => (hk0 h).elim, fun _ => rfl⟩
      · have hr : (k : ℝ)/m ∈ Icc (cdf μ 0) (cdf μ 1) := by
          rw [h0, h1]
          exact ⟨by positivity, (div_le_one hmR).mpr (Nat.cast_le.mpr hk)⟩
        obtain ⟨x, hx, he⟩ := intermediate_value_Icc zero_le_one
          (GW.LEANI4.continuous_cdf_of_noAtoms μ).continuousOn hr
        exact ⟨x, hx, he, fun h => (hk0 h).elim, fun h => (hkm h).elim⟩
  let g (k : ℕ) := if hk : k ≤ m then Classical.choose (hgrid k hk) else 1
  have hg (k : ℕ) (hk : k ≤ m) := Classical.choose_spec (hgrid k hk)
  have hc (k : ℕ) (hk : k ≤ m) : cdf μ (g k) = (k : ℝ)/m := by
    dsimp only [g]
    rw [dif_pos hk]
    exact (hg k hk).2.1
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [dif_pos (Nat.zero_le m)]
    exact (hg 0 (Nat.zero_le m)).2.2.1 rfl
  have hgm : g m = 1 := by
    dsimp only [g]
    rw [dif_pos le_rfl]
    exact (hg m le_rfl).2.2.2 rfl
  refine ⟨fun k => g k, ?_⟩
  intro t ht
  have hex : ∃ k, t ≤ g k := ⟨m, hgm.symm ▸ ht.2⟩
  let k := Nat.find hex
  have hk : k ≤ m := Nat.find_min' hex (hgm.symm ▸ ht.2)
  have htk : t ≤ g k := Nat.find_spec hex
  by_cases hk0 : k = 0
  · have he : t = g 0 := le_antisymm (hk0 ▸ htk) (hg0.symm ▸ ht.1)
    exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, he.ge, he.le, by simp [hmR.le]⟩
  · have hlow : g (k-1) ≤ t := le_of_lt (lt_of_not_ge
      (Nat.find_min hex (show k-1 < k by omega)))
    have hkm : k-1 ≤ m := by omega
    refine ⟨⟨k-1, by omega⟩, ⟨k, by omega⟩, hlow, htk, ?_⟩
    change μ.real (Ioc (g (k-1)) (g k)) ≤ _
    have he : Ioc (g (k-1)) (g k) = Iic (g k) \ Iic (g (k-1)) := by
      ext x
      simp only [mem_Ioc, mem_diff, mem_Iic, not_le, and_comm]
    rw [he, measureReal_diff (Iic_subset_Iic.mpr (hlow.trans htk)) measurableSet_Iic,
      ← cdf_eq_real, ← cdf_eq_real, hc k hk, hc (k-1) hkm,
      Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one, ← sub_div]
    simp

#print axioms exists_stripe_prefix_grid

end GW.LEANFULLB
