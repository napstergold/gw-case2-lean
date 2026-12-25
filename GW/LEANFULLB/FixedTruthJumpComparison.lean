import GW.LEANFULLB.FixedTruthSelection
import GW.LEANFULLB.FixedTruthBlock
import GW.LEANFULLB.FixedTruthAgreement
import GW.LEANFULLB.MixedClock

/-! The score between two occupied jumps and the averaging step of the
translation comparison in S15.4. -/

open Function MeasureTheory Set
open scoped BigOperators

namespace GW.LEANFULLB

open LEANMIX (Cell Design cellMass)
open private maximizingCDFs_mass_pos from GW.LEANFULLB.FixedTruthAgreement

theorem exists_mixed_original_selection {a b : ℝ} (hab : a < b) (ν : ProbabilityMeasure ℝ)
    {f : ℝ → ℝ} (hf : EventDensity a b ν f) (μ : Design)
    (hμ : (∑' j, μ j univ) = 1) (t : ℝ) :
    ∃ choose, IsSelection (mixedSamples μ) (fun _ => mixedOriginalMaximizers a b ν) choose t := by
  obtain ⟨e, he, ha, hb⟩ := eventDensity_orderIso hab ν hf
  exact ⟨_, mixed_original_leastOccupied_selection ν e he ha hb μ hμ t⟩

/-- Both directions are feasible between jumps of the least fit, so
the fitted likelihood score over the half-open block vanishes. -/
theorem leastOccupied_score_zero_between_jumps {n : ℕ} {row : Rows Cell n}
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1)
    (htruth : ∀ i, 0 < cellMass id (row i))
    {a b : ℝ} (ha : leastOccupiedJump row a) (hb : leastOccupiedJump row b) :
    (∑ i, blockRowScore (Ico a b) (leastOccupiedValue row) (row i)) = 0 := by
  have hF := (leastOccupiedValue_maximizes hgrid htruth).1
  have he := cellEndpoints_subset_labelledGrid row
  have hpos := maximizingCDFs_mass_pos hF htruth fun i => (he i).trans hgrid
  have hmem {t : ℝ} (ht : leastOccupiedJump row t) : t ∈ labelledGrid row :=
    mem_labelledGrid.mpr (exists_label_of_leastOccupiedJump ht)
  exact le_antisymm
    (block_score_nonpos_of_right_jump hgrid he hF hpos (hmem hb)
      (fun _ _ h => leastOccupiedJump_increases hb h))
    (block_score_nonneg_of_left_jump hgrid he hF hpos (hmem ha) (leastOccupiedJump_value_pos ha)
      (fun _ _ h => leastOccupiedJump_increases ha h))

/-- Jump exclusion on a window with two tail anchors forces agreement
at every intermediate point for all maximizing interpolations. -/
theorem maximizingCDFs_agree_on_jumpFree_interval {n : ℕ} {row : Rows Cell n}
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1)
    (htruth : ∀ i, 0 < cellMass id (row i)) {u y v : ℝ}
    (huy : u ≤ y) (hyv : y ≤ v)
    (hu : ∃ i, row i = .inl u ∨ row i = .inr (.inr u))
    (hv : ∃ i, row i = .inl v ∨ row i = .inr (.inr v))
    (hjump : ∀ t ∈ Ioc u v, ¬ leastOccupiedJump row t) :
    ∀ F ∈ maximizingCDFs row, F y = leastOccupiedValue row y := by
  have he i := (cellEndpoints_subset_labelledGrid row i).trans hgrid
  have hv1 : v < 1 := by
    obtain ⟨i, hi | hi⟩ := hv
    · exact (he i (by simp [hi, cellEndpoints])).2
    · exact (he i (by simp [hi, cellEndpoints])).2
  exact maximizingCDFs_agree_between_tails htruth he huy hyv hu hv
    (leastOccupiedValue_maximizes hgrid htruth).1
    (leastOccupiedValue_eq_of_noJump (huy.trans hyv) hv1 hjump)

/-- An increasing change of coordinates sends the jump event of a cell
to that of its image cell. -/
theorem leastOccupiedJump_interval_preimage {n : ℕ} (ψ : ℝ ≃o ℝ) (h1 : ψ 1 = 1) (a b : ℝ) :
    (fun row : Rows Cell n => mapOccupiedCoords ψ ∘ row) ⁻¹'
      {row | ∃ t ∈ Ioc (ψ a) (ψ b), leastOccupiedJump row t} =
      {row | ∃ t ∈ Ioc a b, leastOccupiedJump row t} := by
  ext row
  constructor
  · rintro ⟨t, ht, hj⟩
    refine ⟨ψ.symm t, ⟨?_, ?_⟩, ?_⟩
    · exact ψ.lt_iff_lt.mp (by simpa using ht.1)
    · exact ψ.le_iff_le.mp (by simpa using ht.2)
    · apply (leastOccupiedJump_mapped ψ.strictMono h1 row (ψ.symm t)).mp
      simpa only [ψ.apply_symm_apply] using hj
  · rintro ⟨t, ht, hj⟩
    exact ⟨ψ t, ⟨ψ.strictMono ht.1, ψ.monotone ht.2⟩,
      (leastOccupiedJump_mapped ψ.strictMono h1 row t).mpr hj⟩

/-- Average the comparison of the original probability of a hit in
the target cell with the probability under each translated law. -/
theorem leastOccupiedJump_probability_le_average {n m : ℕ} (hm : 0 < m)
    (P : Measure (Rows Cell n)) (ψ : Fin m → ℝ ≃o ℝ) (h1 : ∀ i, ψ i 1 = 1)
    (a b : ℝ) (u v : Fin m → ℝ) (hu : ∀ i, ψ i (u i) = a) (hv : ∀ i, ψ i (v i) = b)
    (δ : ℝ)
    (hclose : ∀ i, P.real {row | ∃ t ∈ Ioc a b, leastOccupiedJump row t} ≤
      (P.map (fun row : Rows Cell n => mapOccupiedCoords (ψ i) ∘ row)).real
        {row | ∃ t ∈ Ioc a b, leastOccupiedJump row t} + δ) :
    P.real {row | ∃ t ∈ Ioc a b, leastOccupiedJump row t} ≤
      (∑ i : Fin m, P.real {row | ∃ t ∈ Ioc (u i) (v i), leastOccupiedJump row t}) / m + δ := by
  let A := {row : Rows Cell n | ∃ t ∈ Ioc a b, leastOccupiedJump row t}
  let B (i : Fin m) := {row : Rows Cell n | ∃ t ∈ Ioc (u i) (v i), leastOccupiedJump row t}
  have h (i : Fin m) : P.real A ≤ P.real (B i) + δ := by
    have hpre := leastOccupiedJump_interval_preimage (n := n) (ψ i) (h1 i) (u i) (v i)
    rw [hu i, hv i] at hpre
    have hmap : Measurable (fun row : Rows Cell n => mapOccupiedCoords (ψ i) ∘ row) :=
      measurable_pi_lambda _ fun j =>
        (measurable_mapOccupiedCoords (ψ i).continuous.measurable).comp (measurable_pi_apply j)
    have heq : (P.map (fun row : Rows Cell n => mapOccupiedCoords (ψ i) ∘ row)).real A =
        P.real (B i) := by
      rw [measureReal_def, Measure.map_apply hmap (measurableSet_leastOccupiedJump_hit measurableSet_Ioc),
        hpre, measureReal_def]
    exact heq ▸ hclose i
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  change P.real A ≤ (∑ i : Fin m, P.real (B i)) / m + δ
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiv : P.real A ≤ ((∑ i : Fin m, P.real (B i)) + m * δ) / m :=
    (le_div_iff₀ hm').mpr (by simpa only [mul_comm] using hsum)
  simpa only [add_div, mul_comm (m : ℝ) δ, mul_div_cancel_right₀ δ hm'.ne'] using hdiv

#print axioms exists_mixed_original_selection
#print axioms leastOccupied_score_zero_between_jumps
#print axioms maximizingCDFs_agree_on_jumpFree_interval
#print axioms leastOccupiedJump_interval_preimage
#print axioms leastOccupiedJump_probability_le_average

end GW.LEANFULLB
