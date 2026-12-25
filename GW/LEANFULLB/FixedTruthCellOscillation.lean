import GW.LEANFULLB.FixedTruthConditionalPrefix

/-! A cell has at most one nonempty prefix per recorded coordinate.
This lets finite-sum Bernstein control all prefixes and left limits. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Design)
open LEANFULLA (cellLaw)

noncomputable section

private def recordValue : ℝ ⊕ Unit → ℝ :=
  Sum.elim id (fun _ => 0)

def fixedTruthRecordIndices {n : ℕ} (record : Rows (ℝ ⊕ Unit) n) (S : Set ℝ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => record i ∈ Sum.inl '' S)

private theorem mem_fixedTruthRecordIndices {n : ℕ} {record : Rows (ℝ ⊕ Unit) n}
    {S : Set ℝ} {i : Fin n} :
    i ∈ fixedTruthRecordIndices record S ↔ record i ∈ Sum.inl '' S := by
  classical
  simp [fixedTruthRecordIndices]

private theorem lower_prefix_eq {n : ℕ} (record : Rows (ℝ ⊕ Unit) n)
    {S T : Set ℝ} (hT : IsLowerSet T) :
    fixedTruthRecordIndices record (S ∩ T) = ∅ ∨
      ∃ i : Fin n, fixedTruthRecordIndices record (S ∩ T) =
        fixedTruthRecordIndices record (S ∩ Iic (recordValue (record i))) := by
  classical
  by_cases hEmpty : fixedTruthRecordIndices record (S ∩ T) = ∅
  · exact Or.inl hEmpty
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ (recordValue ∘ record)
    (Finset.nonempty_iff_ne_empty.mpr hEmpty)
  obtain ⟨x, hx, hix⟩ := mem_fixedTruthRecordIndices.mp hi
  have hx' : recordValue (record i) = x := by rw [← hix]; rfl
  refine Or.inr ⟨i, ?_⟩
  ext j
  constructor
  · intro hj
    obtain ⟨z, hz, hjz⟩ := mem_fixedTruthRecordIndices.mp hj
    have hz' : recordValue (record j) = z := by rw [← hjz]; rfl
    have hjle : z ≤ recordValue (record i) := by simpa only [Function.comp_apply, hz'] using hmax j hj
    exact mem_fixedTruthRecordIndices.mpr ⟨z, ⟨hz.1, hjle⟩, hjz⟩
  · intro hj
    obtain ⟨z, hz, hjz⟩ := mem_fixedTruthRecordIndices.mp hj
    have hz' : z ≤ x := by simpa only [mem_Iic, hx'] using hz.2
    exact mem_fixedTruthRecordIndices.mpr ⟨z, ⟨hz.1, hT hz' hx.2⟩, hjz⟩

/-- The event tested by all lower sets is exactly the event tested at
the finite set of observed coordinates. Strict cuts cover left limits. -/
theorem fixed_truth_cell_prefix_event {n : ℕ} (record : Rows (ℝ ⊕ Unit) n) (S : Set ℝ)
    {t : ℝ} (ht : 0 < t) :
    {score : Rows ℝ n | ∃ T : Set ℝ, IsLowerSet T ∧
        t ≤ |∑ i ∈ fixedTruthRecordIndices record (S ∩ T), score i|} =
      ⋃ j : Fin n, {score | t ≤ |∑ i ∈ fixedTruthRecordIndices record
        (S ∩ Iic (recordValue (record j))), score i|} := by
  ext score
  constructor
  · rintro ⟨T, hT, hbad⟩
    rcases lower_prefix_eq record (S := S) hT with hempty | ⟨j, hj⟩
    · simp [hempty, not_le_of_gt ht] at hbad
    · exact mem_iUnion.mpr ⟨j, by simpa only [hj] using hbad⟩
  · intro hbad
    obtain ⟨j, hj⟩ := mem_iUnion.mp hbad
    exact ⟨_, isLowerSet_Iic _, hj⟩

/-- Take a union bound over the actual record coordinates. The resulting
factor of `n` is enough because the tail is exponential in `(log n)^2`. -/
theorem fixed_truth_conditional_cell_oscillation {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {n : ℕ} {W S : Set ℝ} {D : ℝ} (record : Rows (ℝ ⊕ Unit) n)
    {B M V N t : ℝ} (hB : 0 < B) (hM : 0 ≤ M) (hV : 0 ≤ V) (ht : 0 < t)
    (hN : fixedTruthRecordCount record S ≤ N)
    (hrow : ∀ i : Fin n, record i ∈ Sum.inl '' S →
      let P := fixedTruthScoreKernel μ W D (record i)
      (∀ᵐ z ∂P, |z| ≤ B) ∧
      Integrable (fun z => z) P ∧ |∫ z, z ∂P| ≤ M ∧
      Integrable (fun z => z^2) P ∧ (∫ z, z^2 ∂P) ≤ V) :
    (fixedTruthSampleScoreKernel μ n W D record).real {score |
      ∃ T : Set ℝ, IsLowerSet T ∧
        M*N+t ≤ |∑ i ∈ fixedTruthRecordIndices record (S ∩ T), score i|} ≤
      (n : ℝ) * (2 * Real.exp (-t^2 / (2 * (2*(N*V) + (2*B)*t)))) := by
  have hN₀ : 0 ≤ N := by
    have h := fixed_truth_conditional_prefix_card record (s := ∅)
      (by simp : ∀ i ∈ (∅ : Finset (Fin n)), record i ∈ Sum.inl '' S)
    simpa using h.trans hN
  have hthr : 0 < M*N+t := add_pos_of_nonneg_of_pos (mul_nonneg hM hN₀) ht
  rw [fixed_truth_cell_prefix_event record S hthr]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, 2 * Real.exp (-t^2 / (2 * (2*(N*V) + (2*B)*t))) := by
      apply Finset.sum_le_sum
      intro j _
      have hsub (i) (hi : i ∈ fixedTruthRecordIndices record
          (S ∩ Iic (recordValue (record j)))) : record i ∈ Sum.inl '' S := by
        obtain ⟨x, hx, he⟩ := mem_fixedTruthRecordIndices.mp hi
        exact ⟨x, hx.1, he⟩
      exact fixed_truth_conditional_prefix_bernstein record _ hsub hB hM hV ht hN
        (fun i hi => hrow i (hsub i hi))
    _ = _ := by simp

def precedingOscillationLevel (n : ℕ) : ℝ :=
  (n : ℝ) ^ (1/6 : ℝ) * Real.log n ^ 2

/-- At the paper's level the drift is absorbed by the extra copy of
the threshold, and the Bernstein exponent is a constant times the
square of the logarithm. -/
theorem eventual_fixed_truth_oscillation_scales {η M V C : ℝ}
    (hη : 0 < η) (hV : 0 < V) (hC : 0 < C) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let g := (n : ℝ) ^ (1/6 : ℝ)
      let B := (η⁻¹+1)*g
      let N := C*((n : ℝ)*precedingCellWidth n)
      let t := precedingOscillationLevel n
      0 < t ∧ 0 < B ∧ max η⁻¹ (precedingGapCutoff n)⁻¹ ≤ B ∧
      (M*cubeRate n)*N+t ≤ 2*t ∧
      -t^2 / (2 * (2*(N*V) + (2*B)*t)) = -c * Real.log n ^ 2 := by
  let A := η⁻¹+1
  have hA : 0 < A := by dsimp [A]; positivity
  let K := 4*(C*V+A)
  have hK : 0 < K := by dsimp [K]; positivity
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hg := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/6)).comp hnat
  refine ⟨K⁻¹, inv_pos.mpr hK, ?_⟩
  filter_upwards [hnat.eventually_gt_atTop 1, hg.eventually_ge_atTop (M*C)] with n hn hlarge
  let g := (n : ℝ) ^ (1/6 : ℝ)
  have hn₀ := zero_lt_one.trans hn
  have hg₀ : 0 < g := Real.rpow_pos_of_pos hn₀ _
  have hg₁ : 1 ≤ g := Real.one_le_rpow hn.le (by norm_num)
  let l := Real.log n ^ 2
  have hl : 0 < l := sq_pos_of_pos (Real.log_pos hn)
  have hN : (n : ℝ)*precedingCellWidth n = g^2*l := by
    have hp : (n : ℝ) * (n : ℝ) ^ (-(2/3) : ℝ) = (n : ℝ) ^ (1/3 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn₀]
      norm_num
    have hg₂ : g^2 = (n : ℝ) ^ (1/3 : ℝ) := by
      unfold g
      rw [← Real.rpow_mul_natCast hn₀.le]
      norm_num
    unfold precedingCellWidth
    rw [← mul_assoc, hp, hg₂]
  have hD : (precedingGapCutoff n)⁻¹ = g := by
    unfold precedingGapCutoff g
    rw [Real.rpow_neg hn₀.le, inv_inv]
  have hcube : cubeRate n * g^2 = 1 := by
    unfold cubeRate g
    rw [← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀]
    norm_num
  change 0 < g*l ∧ 0 < A*g ∧ max η⁻¹ (precedingGapCutoff n)⁻¹ ≤ A*g ∧
    M*cubeRate n*(C*((n : ℝ)*precedingCellWidth n))+g*l ≤ 2*(g*l) ∧
    -(g*l)^2 / (2*(2*(C*((n : ℝ)*precedingCellWidth n)*V)+(2*(A*g))*(g*l))) =
      -K⁻¹*l
  refine ⟨mul_pos hg₀ hl, mul_pos hA hg₀, ?_, ?_, ?_⟩
  · rw [hD, max_le_iff]
    constructor
    · calc
        η⁻¹ ≤ A := by simp [A]
        _ ≤ A*g := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hg₁ hA.le
    · have hA₁ : 1 ≤ A := le_add_of_nonneg_left (inv_nonneg.mpr hη.le)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA₁ hg₀.le
  · rw [hN, show M*cubeRate n*(C*(g^2*l)) = M*C*(cubeRate n*g^2)*l by ring, hcube, mul_one]
    linarith only [mul_le_mul_of_nonneg_right (show M*C ≤ g from hlarge) hl.le]
  · rw [hN, show 2*(2*(C*(g^2*l)*V)+(2*(A*g))*(g*l)) = K*g^2*l by dsimp [K]; ring]
    field_simp [hg₀.ne', hl.ne', hK.ne']
    ring

#print axioms fixed_truth_cell_prefix_event
#print axioms fixed_truth_conditional_cell_oscillation
#print axioms eventual_fixed_truth_oscillation_scales

end
end GW.LEANFULLB
