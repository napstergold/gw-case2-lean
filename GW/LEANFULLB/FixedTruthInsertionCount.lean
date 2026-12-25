import GW.LEANFULLB.FixedTruthReplacementModel
import GW.LEANFULLB.FixedTruthRecordCounts
import GW.LEANEMP.Bernstein

/-! The simultaneous insertion estimate in S15.5. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design cellBase cellMass reduced_mass_univ validCDF_id)
open LEANG3 (Except)

noncomputable def fixedTruthCount {X : Type*} {n : ℕ} (A : Set X) (row : Rows X n) : ℝ :=
  ∑ i, A.indicator (fun _ => (1 : ℝ)) (row i)

private theorem fixedTruthCount_mono {X : Type*} {n : ℕ} {A B : Set X}
    (hAB : A ⊆ B) (row : Rows X n) :
    fixedTruthCount A row ≤ fixedTruthCount B row := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : row i ∈ A
  · simp [hi, hAB hi]
  · by_cases hj : row i ∈ B <;> simp [hi, hj]

private theorem measurable_fixedTruthCount {X : Type*} [MeasurableSpace X] {n : ℕ}
    {A : Set X} (hA : MeasurableSet A) :
    Measurable (fixedTruthCount (n := n) A) :=
  Finset.measurable_sum _ fun i _ => (measurable_const.indicator hA).comp (measurable_pi_apply i)

/-- A half-mean lower tail with an exponent proportional to the expected count. -/
theorem fixed_truth_count_lower_tail {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (n : ℕ)
    {A : Set X} (hA : MeasurableSet A) {u : ℝ} (hu : 0 < u)
    (hsize : 100 * u ≤ (n : ℝ)*P.real A) :
    (Measure.pi fun _ : Fin n => P).real
      {row | fixedTruthCount A row < (n : ℝ)*P.real A/2} ≤ 2 * Real.exp (-u) := by
  let Q := Measure.pi fun _ : Fin n => P
  let x := (n : ℝ)*P.real A
  change 100 * u ≤ x at hsize
  have hx : 0 ≤ x := (by positivity : 0 ≤ 100*u).trans hsize
  have hp (i : Fin n) :
      Q.real ((fun row : Rows X n => row i) ⁻¹' A) = P.real A := by
    rw [Measure.real, ← Measure.map_apply (measurable_pi_apply i) hA,
      GW.BT3L_GAUSS.map_eval_pi]
    rfl
  have h := GW.LEANEMP.bernstein_count (μ := Q) Finset.univ
    (fun i : Fin n => measurable_pi_apply i) (GW.BT3L_GAUSS.iIndepFun_eval_pi (fun _ : Fin n => P))
    hA (P.real A) ENNReal.toReal_nonneg
    ((measureReal_mono (subset_univ A)).trans_eq measureReal_univ_eq_one)
    (fun i _ => hp i) hu
  simp only [Finset.card_univ, Fintype.card_fin] at h
  refine (measureReal_mono ?_).trans h
  intro row hrow
  change fixedTruthCount A row < x/2 at hrow
  change 2 * Real.sqrt (x*u) + 2*u ≤ |fixedTruthCount A row - x|
  have hs : Real.sqrt (x*u) ≤ x/10 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hsize hx]
  have habs := neg_abs_le (fixedTruthCount A row - x)
  linarith

private noncomputable def insertionMeshPoint (N : ℕ) (i : Fin (N+1)) : ℝ := (i.val : ℝ) / N

/-- Rounding inward loses at most two mesh spacings. An Ico right
endpoint can coincide with the original endpoint. -/
theorem fixed_truth_insertion_mesh_inside {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hlen : 4/(N : ℝ) ≤ b-a) :
    ∃ i j : Fin (N+1),
      Ico (insertionMeshPoint N i) (insertionMeshPoint N j) ⊆ Ico a b ∧
        (b-a)/2 ≤ insertionMeshPoint N j - insertionMeshPoint N i := by
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hab : a ≤ b := sub_nonneg.mp ((by positivity : 0 ≤ 4/(N : ℝ)).trans hlen)
  have ha₁ : a ≤ 1 := hab.trans hb
  have hb₀ : 0 ≤ b := ha.trans hab
  let l := ⌈a*(N : ℝ)⌉₊
  let r := ⌊b*(N : ℝ)⌋₊
  have hl : l ≤ N := by
    dsimp [l]
    rw [Nat.ceil_le]
    nlinarith only [mul_le_mul_of_nonneg_right ha₁ hN'.le]
  have hr : r ≤ N := Nat.floor_le_of_le (by
    nlinarith only [mul_le_mul_of_nonneg_right hb hN'.le])
  let i : Fin (N+1) := ⟨l, Nat.lt_succ_of_le hl⟩
  let j : Fin (N+1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have h₁ : a ≤ insertionMeshPoint N i := (le_div_iff₀ hN').mpr (Nat.le_ceil _)
  have h₂ : insertionMeshPoint N j ≤ b :=
    (div_le_iff₀ hN').mpr (Nat.floor_le (mul_nonneg hb₀ hN'.le))
  have h₃ : insertionMeshPoint N i ≤ a + 1/(N : ℝ) := by
    apply (div_le_iff₀ hN').mpr
    rw [add_mul, div_mul_cancel₀ _ hN'.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg ha hN'.le)).le
  have h₄ : b - 1/(N : ℝ) ≤ insertionMeshPoint N j := by
    apply (le_div_iff₀ hN').mpr
    rw [sub_mul, div_mul_cancel₀ _ hN'.ne']
    have h := Nat.lt_floor_add_one (b*(N : ℝ))
    change _ ≤ (r : ℝ)
    dsimp [r]
    linarith
  refine ⟨i, j, fun _ hx => ⟨h₁.trans hx.1, hx.2.trans_le h₂⟩, ?_⟩
  rw [div_eq_mul_inv] at hlen h₃ h₄
  linarith only [h₃, h₄, hlen]

/-- Simultaneous lower counts for all sufficiently long intervals in a
zone, obtained from a finite union of deterministic mesh failures. -/
theorem fixed_truth_interval_count_event {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) {N : ℕ} (hN : 0 < N)
    (A : Set ℝ → Set X) (hA : ∀ a b, MeasurableSet (A (Ico a b)))
    (hmono : Monotone A) {Z : Set ℝ}
    {c s u : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (hmesh : 4/(N : ℝ) ≤ s)
    (hmass : ∀ a b, a ≤ b → Ico a b ⊆ Z → c*(b-a) ≤ P.real (A (Ico a b)))
    (hsize : 100*u ≤ (n : ℝ)*c*(s/2)) :
    Except (Measure.pi fun _ : Fin n => P)
      (ENNReal.ofReal (((N+1 : ℕ) : ℝ)^2 * (2 * Real.exp (-u))))
      (fun row => ∀ a b, a ∈ Icc 0 1 → b ∈ Icc 0 1 → Ico a b ⊆ Z → s ≤ b-a →
        c*((n : ℝ)*(b-a))/4 ≤ fixedTruthCount (A (Ico a b)) row) := by
  classical
  let Q := Measure.pi fun _ : Fin n => P
  let I (ij : Fin (N+1) × Fin (N+1)) :=
    Ico (insertionMeshPoint N ij.1) (insertionMeshPoint N ij.2)
  let len (ij : Fin (N+1) × Fin (N+1)) :=
    insertionMeshPoint N ij.2 - insertionMeshPoint N ij.1
  let eligible := (Finset.univ : Finset (Fin (N+1) × Fin (N+1))).filter
    (fun ij => I ij ⊆ Z ∧ s/2 ≤ len ij)
  let bad ij := {row : Rows X n | fixedTruthCount (A (I ij)) row < (n : ℝ)*P.real (A (I ij))/2}
  have hs : 0 < s := (by positivity : 0 < 4/(N : ℝ)).trans_le hmesh
  have hbad ij : MeasurableSet (bad ij) :=
    measurableSet_lt (measurable_fixedTruthCount (hA _ _)) measurable_const
  have hone (ij) (hij : ij ∈ eligible) : Q.real (bad ij) ≤ 2 * Real.exp (-u) := by
    have hj := (Finset.mem_filter.mp hij).2
    have hpos : 0 ≤ len ij := (half_pos hs).le.trans hj.2
    have hp := hmass _ _ (sub_nonneg.mp hpos) hj.1
    apply fixed_truth_count_lower_tail P n (hA _ _) hu
    calc
      _ ≤ (n : ℝ)*c*(s/2) := hsize
      _ ≤ (n : ℝ)*c*len ij := mul_le_mul_of_nonneg_left hj.2 (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp (by positivity)
  let B := ⋃ ij ∈ eligible, bad ij
  refine ⟨B, MeasurableSet.biUnion eligible.countable_toSet fun ij _ => hbad ij, ?_, ?_⟩
  · intro row hrow a b ha hb hsub hlen
    obtain ⟨i,j,hI,hl⟩ := fixed_truth_insertion_mesh_inside hN ha.1 hb.2 (hmesh.trans hlen)
    let ij := (i,j)
    have hij₁ : I ij ⊆ Z := hI.trans hsub
    have hij₂ : s/2 ≤ len ij := le_trans (show s/2 ≤ (b-a)/2 by linarith only [hlen]) hl
    have hij : ij ∈ eligible := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₁, hij₂⟩
    have hnobad : row ∉ bad ij := fun h => hrow (mem_iUnion.mpr ⟨ij, mem_iUnion.mpr ⟨hij,h⟩⟩)
    have hcount : (n : ℝ)*P.real (A (I ij))/2 ≤ fixedTruthCount (A (I ij)) row := le_of_not_gt hnobad
    have hp := hmass _ _ (sub_nonneg.mp ((half_pos hs).le.trans hij₂)) hij₁
    calc
      _ ≤ ((n : ℝ)* (c * len ij))/2 := by
        change (b-a)/2 ≤ len ij at hl
        nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (n : ℝ)*c by positivity)]
      _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
        (by norm_num)).trans hcount
      _ ≤ _ := fixedTruthCount_mono (hmono hI) row
  · have hcard : (eligible.card : ℝ) ≤ ((N+1 : ℕ) : ℝ)^2 := by
      have h := Finset.card_le_univ eligible
      simp only [Fintype.card_prod, Fintype.card_fin, ← pow_two] at h
      exact_mod_cast h
    have hB : Q.real B ≤ ((N+1 : ℕ) : ℝ)^2 * (2 * Real.exp (-u)) := calc
      _ ≤ ∑ ij ∈ eligible, Q.real (bad ij) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ eligible, 2 * Real.exp (-u) := Finset.sum_le_sum hone
      _ = _ * (2 * Real.exp (-u)) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q B)]
    exact ENNReal.ofReal_le_ofReal hB

#print axioms fixed_truth_count_lower_tail
#print axioms fixed_truth_insertion_mesh_inside
#print axioms fixed_truth_interval_count_event

end GW.LEANFULLB
