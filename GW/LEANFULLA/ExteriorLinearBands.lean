import GW.LEANFULLA.ExteriorLinearExpectation

/-! Sum the expected linearized score bounds across one partner band. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open private countingSample from GW.LEANANN.Localized

private theorem linearized_band_expected_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (cells : Finset ι) (V : ι → Ω → ℝ)
    (hV : ∀ i ∈ cells, Integrable (V i) P)
    {n : ℕ} {M l d m : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hcard : (cells.card : ℝ) ≤ 2*d/m)
    (hbudget : ∀ i ∈ cells, (∫ s, V i s ∂P) ≤ (192*m/d^2) * Real.sqrt (n*M*l*d*m)) :
    (∫ s, ∑ i ∈ cells, V i s ∂P) ≤ 384 * Real.sqrt (n*M*l*m/d) := by
  rw [integral_finset_sum cells hV]
  refine (LEANP13.linear_band_cost cells (fun i => ∫ s, V i s ∂P) hd hm
    (by norm_num : 0 ≤ (192 : ℝ)) (Real.sqrt_nonneg _) hcard hbudget).trans_eq ?_
  have hscale : Real.sqrt (n*M*l*d*m) = d * Real.sqrt (n*M*l*m/d) := by
    rw [show (n:ℝ)*M*l*d*m = d^2 * ((n:ℝ)*M*l*m/d) by
      field_simp [hd.ne']; ring,
      Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
  rw [hscale]
  (field_simp [hd.ne']; ring)

#print axioms linearized_band_expected_sum

/-- Sum expected cell errors while allowing each cell to keep its own
measurable part of the enclosing closed interval. -/
theorem mixed_linearized_band_expectation_of_parents {ι : Type*}
    (μ : Design) [IsProbabilityMeasure (cellLaw μ)] (n : ℕ)
    {P₀ : ι → Set Cell} (hP₀ : ∀ i, MeasurableSet (P₀ i))
    {X Y : Cell → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (cells : Finset ι) (a b : ι → ℝ) {y M l m d : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hcard : (cells.card : ℝ) ≤ 2*d/m)
    (hab : ∀ i ∈ cells, a i ≤ b i) (hwidth : ∀ i ∈ cells, b i-a i ≤ m)
    (hgap : ∀ i ∈ cells, ∀ v ∈ Icc (a i) (b i), d ≤ |v-y|)
    (hside : ∀ i ∈ cells, y ≤ a i ∨ b i ≤ y)
    (hmass : ∀ i ∈ cells, (cellLaw μ).real (P₀ i ∩ Y ⁻¹' Icc (a i) (b i)) ≤ M*l*d*m) :
    ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
      (∀ s (S : Set ℝ) (F : ℝ → ℝ), OrdConnected S →
        (∀ i ∈ cells, MonotoneOn F (Icc (a i) (b i))) →
        (∀ i ∈ cells, ∀ v ∈ Icc (a i) (b i), |F v-v| ≤ m) →
        ∑ i ∈ cells, (let R := (P₀ i ∩ Y ⁻¹' Icc (a i) (b i)) ∩ X ⁻¹' S
          let w := fun c => (F (Y c) - Y c) / |Y c - y| ^ 2
          |(∫ c in R, w c ∂countingSample s) - n * ∫ c in R, w c ∂cellLaw μ|) ≤ V s) ∧
      (∫ s, V s ∂cellSampleLaw μ n) ≤ 384 * Real.sqrt (n*M*l*m/d) := by
  classical
  let P := cellSampleLaw μ n
  let Q := cellLaw μ
  let par (i : ι) := P₀ i ∩ Y ⁻¹' Icc (a i) (b i)
  let D (i : ι) (s : CellSample n) (S : Set ℝ) (F : ℝ → ℝ) :=
    let R := par i ∩ X ⁻¹' S
    let w := fun c => (F (Y c) - Y c) / |Y c - y| ^ 2
    |(∫ c in R, w c ∂countingSample s) - n * ∫ c in R, w c ∂Q|
  have hcell (i : ι) (hi : i ∈ cells) : ∃ U : CellSample n → ℝ,
      Measurable U ∧ Integrable U P ∧
      (∀ s S F, OrdConnected S → MonotoneOn F (Icc (a i) (b i)) →
        (∀ v ∈ Icc (a i) (b i), |F v-v| ≤ m) → D i s S F ≤ U s) ∧
      (∫ s, U s ∂P) ≤ (192*m/d^2) * Real.sqrt (n * Q.real (par i)) :=
    mixed_linearized_cell_expectation μ n (hP₀ i) hX hY (hab i hi) hm.le (hwidth i hi) hd
      (hgap i hi) (hside i hi)
  choose U hUm hUI hUd hUb using hcell
  let W (i : ι) := if hi : i ∈ cells then U i hi else fun _ => 0
  have hW i hi : W i = U i hi := dif_pos hi
  have hWI i hi : Integrable (W i) P := hW i hi ▸ hUI i hi
  refine ⟨fun s => ∑ i ∈ cells, W i s,
    Finset.measurable_sum _ fun i hi => hW i hi ▸ hUm i hi,
    integrable_finset_sum _ hWI, ?_, ?_⟩
  · intro s S F hS hF hnear
    apply Finset.sum_le_sum
    intro i hi
    rw [hW i hi]
    exact hUd i hi s S F hS (hF i hi) (hnear i hi)
  · apply linearized_band_expected_sum P cells W hWI hd hm hcard
    intro i hi
    rw [hW i hi]
    refine (hUb i hi).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    calc
      (n : ℝ) * Q.real (par i) ≤ n * (M*l*d*m) :=
        mul_le_mul_of_nonneg_left (hmass i hi) (Nat.cast_nonneg n)
      _ = _ := by ring

/-- For one band, adding the expected cell errors gives the square-root
term in (S.14) once the deterministic cell mass and cardinality are given. -/
theorem mixed_linearized_band_expectation {ι : Type*}
    (μ : Design) [IsProbabilityMeasure (cellLaw μ)] (n : ℕ)
    {P₀ : Set Cell} (hP₀ : MeasurableSet P₀)
    {X Y : Cell → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (cells : Finset ι) (a b : ι → ℝ) {y M l m d : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hcard : (cells.card : ℝ) ≤ 2*d/m)
    (hab : ∀ i ∈ cells, a i ≤ b i) (hwidth : ∀ i ∈ cells, b i-a i ≤ m)
    (hgap : ∀ i ∈ cells, ∀ v ∈ Icc (a i) (b i), d ≤ |v-y|)
    (hside : ∀ i ∈ cells, y ≤ a i ∨ b i ≤ y)
    (hmass : ∀ i ∈ cells, (cellLaw μ).real (P₀ ∩ Y ⁻¹' Icc (a i) (b i)) ≤ M*l*d*m) :
    ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
      (∀ s (S : Set ℝ) (F : ℝ → ℝ), OrdConnected S →
        (∀ i ∈ cells, MonotoneOn F (Icc (a i) (b i))) →
        (∀ i ∈ cells, ∀ v ∈ Icc (a i) (b i), |F v-v| ≤ m) →
        ∑ i ∈ cells, (let R := (P₀ ∩ Y ⁻¹' Icc (a i) (b i)) ∩ X ⁻¹' S
          let w := fun c => (F (Y c) - Y c) / |Y c - y| ^ 2
          |(∫ c in R, w c ∂countingSample s) - n * ∫ c in R, w c ∂cellLaw μ|) ≤ V s) ∧
      (∫ s, V s ∂cellSampleLaw μ n) ≤ 384 * Real.sqrt (n*M*l*m/d) :=
  mixed_linearized_band_expectation_of_parents (P₀ := fun _ => P₀) μ n
    (fun _ => hP₀) hX hY cells a b hm hd hcard hab hwidth hgap hside hmass

#print axioms mixed_linearized_band_expectation_of_parents
#print axioms mixed_linearized_band_expectation

end GW.LEANFULLA
