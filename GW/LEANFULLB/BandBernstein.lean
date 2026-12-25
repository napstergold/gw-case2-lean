import GW.LEANEMP.Bernstein

/-! A nonnegative bounded score envelope has a variance bound given by
its mean times its pointwise cap. For the fixed-count band the mean
costs at most half of the allowed threshold. -/

open Finset MeasureTheory ProbabilityTheory

namespace GW.LEANFULLB

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Bernstein applied to a band of independent bounded nonnegative
weights, with the band mean paid out of the threshold. -/
theorem iid_band_weight_tail (s : Finset ι) {Y : ι → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    {B t : ℝ} (hB : 0 < B) (ht : 0 < t)
    (hbound : ∀ i ∈ s, ∀ ω, Y i ω ∈ Set.Icc 0 B)
    (hmean : (∑ i ∈ s, ∫ ω, Y i ω ∂P) ≤ t / 2) :
    P.real {ω | t ≤ ∑ i ∈ s, Y i ω} ≤ Real.exp (-t / (12 * B)) := by
  let E (i : ι) := ∫ ω, Y i ω ∂P
  let X (i : ι) (ω : Ω) := Y i ω - E i
  have hX (i : ι) : Measurable (X i) := (hY i).sub_const _
  have hIndep : iIndepFun X P :=
    hind.comp (fun i x => x - E i) (fun _ => measurable_id.sub_const _)
  have hE (i : ι) (hi : i ∈ s) : E i ∈ Set.Icc 0 B :=
    ⟨integral_nonneg (fun ω => (hbound i hi ω).1),
      (integral_mono_of_nonneg (ae_of_all _ fun ω => (hbound i hi ω).1)
        (integrable_const B) (ae_of_all _ fun ω => (hbound i hi ω).2)).trans_eq (by simp)⟩
  have hI (i : ι) (hi : i ∈ s) : Integrable (Y i) P :=
    Integrable.of_mem_Icc 0 B (hY i).aemeasurable (ae_of_all _ (hbound i hi))
  have hXbound (i : ι) (hi : i ∈ s) (ω : Ω) : |X i ω| ≤ B := by
    have ⟨h₀, h₁⟩ := hbound i hi ω
    have ⟨h₂, h₃⟩ := hE i hi
    exact abs_le.mpr ⟨by dsimp [X]; linarith, by dsimp [X]; linarith⟩
  have hcenter (i : ι) (hi : i ∈ s) : (∫ ω, X i ω ∂P) = 0 := by
    rw [show X i = fun ω => Y i ω - E i from rfl, integral_sub (hI i hi) (integrable_const _)]
    simp [E]
  have hvar (i : ι) (hi : i ∈ s) : (∫ ω, X i ω ^ 2 ∂P) ≤ B * E i := by
    have hsq : (∫ ω, Y i ω ^ 2 ∂P) ≤ B * E i := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        ((hI i hi).const_mul B) (ae_of_all _ fun ω => ?_)).trans_eq (integral_const_mul ..)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hbound i hi ω).2 (hbound i hi ω).1
    have hI₂ : Integrable (fun ω => Y i ω ^ 2) P :=
      Integrable.of_mem_Icc 0 (B ^ 2) ((hY i).pow_const 2).aemeasurable
        (ae_of_all _ fun ω => ⟨sq_nonneg _, pow_le_pow_left₀ (hbound i hi ω).1 (hbound i hi ω).2 2⟩)
    have heq (ω : Ω) : X i ω ^ 2 = (Y i ω ^ 2 - (2 * E i) * Y i ω) + E i ^ 2 := by
      dsimp only [X]
      ring
    simp_rw [heq]
    have hlinear : Integrable (fun ω => (2 * E i) * Y i ω) P := (hI i hi).const_mul _
    have hdiff : Integrable (fun ω => Y i ω ^ 2 - (2 * E i) * Y i ω) P := hI₂.sub hlinear
    rw [integral_add hdiff (integrable_const (E i ^ 2)), integral_sub hI₂ hlinear,
      integral_const_mul, integral_const]
    simp only [measureReal_univ_eq_one, one_smul]
    change (∫ ω, Y i ω ^ 2 ∂P) - (2 * E i) * E i + E i ^ 2 ≤ B * E i
    nlinarith only [hsq, sq_nonneg (E i)]
  let V := ∑ i ∈ s, B * E i
  have hV : 0 ≤ V := sum_nonneg fun i hi => mul_nonneg hB.le (hE i hi).1
  have hVle : V ≤ B * (t / 2) := by
    rw [show V = B * ∑ i ∈ s, E i by simp [V, mul_sum]]
    exact mul_le_mul_of_nonneg_left hmean hB.le
  have hsub : {ω | t ≤ ∑ i ∈ s, Y i ω} ⊆ {ω | t / 2 ≤ ∑ i ∈ s, X i ω} := by
    intro ω hω
    change t ≤ ∑ i ∈ s, Y i ω at hω
    change t / 2 ≤ ∑ i ∈ s, (Y i ω - E i)
    rw [sum_sub_distrib]
    linarith
  have hbern := GW.LEANEMP.bernstein_upper s hX hIndep hB (half_pos ht) (fun i => B * E i)
    (fun i hi => mul_nonneg hB.le (hE i hi).1) (fun i hi => ae_of_all _ (hXbound i hi))
    hcenter hvar
  dsimp only at hbern
  have hDen : 0 < 2 * (2 * V + B * (t / 2)) := by positivity
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ Real.exp (-(t / 2) ^ 2 / (2 * (2 * V + B * (t / 2)))) := hbern
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hDle : 2 * (2 * V + B * (t / 2)) ≤ 3 * B * t := by linarith
      have hdiv : -((t / 2) ^ 2) / (2 * (2 * V + B * (t / 2))) ≤
          -((t / 2) ^ 2) / (3 * B * t) :=
        by
          rw [neg_div, neg_div]
          exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) hDen hDle)
      refine hdiv.trans_eq ?_
      field_simp
      ring

#print axioms iid_band_weight_tail

end GW.LEANFULLB
