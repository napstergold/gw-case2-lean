import GW.BT3L_GAUSS.Iid
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Fixed-parameter exponential bounds for Appendices A and B. The same
lemma applies to indicators in the pilot and to capped squares for small trace. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace GW.BT3L_GAUSS

/-- Center the bounded score by its population upper bound. -/
theorem bounded_score_exp {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] {n : ℕ} {f : E → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1)
    {a B : ℝ} (ha : 0 ≤ a) (hB : (∫ x, f x ∂P) ≤ B) :
    let D := Measure.pi (fun _ : Fin n => P)
    (∫⁻ x, ENNReal.ofReal
      (Real.exp (a * (∑ i, f (x i)) - n * (Real.exp a - 1) * B)) ∂D) ≤ 1 := by
  let D := Measure.pi (fun _ : Fin n => P)
  let X : Fin n → (Fin n → E) → ℝ := fun i x => f (x i)
  let C := (n : ℝ) * (Real.exp a - 1) * B
  have hX (i : Fin n) : Measurable (X i) := hf.comp (measurable_pi_apply i)
  have hi : iIndepFun X D :=
    (iIndepFun_eval_pi (fun _ : Fin n => P)).comp (g := fun _ => f) (fun _ => hf)
  have hnon : 0 ≤ Real.exp a - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha)
  have hI : Integrable f P := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_of_nonneg (hf₀ x)] using hf₁ x)
  have hchord (x : E) : Real.exp (a * f x) ≤ 1 + (Real.exp a - 1) * f x := by
    have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ a)
      (sub_nonneg.mpr (hf₁ x)) (hf₀ x) (show 1 - f x + f x = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    rw [mul_comm a (f x)]
    convert h using 1
    ring
  have hM (i : Fin n) : mgf (X i) D a ≤ Real.exp ((Real.exp a - 1) * B) := by
    have hEval : Measurable (fun x : Fin n → E => x i) := measurable_pi_apply i
    have he : Measurable (fun x => Real.exp (a * f x)) := (hf.const_mul a).exp
    have heI : Integrable (fun x => Real.exp (a * f x)) P := by
      refine (integrable_const (Real.exp a)).mono' he.aestronglyMeasurable ?_
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_of_le_one_right ha (hf₁ x))
    change (∫ x, Real.exp (a * f (x i)) ∂D) ≤ _
    rw [← integral_map hEval.aemeasurable he.aestronglyMeasurable,
      show D.map (fun x => x i) = P from map_eval_pi _ i]
    calc
      _ ≤ ∫ x, 1 + (Real.exp a - 1) * f x ∂P :=
        integral_mono heI ((integrable_const (1 : ℝ)).add (hI.const_mul _)) hchord
      _ ≤ 1 + (Real.exp a - 1) * B := by
        rw [integral_add (integrable_const (1 : ℝ)) (hI.const_mul _), integral_const_mul]
        simpa using mul_le_mul_of_nonneg_left hB hnon
      _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp ((Real.exp a - 1) * B)
  have hMsum : mgf (∑ i, X i) D a ≤ Real.exp C := by
    rw [hi.mgf_sum hX]
    calc
      _ ≤ ∏ _ : Fin n, Real.exp ((Real.exp a - 1) * B) :=
        Finset.prod_le_prod (fun _ _ => mgf_nonneg) (fun i _ => hM i)
      _ = _ := by
        simp only [← Real.exp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [C]
        ring
  let F : (Fin n → E) → ℝ := fun x => a * (∑ i, f (x i)) - C
  have hF : Measurable F :=
    ((Finset.measurable_sum _ (fun i _ => hX i)).const_mul a).sub_const C
  have hFI : Integrable (fun x => Real.exp (F x)) D := by
    refine (integrable_const (Real.exp (a * n - C))).mono' hF.exp.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have hsum : (∑ i : Fin n, f (x i)) ≤ n := by
        calc
          _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hf₁ (x i))
          _ = _ := by simp
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hsum ha) _
  have he : (∫ x, Real.exp (F x) ∂D) ≤ 1 := by
    unfold F
    simp_rw [sub_eq_add_neg, add_comm (a * _), Real.exp_add]
    rw [integral_const_mul]
    have hm : (∫ x, Real.exp (a * ∑ i, f (x i)) ∂D) = mgf (∑ i, X i) D a := by
      simp only [mgf, Finset.sum_apply, X]
    rw [hm]
    exact (mul_le_mul_of_nonneg_left hMsum (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  have hp : 0 ≤ᵐ[D] fun x => Real.exp (F x) := ae_of_all _ fun _ => (Real.exp_pos _).le
  change (∫⁻ x, ENNReal.ofReal (Real.exp (F x)) ∂D) ≤ 1
  rw [← ofReal_integral_eq_lintegral_ofReal hFI hp]
  exact ENNReal.ofReal_le_one.mpr he

#print axioms bounded_score_exp

end GW.BT3L_GAUSS
