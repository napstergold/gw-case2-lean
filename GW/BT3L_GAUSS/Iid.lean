import GW.BT3L_GAUSS.Gaussian
import Mathlib.Probability.IdentDistrib

/-! Independent product means and directional block variances for Appendix A. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GW.BT3L_GAUSS

/-- Integrability and mean of a scalar projection averaged over IID rows. -/
theorem iid_average_mean {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] {f : E → ℝ} (hf : Integrable f P)
    {n : ℕ} (hn : 0 < n) :
    let Q := Measure.pi (fun _ : Fin n => P)
    let avg := fun x : Fin n → E => (n : ℝ)⁻¹ * ∑ i, f (x i)
    Integrable avg Q ∧ (∫ x, avg x ∂Q) = ∫ x, f x ∂P := by
  let Q := Measure.pi (fun _ : Fin n => P)
  have hi (i : Fin n) : MeasurePreserving (fun x : Fin n → E => x i) Q P :=
    ⟨measurable_pi_apply i, map_eval_pi _ i⟩
  have hI (i : Fin n) : Integrable (fun x : Fin n → E => f (x i)) Q :=
    (show Integrable f (Q.map (fun x => x i)) by rw [(hi i).map_eq]; exact hf).comp_aemeasurable
      (hi i).measurable.aemeasurable
  have hEq (i : Fin n) : (∫ x : Fin n → E, f (x i) ∂Q) = ∫ x, f x ∂P := by
    rw [← integral_map (hi i).measurable.aemeasurable (by rw [(hi i).map_eq]; exact hf.1),
      (hi i).map_eq]
  refine ⟨(integrable_finset_sum _ (fun i _ => hI i)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => hI i)]
  simp only [hEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]

/-- A scalar projection of a block mean has variance divided by block size. -/
theorem iid_average_variance {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] {f : E → ℝ} (hf : Measurable f)
    (hf₂ : MemLp f 2 P) {n : ℕ} (hn : 0 < n) :
    variance (fun x : Fin n → E => (n : ℝ)⁻¹ * ∑ i, f (x i))
      (Measure.pi (fun _ : Fin n => P)) = variance f P / n := by
  let Q := Measure.pi (fun _ : Fin n => P)
  let X : Fin n → (Fin n → E) → ℝ := fun i x => f (x i)
  have hID (i : Fin n) : IdentDistrib (X i) f Q P := by
    have hi : Measurable (fun x : Fin n → E => x i) := measurable_pi_apply i
    refine ⟨(hf.comp hi).aemeasurable, hf.aemeasurable, ?_⟩
    change Q.map (f ∘ (fun x => x i)) = _
    rw [← Measure.map_map hf hi, show Q.map (fun x => x i) = P from map_eval_pi _ i]
  have hi : iIndepFun X Q :=
    (iIndepFun_eval_pi (fun _ : Fin n => P)).comp (g := fun _ => f) (fun _ => hf)
  have hfun : (fun x : Fin n → E => ∑ i, f (x i)) = ∑ i, X i := by
    funext x
    simp only [Finset.sum_apply, X]
  change variance (fun x => (n : ℝ)⁻¹ * (fun x : Fin n → E => ∑ i, f (x i)) x) Q = _
  rw [hfun, variance_mul, IndepFun.variance_sum (μ := Q) (fun i _ => (hID i).memLp_iff.2 hf₂)
    (fun i _ j _ hij => hi.indepFun hij)]
  have hv (i : Fin n) : variance (X i) Q = variance f P := (hID i).variance_eq
  simp only [hv, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  ring

#print axioms iid_average_mean
#print axioms iid_average_variance

end GW.BT3L_GAUSS
