import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The centered Gaussian factor law and scalar projections used in BT3 §6. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace GW.BT3L_GAUSS

noncomputable section

/-- Each coordinate of a finite product of probability laws has the specified marginal. -/
theorem map_eval_pi {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (P : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)] (i : ι) :
    (Measure.pi P).map (fun x : ι → E => x i) = P i := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have hpre : (fun x : ι → E => x i) ⁻¹' s = pi univ (Function.update (fun _ => univ) i s) := by
    ext x
    simp only [mem_preimage, mem_pi, mem_univ, forall_true_left]
    constructor
    · intro hx j
      by_cases hj : j = i
      · subst j; simpa using hx
      · simp [Function.update_of_ne hj]
    · intro hx
      simpa using hx i
  rw [hpre, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

/-- The coordinate maps of a finite independent product. -/
theorem iIndepFun_eval_pi {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (P : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)] :
    iIndepFun (fun i (x : ι → E) => x i) (Measure.pi P) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)]
  simp_rw [map_eval_pi P]
  exact Measure.map_id

private theorem measurable_dot {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    Measurable (fun z : ι → ℝ => ∑ i, b i * z i) :=
  Finset.measurable_sum _ (fun i _ => (show Measurable (fun z : ι → ℝ => z i) from measurable_pi_apply i).const_mul (b i))

/-- The law obtained by applying a real factor matrix to iid standard normals.
The covariance represented by the factor is its row Gram matrix. -/
def gaussianFactor {d m : ℕ} (A : Fin d → Fin m → ℝ) : Measure (Fin d → ℝ) :=
  (Measure.pi (fun _ : Fin m => gaussianReal 0 1)).map
    (fun z i => ∑ j, A i j * z j)

instance {d m : ℕ} (A : Fin d → Fin m → ℝ) : IsProbabilityMeasure (gaussianFactor A) :=
  isProbabilityMeasure_map (measurable_pi_lambda _ (fun i => measurable_dot (A i))).aemeasurable

private theorem map_weighted_sum_standard {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun z => ∑ i, b i * z i) =
      gaussianReal 0 (∑ i, (b i ^ 2).toNNReal) := by
  let μ := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let X : ι → (ι → ℝ) → ℝ := fun i z => b i * z i
  let v : ℝ≥0 := ∑ i, (b i ^ 2).toNNReal
  have hX : ∀ i, Measurable (X i) := by intro i; dsimp [X]; fun_prop
  have hfun : (∑ i, X i) = (fun z => ∑ i, b i * z i) := by
    funext z
    simp only [Finset.sum_apply, X]
  have hsum : Measurable (∑ i, X i) := hfun ▸ measurable_dot b
  have hi : iIndepFun X μ :=
    (iIndepFun_eval_pi (fun _ : ι => gaussianReal 0 1)).comp
      (g := fun i z => b i * z) (fun i => by fun_prop)
  have hLaw (i : ι) : μ.map (X i) = gaussianReal 0 ((b i ^ 2).toNNReal) := by
    change μ.map ((fun z : ℝ => b i * z) ∘ (fun z : ι → ℝ => z i)) = _
    have hmul : Measurable (fun z : ℝ => b i * z) := by fun_prop
    rw [← Measure.map_map hmul
      (show Measurable (fun z : ι → ℝ => z i) from measurable_pi_apply i)]
    rw [show μ.map (fun z => z i) = gaussianReal 0 1 from map_eval_pi _ i]
    simpa [Real.toNNReal_of_nonneg (sq_nonneg (b i))] using
      (gaussianReal_map_const_mul (μ := 0) (v := 1) (b i))
  have hm : mgf (∑ i, X i) μ = mgf id (gaussianReal 0 v) := by
    funext t
    rw [hi.mgf_sum hX, mgf_gaussianReal Measure.map_id]
    simp_rw [mgf_gaussianReal (hLaw _), zero_mul, zero_add, ← Real.exp_sum]
    congr 1
    simp only [NNReal.coe_sum, v, Finset.sum_mul, Finset.sum_div]
  have hInt : ∀ t, t ∈ integrableExpSet (∑ i, X i) μ := by
    intro t
    change Integrable (fun z => Real.exp (t * (∑ i, X i) z)) μ
    by_cases h : Integrable (fun z => Real.exp (t * (∑ i, X i) z)) μ
    · exact h
    · have hz := congrFun hm t
      rw [mgf_gaussianReal Measure.map_id] at hz
      change (∫ z, Real.exp (t * (∑ i, X i) z) ∂μ) = _ at hz
      rw [integral_undef h] at hz
      exact ((Real.exp_pos _).ne' hz.symm).elim
  have hstrip : integrableExpSet (∑ i, X i) μ = univ := eq_univ_of_forall hInt
  have hcm := eqOn_complexMGF_of_mgf hm
  have hcm' : complexMGF (∑ i, X i) μ = complexMGF id (gaussianReal 0 v) := by
    funext z
    exact hcm (by simp [hstrip])
  simpa only [hfun, Measure.map_id] using
    Measure.ext_of_complexMGF_eq hsum.aemeasurable aemeasurable_id hcm'

/-- A projection of the factor law is centered normal, with variance the squared
norm of the transposed factor applied to the projection vector. This includes
degenerate factors and zero directions. -/
theorem map_projection_gaussian {d m : ℕ} (A : Fin d → Fin m → ℝ) (u : Fin d → ℝ) :
    (gaussianFactor A).map (fun x => ∑ i, u i * x i) =
      gaussianReal 0 (∑ j, ((∑ i, u i * A i j) ^ 2).toNNReal) := by
  unfold gaussianFactor
  rw [Measure.map_map (measurable_dot u)
    (measurable_pi_lambda _ (fun i => measurable_dot (A i)))]
  convert map_weighted_sum_standard (fun j => ∑ i, u i * A i j) using 2
  funext z
  simp only [Function.comp_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The variance in the projection law is the covariance Gram quadratic form. -/
theorem projection_variance_gram {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (u : Fin d → ℝ) :
    ((∑ j, ((∑ i, u i * A i j) ^ 2).toNNReal : ℝ≥0) : ℝ) =
      dotProduct u ((A * A.transpose).mulVec u) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simp only [NNReal.coe_sum, Real.coe_toNNReal _ (sq_nonneg _)]
  simp only [dotProduct, Matrix.vecMul, pow_two]

/-- The finite-dimensional Gaussian is independent of the Gram factor chosen. -/
theorem gaussianFactor_eq_of_gram {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) (h : A * A.transpose = B * B.transpose) :
    gaussianFactor A = gaussianFactor B := by
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ dotProduct add_dotProduct (fun c u v => smul_dotProduct c u v)
      dotProduct_add (fun c u v => dotProduct_smul c u v)
  have hL : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => L p.1 p.2) := by
    change Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ∑ i, p.1 i * p.2 i)
    exact continuous_finset_sum _ (fun i _ => by fun_prop)
  have hn (v : Fin d → ℝ) (hv : v ≠ 0) : L v ≠ 0 := by
    intro hzero
    apply hv
    funext i
    have hi := LinearMap.congr_fun hzero (Pi.single i 1)
    change dotProduct v (Pi.single i 1) = 0 at hi
    simpa using hi
  apply MeasureTheory.ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one hn hL
  intro u
  have hu : Measurable (fun x : Fin d → ℝ => dotProduct u x) := measurable_dot u
  have hm : Measurable (fun y : ℝ => Complex.exp (y * Complex.I)) := by fun_prop
  have hv : (∑ j, ((∑ i, u i * A i j) ^ 2).toNNReal) =
      ∑ j, ((∑ i, u i * B i j) ^ 2).toNNReal := by
    apply NNReal.eq
    rw [projection_variance_gram, projection_variance_gram, h]
  have hp : (gaussianFactor A).map (fun x => dotProduct u x) =
      (gaussianFactor B).map (fun x => dotProduct u x) := by
    unfold dotProduct
    rw [map_projection_gaussian, map_projection_gaussian, hv]
  simp only [BoundedContinuousFunction.char_apply, Real.probChar_apply, L, LinearMap.mk₂_apply]
  simp_rw [dotProduct_comm _ u]
  rw [← integral_map hu.aemeasurable hm.aestronglyMeasurable, hp,
    integral_map hu.aemeasurable hm.aestronglyMeasurable]

/-- A centered Gaussian with a prescribed positive semidefinite covariance. -/
def gaussianCov {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) :
    Measure (Fin d → ℝ) :=
  gaussianFactor (Matrix.posSemidef_iff_eq_transpose_mul_self.mp hS).choose.transpose

theorem gaussianCov_eq_factor {d m : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef)
    (A : Matrix (Fin d) (Fin m) ℝ) (hA : S = A * A.transpose) :
    gaussianCov S hS = gaussianFactor A := by
  unfold gaussianCov
  apply gaussianFactor_eq_of_gram
  rw [Matrix.transpose_transpose]
  exact (Matrix.posSemidef_iff_eq_transpose_mul_self.mp hS).choose_spec.symm.trans hA

#print axioms gaussianFactor_eq_of_gram
#print axioms gaussianCov_eq_factor
#print axioms projection_variance_gram
#print axioms map_eval_pi
#print axioms iIndepFun_eval_pi
#print axioms gaussianFactor
#print axioms map_projection_gaussian

end

end GW.BT3L_GAUSS
