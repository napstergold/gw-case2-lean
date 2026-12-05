import GW.LEANGAUSS.Gaussian
import Mathlib.Probability.ProductMeasure

/-! Gaussian splitting for dyadic Brownian refinements on Mathlib v4.19. -/

open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace GW.LEANG5

private noncomputable def pack (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 _).symm ![p.1, p.2]

private theorem measurable_pack : Measurable pack :=
  (PiLp.continuous_equiv_symm 2 _).measurable.comp
    (measurable_pi_lambda _ fun i => by fin_cases i <;> first | exact measurable_fst | exact measurable_snd)

private theorem inner_pack (p : ℝ × ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    inner (𝕜 := ℝ) (pack p) a = a 0 * p.1 + a 1 * p.2 := by
  simp [pack, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

private theorem prod_gaussian_phase (v : ℝ≥0) (a b : ℝ) :
    (∫ p : ℝ × ℝ, Complex.exp ((↑(a * p.1 + b * p.2) : ℂ) * Complex.I)
      ∂(gaussianReal 0 v).prod (gaussianReal 0 v)) =
    Complex.exp (-((v : ℝ) * (a ^ 2 + b ^ 2) : ℝ) / 2) := by
  simp_rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I))
    (fun x : ℝ => Complex.exp ((b : ℂ) * (x : ℂ) * Complex.I))]
  rw [← charFun_apply_real (μ := gaussianReal 0 v), ← charFun_apply_real (μ := gaussianReal 0 v),
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- If the parent increment and independent splitting noise both have variance v,
their half-sum and half-difference are independent with variance v/2. -/
theorem gaussian_midpoint_split (v : ℝ≥0) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map
      (fun p : ℝ × ℝ => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) =
    (gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2)) := by
  let S (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  have hS : Measurable S := by dsimp [S]; fun_prop
  have hE : ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (pack ∘ S) =
      ((gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))).map pack := by
    haveI := isProbabilityMeasure_map (μ := (gaussianReal 0 v).prod (gaussianReal 0 v))
      (measurable_pack.comp hS).aemeasurable
    haveI := isProbabilityMeasure_map
      (μ := (gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))) measurable_pack.aemeasurable
    apply Measure.ext_of_charFun
    funext a
    have hφ : Continuous (fun x : EuclideanSpace ℝ (Fin 2) =>
        Complex.exp ((↑(inner (𝕜 := ℝ) x a) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (by fun_prop)
    rw [charFun_apply, charFun_apply, integral_map (measurable_pack.comp hS).aemeasurable
      hφ.measurable.aestronglyMeasurable, integral_map measurable_pack.aemeasurable
      hφ.measurable.aestronglyMeasurable]
    simp only [Function.comp_def, inner_pack]
    have hlinear (p : ℝ × ℝ) : a 0 * (S p).1 + a 1 * (S p).2 =
        ((a 0 + a 1) / 2) * p.1 + ((a 0 - a 1) / 2) * p.2 := by
      dsimp [S]
      ring
    simp_rw [hlinear]
    rw [prod_gaussian_phase, prod_gaussian_phase]
    congr 1
    push_cast
    ring
  let unpack (a : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (a 0, a 1)
  have hu : Measurable unpack := by
    have he : Measurable (WithLp.equiv 2 (Fin 2 → ℝ)) := (PiLp.continuous_equiv 2 _).measurable
    exact ((measurable_pi_apply 0).comp he).prodMk ((measurable_pi_apply 1).comp he)
  have hround : unpack ∘ pack = id := by
    funext p
    rfl
  have h := congrArg (Measure.map unpack) hE
  rw [Measure.map_map hu (measurable_pack.comp hS), Measure.map_map hu measurable_pack] at h
  simpa only [← Function.comp_assoc, hround, Function.id_comp, Measure.map_id] using h

/-- A finite block of independent parent/noise pairs refines jointly to
independent child pairs. -/
theorem gaussian_grid_split {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) :
    (Measure.pi (fun i => (gaussianReal 0 (v i)).prod (gaussianReal 0 (v i)))).map
      (fun (p : ι → ℝ × ℝ) i => (((p i).1 + (p i).2) / 2, ((p i).1 - (p i).2) / 2)) =
    Measure.pi (fun i => (gaussianReal 0 (v i / 2)).prod (gaussianReal 0 (v i / 2))) := by
  let split (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  have hs : Measurable split := by dsimp [split]; fun_prop
  symm
  apply Measure.pi_eq
  intro s hsm
  have hF : Measurable (fun (p : ι → ℝ × ℝ) i => split (p i)) :=
    measurable_pi_lambda _ fun i => hs.comp (measurable_pi_apply i)
  change ((Measure.pi (fun i => (gaussianReal 0 (v i)).prod (gaussianReal 0 (v i)))).map
    (fun p i => split (p i))) (univ.pi s) = _
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hsm)]
  rw [show (fun (p : ι → ℝ × ℝ) i => split (p i)) ⁻¹' univ.pi s =
      univ.pi (fun i => split ⁻¹' s i) from by ext p; simp [Set.mem_pi],
    Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Measure.map_apply hs (hsm i), gaussian_midpoint_split]

/-- Unit-cell increments and the independent noise for all dyadic splitting levels. -/
abbrev DyadicNoise := (ℕ ⊕ (ℕ × ℕ)) → ℝ

private noncomputable def noiseVariance : ℕ ⊕ (ℕ × ℕ) → ℝ≥0
  | .inl _ => 1
  | .inr (n, _) => (1 / 2 : ℝ≥0) ^ n

noncomputable def dyadicNoiseMeasure : Measure DyadicNoise :=
  Measure.infinitePi (fun i => gaussianReal 0 (noiseVariance i))

instance : IsProbabilityMeasure dyadicNoiseMeasure := by
  unfold dyadicNoiseMeasure
  infer_instance

theorem dyadicNoise_independent :
    iIndepFun (fun i (ω : DyadicNoise) => ω i) dyadicNoiseMeasure := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t ht
  have hh (S : Finset (ℕ ⊕ (ℕ × ℕ))) (h : ∀ i ∈ S, MeasurableSet (t i)) :
      dyadicNoiseMeasure (⋂ i ∈ S, {ω | ω i ∈ t i}) =
      ∏ i ∈ S, gaussianReal 0 (noiseVariance i) (t i) := by
    rw [show (⋂ i ∈ S, {ω : DyadicNoise | ω i ∈ t i}) = Set.pi ↑S t from by
      ext ω; simp [Set.mem_pi]]
    exact Measure.infinitePi_pi _ h
  change dyadicNoiseMeasure (⋂ i ∈ s, {ω | ω i ∈ t i}) =
    ∏ i ∈ s, dyadicNoiseMeasure {ω | ω i ∈ t i}
  rw [hh s ht]
  apply Finset.prod_congr rfl
  intro i hi
  simpa using (hh {i} (fun j hj => by simpa using ht j (Finset.mem_singleton.mp hj ▸ hi))).symm

/-- The increment of the kth cell of the level-n dyadic grid. -/
noncomputable def dyadicIncrement : ℕ → ℕ → DyadicNoise → ℝ
  | 0, k, ω => ω (.inl k)
  | n + 1, k, ω =>
    (dyadicIncrement n (k / 2) ω +
      (if k % 2 = 0 then ω (.inr (n, k / 2)) else -ω (.inr (n, k / 2)))) / 2

theorem dyadicIncrement_measurable (n k : ℕ) :
    Measurable (dyadicIncrement n k) := by
  induction n generalizing k with
  | zero => exact measurable_pi_apply _
  | succ n ih =>
    change Measurable (fun ω => (dyadicIncrement n (k / 2) ω +
      (if k % 2 = 0 then ω (.inr (n, k / 2)) else -ω (.inr (n, k / 2)))) / 2)
    have hm : Measurable (fun ω : DyadicNoise => ω (.inr (n, k / 2))) := measurable_pi_apply _
    by_cases hk : k % 2 = 0
    · simpa only [if_pos hk] using ((ih _).add hm).div_const (2 : ℝ)
    · simpa only [if_neg hk] using ((ih _).add hm.neg).div_const (2 : ℝ)

/-- The two child increments sum to the parent on every sample. -/
theorem dyadicIncrement_refine (n k : ℕ) (ω : DyadicNoise) :
    dyadicIncrement (n + 1) (2 * k) ω + dyadicIncrement (n + 1) (2 * k + 1) ω =
      dyadicIncrement n k ω := by
  have h₁ : 2 * k / 2 = k := by omega
  have h₂ : (2 * k + 1) / 2 = k := by omega
  have h₃ : 2 * k % 2 = 0 := by omega
  have h₄ : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [dyadicIncrement, h₁, h₂, h₃, h₄, if_true, if_false]
  ring

/-- Coherent dyadic evaluations starting from zero. -/
noncomputable def dyadicValue (n k : ℕ) (ω : DyadicNoise) : ℝ :=
  ∑ i ∈ Finset.range k, dyadicIncrement n i ω

theorem dyadicValue_measurable (n k : ℕ) : Measurable (dyadicValue n k) :=
  Finset.measurable_sum _ fun i _ => dyadicIncrement_measurable n i

theorem dyadicValue_refine (n k : ℕ) (ω : DyadicNoise) :
    dyadicValue (n + 1) (2 * k) ω = dyadicValue n k ω := by
  induction k with
  | zero => simp [dyadicValue]
  | succ k ih =>
    unfold dyadicValue at ih ⊢
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      add_assoc, dyadicIncrement_refine]

#print axioms gaussian_midpoint_split
#print axioms gaussian_grid_split
#print axioms dyadicNoise_independent
#print axioms dyadicIncrement_measurable
#print axioms dyadicIncrement_refine
#print axioms dyadicValue_measurable
#print axioms dyadicValue_refine

end GW.LEANG5
