import GW.LEANGAUSS.Gaussian
import GW.LEANBP.Assembly

/-! Symmetry identifies the affine law of the oracle minimizer with the sign convention in LEANBP. -/

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GW.LEANG5

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem chernoff_symmetric [IsProbabilityMeasure P] {W : ℝ → Ω → ℝ}
    (hW : LEANGAUSS.HasGaussianKernel P W LEANGAUSS.brownianCov)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hunique : ∀ᵐ ω ∂P, ∃! x, ∀ t, LEANBM.objective W ω t ≤ LEANBM.objective W ω x)
    (hcoer : ∀ᵐ ω ∂P, Filter.Tendsto (LEANBM.objective W ω) (Filter.cocompact ℝ) Filter.atBot) :
    P.map (LEANBM.chernoff W) = P.map (fun ω => -LEANBM.chernoff W ω) := by
  let V (t : ℝ) := W (-t)
  have hV : LEANGAUSS.HasGaussianKernel P V LEANGAUSS.brownianCov := by
    refine ⟨fun t => hW.1 (-t), ?_⟩
    intro ι _ t a
    have he (s t : ℝ) : LEANGAUSS.brownianCov (-s) (-t) = LEANGAUSS.brownianCov s t := by
      unfold LEANGAUSS.brownianCov
      rw [show -s - -t = -(s - t) by ring]
      simp [abs_sub_comm t s]
    simpa only [V, he] using hW.2 ι (fun i => -t i) a
  have h := congrArg (Measure.map LEANBM.argmax)
    (LEANGAUSS.gaussian_drift_law hW hV (fun t => -t ^ 2))
  have hm : Measurable LEANBM.argmax :=
    LEANBM.measurable_argmax (fun _ => measurable_pi_apply _)
  rw [Measure.map_map hm (measurable_pi_lambda _ fun t => (hW.1 t).add_const _),
    Measure.map_map hm (measurable_pi_lambda _ fun t => (hV.1 t).add_const _)] at h
  refine h.trans (Measure.map_congr ?_)
  filter_upwards [hcont, hunique, hcoer] with ω hc hu hg
  have hf : Continuous (LEANBM.objective W ω) := hc.sub (continuous_id.pow 2)
  have hr : (fun t => V t ω + -t ^ 2) = fun t => LEANBM.objective W ω (-t) := by
    ext t
    simp [V, LEANBM.objective, sub_eq_add_neg]
  change LEANBM.argmax (fun t => V t ω + -t ^ 2) = _
  rw [hr]
  apply LEANBM.argmax_eq_leftmost (hf.comp continuous_neg)
    (hg.comp (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact)
  · intro y
    simpa [LEANBM.chernoff] using (LEANBM.argmax_spec hf hg).1 (-y)
  · intro y hy
    change LEANBM.objective W ω (-y) =
      LEANBM.objective W ω (- -LEANBM.chernoff W ω) at hy
    rw [neg_neg] at hy
    have hmax : ∀ t, LEANBM.objective W ω t ≤ LEANBM.objective W ω (LEANBM.chernoff W ω) :=
      (LEANBM.argmax_spec hf hg).1
    have huniq := hu.unique (fun t => (hmax t).trans_eq hy.symm) hmax
    exact le_of_eq (by simpa only [neg_neg] using congrArg Neg.neg huniq.symm)

/-- A symmetric Chernoff law turns the plus-affine representation into the
minus-affine representation used by the CDF assembly. -/
theorem reflected_affine {X Z : Ω → ℝ} (hZ : Measurable Z)
    (hsym : P.map Z = P.map (fun ω => -Z ω)) {z c : ℝ}
    (hlaw : P.map X = P.map (fun ω => z + c * Z ω)) :
    P.map X = (P.map Z).map (fun x => z - c * x) := by
  have hadd : Measurable (fun x : ℝ => z + c * x) := by fun_prop
  have hsub : Measurable (fun x : ℝ => z - c * x) := by fun_prop
  have h := congrArg (Measure.map (fun x : ℝ => z + c * x)) hsym
  rw [Measure.map_map hadd hZ, Measure.map_map hadd hZ.neg] at h
  rw [hlaw, Measure.map_map hsub hZ]
  simpa only [Function.comp_def, mul_neg, sub_eq_add_neg] using h

/-- The whole-line reflected affine law, in the exact form required by LEANBP. -/
theorem oracle_reflected_law [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (B t)) (hi : LEANBM2.FiniteIndependentIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) {J σ : ℝ}
    (hJ : 0 < J) (hσ : 0 < σ) (hvar : σ ^ 2 = 2 * J / 3) (z : ℝ) :
    (P.prod P).map (fun ω => LEANBM.argmax
      (fun s => -(σ * LEANBM.twoSided B s ω + σ ^ 2 / 2 * (s - z) ^ 2))) =
      ((P.prod P).map (LEANBM.chernoff (LEANBM.twoSided B))).map
        (fun x => z - LEANGAUSS.chernoffScale J * x) := by
  have hW := LEANGAUSS.twoSided_gaussian_kernel_of_increments hm hi hl
  have hc := LEANBM.ae_continuous_twoSided hcont
  have hg := LEANBM.ae_coercive_of_shell_bound (ne_top_of_le_ne_top LEANBM2.summable_shellBound
    (ENNReal.tsum_le_tsum fun n => LEANBM.measure_shellFailure_le_of_finset hc n
      (LEANBM2.measure_twoSided_grid hm hi hl n)))
  have hu : ∀ᵐ ω ∂(P.prod P), ∃! x, ∀ t,
      LEANBM.objective (LEANBM.twoSided B) ω t ≤ LEANBM.objective (LEANBM.twoSided B) ω x := by
    filter_upwards [(LEANBM2.chernoff_spec_twoSided hm hcont hi hl).2] with ω hω
    exact ⟨_, (hω _).2 rfl, fun x hx => (hω x).1 hx⟩
  exact reflected_affine (LEANBM.measurable_chernoff (fun q => hW.1 q))
    (chernoff_symmetric hW hc hu hg)
    (LEANGAUSS.chernoff_argmin_law_of_increments hm hi hl hcont hJ hσ hvar z)

#print axioms oracle_reflected_law
#print axioms chernoff_symmetric
#print axioms reflected_affine

end GW.LEANG5
