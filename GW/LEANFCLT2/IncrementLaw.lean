import GW.LEANFCLT2.FourierWeak
import GW.LEANFCLT.TriangularCLT
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Variance

/-! Weak convergence for GW's bounded independent increment arrays. -/

open Filter Set MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace GW.LEANFCLT2

noncomputable section

private theorem compactContainment_of_secondMoment
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E]
    {μ : ℕ → ProbabilityMeasure E}
    (hint : ∀ n, Integrable (fun x : E ↦ ‖x‖ ^ 2) (μ n : Measure E))
    {C : ℝ} (hC : ∀ᶠ n in atTop, (∫ x, ‖x‖ ^ 2 ∂(μ n : Measure E)) ≤ C)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ ∀ᶠ n in atTop, (μ n : Measure E) Kᶜ ≤ ε := by
  by_cases ht : ε = ∞
  · exact ⟨∅, isCompact_empty, by simp [ht]⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
  let B : ℝ := (max C 0 + 1) / ε.toReal
  have hB : 0 < B := by dsimp [B]; positivity
  have hBe : B * ε.toReal = max C 0 + 1 := div_mul_cancel₀ _ he.ne'
  let K := Metric.closedBall (0 : E) (Real.sqrt B)
  refine ⟨K, isCompact_closedBall _ _, ?_⟩
  filter_upwards [hC] with n hn
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x : E ↦ sq_nonneg ‖x‖)
    (hint n) B
  have hs : Kᶜ ⊆ {x | B ≤ ‖x‖ ^ 2} := by
    intro x hx
    have hx' : Real.sqrt B < ‖x‖ := by
      simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
    change B ≤ ‖x‖ ^ 2
    rw [← Real.sq_sqrt hB.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg B) hx'.le 2
  have hb : B * (μ n : Measure E).real Kᶜ ≤ C :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hs (measure_ne_top _ _)) hB.le).trans (hm.trans hn)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ht]
  change (μ n : Measure E).real Kᶜ ≤ ε.toReal
  apply (mul_le_mul_left hB).mp
  rw [hBe]
  exact hb.trans (le_max_left C 0 |>.trans (by linarith))

/-- Fourier convergence plus an eventual bound on second moments suffices in
a proper separable inner product space. -/
theorem tendsto_of_charFun_of_secondMoment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h : ∀ t, Tendsto (fun n ↦ charFun (μ n : Measure E) t) atTop
      (𝓝 (charFun (ν : Measure E) t)))
    (hint : ∀ n, Integrable (fun x : E ↦ ‖x‖ ^ 2) (μ n : Measure E))
    {C : ℝ} (hC : ∀ᶠ n in atTop, (∫ x, ‖x‖ ^ 2 ∂(μ n : Measure E)) ≤ C) :
    Tendsto μ atTop (𝓝 ν) :=
  tendsto_of_charFun_of_compactContainment h (compactContainment_of_secondMoment hint hC)

private theorem charFun_euclidean_map {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] {P : Measure Ω} {X : Ω → ι → ℝ} (hX : Measurable X)
    (a : EuclideanSpace ℝ ι) :
    charFun (P.map ((WithLp.equiv 2 _).symm ∘ X)) a =
      charFun (P.map (fun ω => ∑ i, a i * X ω i)) 1 := by
  have hm := (PiLp.continuous_equiv_symm 2 (fun _ : ι ↦ ℝ)).measurable.comp hX
  have hs : Measurable (fun ω => ∑ i, a i * X ω i) :=
    Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hX).const_mul _
  rw [charFun_eq_integral_innerProbChar, charFun_eq_integral_innerProbChar,
    integral_map hm.aemeasurable (innerProbChar a).continuous.aestronglyMeasurable,
    integral_map hs.aemeasurable (innerProbChar (1 : ℝ)).continuous.aestronglyMeasurable]
  congr 1
  funext ω
  simp [innerProbChar_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private theorem centered_row_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (X : Fin k → Ω → ℝ)
    (hind : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hLp : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) :
    (∫ ω, (∑ i, X i ω) ^ 2 ∂P) = ∑ i, ∫ ω, (X i ω) ^ 2 ∂P := by
  have hms : Measurable (∑ i, X i) := by
    convert (Finset.measurable_sum Finset.univ fun i _ ↦ hm i) using 1
    exact funext fun ω ↦ Finset.sum_apply ω Finset.univ X
  have hzero : ∫ ω, (∑ i, X i) ω ∂P = 0 := by
    simp only [Finset.sum_apply, integral_finset_sum _ (fun i _ ↦ (hLp i).integrable one_le_two),
      hmean, Finset.sum_const_zero]
  have hv := IndepFun.variance_sum (s := Finset.univ)
    (fun i _ ↦ hLp i) (fun i _ j _ hij ↦ hind.indepFun hij)
  rw [variance_of_integral_eq_zero hms.aemeasurable hzero] at hv
  have hvar (i : Fin k) := variance_of_integral_eq_zero (hm i).aemeasurable (hmean i)
  simpa only [Finset.sum_apply, hvar] using hv

/-- A bounded independent triangular array converges in law as a whole
increment vector. The limiting law has the characteristic function of
independent centered Gaussian increments of variances v. -/
theorem tendsto_incrementLaw_bounded_array {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {d : ℕ} (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} (X : ∀ n, Fin (k n) → Ω n → Fin d → ℝ)
    (hm : ∀ n i, Measurable (X n i)) (hind : ∀ n, iIndepFun (X n) (P n))
    (hmean : ∀ n i j, ∫ ω, X n i ω j ∂P n = 0)
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hb₀ : Tendsto b atTop (𝓝 0))
    (hX : ∀ n i j, ∀ᵐ ω ∂P n, |X n i ω j| ≤ b n)
    (v : Fin d → ℝ≥0)
    (hcov : ∀ j l, Tendsto (fun n => ∑ i, ∫ ω, X n i ω j * X n i ω l ∂P n)
      atTop (𝓝 (if j = l then (v j : ℝ) else 0)))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hν : ∀ t : EuclideanSpace ℝ (Fin d), charFun (ν : Measure _) t = ∏ j, charFun (gaussianReal 0 (v j)) (t j)) :
    let S (n : ℕ) (ω : Ω n) : EuclideanSpace ℝ (Fin d) :=
      (WithLp.equiv 2 _).symm (fun j ↦ ∑ i, X n i ω j)
    ∃ hS : ∀ n, Measurable (S n),
      Tendsto (fun n ↦ ProbabilityMeasure.map (⟨P n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (hS n).aemeasurable) atTop (𝓝 ν) := by
  dsimp only
  let Q (n : ℕ) (ω : Ω n) (j : Fin d) := ∑ i, X n i ω j
  have hmj n i j : Measurable (fun ω ↦ X n i ω j) :=
    (measurable_pi_apply j).comp (hm n i)
  have hQ n : Measurable (Q n) := measurable_pi_lambda _ fun j ↦
    Finset.measurable_sum _ fun i _ ↦ hmj n i j
  have hS n := (PiLp.continuous_equiv_symm 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (hQ n)
  refine ⟨hS, tendsto_of_charFun_of_compactContainment (fun t ↦ ?_) ?_⟩
  · simp_rw [ProbabilityMeasure.toMeasure_map, hν t]
    change Tendsto (fun n ↦ charFun ((P n).map ((WithLp.equiv 2 _).symm ∘ Q n)) t) _ _
    have hmap n := charFun_euclidean_map (P := P n) (hQ n) t
    simp_rw [hmap]
    convert GW.LEANFCLT.tendsto_charFun_increment_array P X hm hind hmean hb hb₀ hX v hcov
      (fun j ↦ t j) using 2 with n
    congr 1
    congr 1
    funext ω
    exact (Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _).trans Finset.sum_comm
  · let C := ∑ j, ((v j : ℝ) + 1)
    have hLp n i j : MemLp (fun ω ↦ X n i ω j) 2 (P n) :=
      memLp_of_bounded ((hX n i j).mono fun ω hw ↦ abs_le.mp hw)
        (hmj n i j).aestronglyMeasurable 2
    have hint n j : Integrable (fun ω ↦ (Q n ω j) ^ 2) (P n) := by
      apply MemLp.integrable_sq
      convert (memLp_finset_sum' Finset.univ fun i _ ↦ hLp n i j) using 1
      funext ω
      exact (Finset.sum_apply ω Finset.univ (fun i ω ↦ X n i ω j)).symm
    have hnorm n : (fun ω ↦ ‖(WithLp.equiv 2 _).symm (Q n ω)‖ ^ 2) =
        fun ω ↦ ∑ j, (Q n ω j) ^ 2 := by
      funext ω
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    have hsq : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) :=
      continuous_norm.pow 2
    refine compactContainment_of_secondMoment (C := C) (fun n ↦ ?_) ?_
    · rw [ProbabilityMeasure.toMeasure_map]
      change Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
        ((P n).map ((WithLp.equiv 2 _).symm ∘ Q n))
      rw [integrable_map_measure hsq.aestronglyMeasurable (hS n).aemeasurable]
      change Integrable (fun ω ↦ ‖(WithLp.equiv 2 _).symm (Q n ω)‖ ^ 2) (P n)
      rw [hnorm n]
      exact integrable_finset_sum _ fun j _ ↦ hint n j
    · have hbound : ∀ᶠ n in atTop, ∀ j, (∑ i, ∫ ω, X n i ω j * X n i ω j ∂P n) ≤
          (v j : ℝ) + 1 := by
        rw [Filter.eventually_all]
        intro j
        exact (hcov j j).eventually_le_const (by simp)
      filter_upwards [hbound] with n hn
      rw [ProbabilityMeasure.toMeasure_map]
      change (∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2
        ∂((P n).map ((WithLp.equiv 2 _).symm ∘ Q n))) ≤ C
      rw [integral_map (hS n).aemeasurable hsq.aestronglyMeasurable]
      change (∫ ω, ‖(WithLp.equiv 2 _).symm (Q n ω)‖ ^ 2 ∂P n) ≤ C
      rw [hnorm n, integral_finset_sum _ fun j _ ↦ hint n j]
      apply Finset.sum_le_sum
      intro j _
      have hi := (hind n).comp (fun _ ↦ fun x : Fin d → ℝ ↦ x j)
        (fun _ ↦ measurable_pi_apply j)
      rw [show (∫ ω, (Q n ω j) ^ 2 ∂P n) = _ from
        centered_row_secondMoment _ hi (fun i ↦ hmj n i j) (fun i ↦ hLp n i j)
          (fun i ↦ hmean n i j)]
      simpa only [pow_two] using hn j

#print axioms tendsto_of_charFun_of_secondMoment
#print axioms tendsto_incrementLaw_bounded_array

end

end GW.LEANFCLT2
