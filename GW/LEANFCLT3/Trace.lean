import GW.LEANFCLT2.IncrementLaw
import GW.LEANFCLT2.Transfer

/-! Finite Gaussian increment laws and reconstruction of traces with drift. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace GW.LEANFCLT3

/-- A diagonal Gaussian kernel gives the product characteristic function
needed by the bounded triangular array theorem. -/
theorem charFun_of_diagonal_gaussian_kernel
    {Θ : Type*} [MeasurableSpace Θ] (Q : ProbabilityMeasure Θ)
    {d : ℕ} {B : Fin d → Θ → ℝ} (v : Fin d → ℝ≥0)
    (hB : ∀ j, Measurable (B j))
    (hGaussian : ∀ t : Fin d → ℝ,
      charFun ((Q : Measure Θ).map (fun ω ↦ ∑ j, t j * B j ω)) 1 =
        Complex.exp (-(↑(∑ j, t j ^ 2 * (v j : ℝ)) : ℂ) / 2))
    (a : EuclideanSpace ℝ (Fin d)) :
    charFun ((Q : Measure Θ).map (fun ω ↦ (WithLp.equiv 2 _).symm (fun j ↦ B j ω))) a =
      ∏ j, charFun (gaussianReal 0 (v j)) (a j) := by
  have hm : Measurable (fun ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ B j ω)) :=
    (PiLp.continuous_equiv_symm 2 _).measurable.comp (measurable_pi_lambda _ hB)
  have hs : Measurable (fun ω ↦ ∑ j, a j * B j ω) :=
    Finset.measurable_sum _ fun j _ ↦ (hB j).const_mul _
  have heq : charFun ((Q : Measure Θ).map
      (fun ω ↦ (WithLp.equiv 2 _).symm (fun j ↦ B j ω))) a =
      charFun ((Q : Measure Θ).map (fun ω ↦ ∑ j, a j * B j ω)) 1 := by
    have hphase : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((↑(@inner ℝ _ _ x a) : ℂ) * Complex.I)) := by fun_prop
    have hphase₁ : Continuous (fun x : ℝ ↦ Complex.exp ((↑(1 : ℝ) : ℂ) * x * Complex.I)) :=
      by fun_prop
    rw [charFun_apply, charFun_apply_real, integral_map hm.aemeasurable
      hphase.aestronglyMeasurable, integral_map hs.aemeasurable
      hphase₁.aestronglyMeasurable]
    congr 1
    funext ω
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [heq, hGaussian a]
  simp only [charFun_gaussianReal, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A finite trace is a fixed continuous readout of the increment vector plus
deterministic drift. Coordinatewise drift convergence suffices on a finite trace. -/
theorem tendsto_finite_trace_of_incrementLaw
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {E I : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [Fintype I]
    (P : ℕ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Θ)
    {A : ℕ → Ω → E} {B : Θ → E} (hA : ∀ n, Measurable (A n)) (hB : Measurable B)
    (hweak : Tendsto (fun n ↦ (P n).map (hA n).aemeasurable) atTop
      (𝓝 (Q.map hB.aemeasurable)))
    (read : E → I → ℝ) (hread : Continuous read)
    {drift : ℕ → I → ℝ} {limitDrift : I → ℝ}
    (hdrift : ∀ i, Tendsto (fun n ↦ drift n i) atTop (𝓝 (limitDrift i))) :
    ∃ (hm : ∀ n, Measurable (fun ω ↦ read (A n ω) + drift n))
      (hm₀ : Measurable (fun ω ↦ read (B ω) + limitDrift)),
      Tendsto (fun n ↦ (P n).map (hm n).aemeasurable) atTop (𝓝 (Q.map hm₀.aemeasurable)) := by
  let g (n : ℕ) (ω : Ω) := read (A n ω) + drift n
  let g' (n : ℕ) (ω : Ω) := read (A n ω) + limitDrift
  let g₀ (ω : Θ) := read (B ω) + limitDrift
  have hm n : Measurable (g n) := (hread.measurable.comp (hA n)).add measurable_const
  have hm' n : Measurable (g' n) := (hread.measurable.comp (hA n)).add measurable_const
  have hm₀ : Measurable g₀ := (hread.measurable.comp hB).add measurable_const
  have hread' : Continuous (fun x ↦ read x + limitDrift) := hread.add continuous_const
  have hw : Tendsto (fun n ↦ (P n).map (hm' n).aemeasurable) atTop
      (𝓝 (Q.map hm₀.aemeasurable)) := by
    convert ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hweak hread' using 2 <;>
      apply Subtype.ext <;>
      simp [ProbabilityMeasure.toMeasure_map, Measure.map_map, hread'.measurable, hA, hB,
        g', g₀, Function.comp_def]
  refine ⟨hm, hm₀, ?_⟩
  apply GW.LEANFCLT2.tendsto_law_of_approximating_laws
  intro ε hε
  refine ⟨fun n ↦ (P n).map (hm' n).aemeasurable, Q.map hm₀.aemeasurable, hw, ?_, ?_⟩
  · have ht : Tendsto drift atTop (𝓝 limitDrift) := tendsto_pi_nhds.mpr hdrift
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
    simp only [ProbabilityMeasure.toMeasure_map]
    apply GW.LEANFCLT2.levyProkhorovDist_le_of_coupling (hm n) (hm' n) hε.le
    have hzero : {ω | ε < dist (g n ω) (g' n ω)} = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro ω hω
      change ε < dist (read (A n ω) + drift n) (read (A n ω) + limitDrift) at hω
      rw [dist_add_left] at hω
      exact (not_lt_of_ge hn.le) hω
    rw [hzero, measure_empty]
    exact zero_le _
  · simpa only [levyProkhorovDist_self] using hε.le

/-- The centered bounded array with diagonal limiting increment covariance
gives Gaussian trace limits after continuous readout and deterministic drift. -/
theorem tendsto_finite_trace_of_bounded_increments
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {I : Type} [Fintype I] {d : ℕ} {k : ℕ → ℕ}
    (P : ℕ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Θ)
    (X : ∀ n, Fin (k n) → Ω → Fin d → ℝ)
    (hm : ∀ n i, Measurable (X n i))
    (hind : ∀ n, iIndepFun (X n) (P n : Measure Ω))
    (hmean : ∀ n i j, ∫ ω, X n i ω j ∂(P n : Measure Ω) = 0)
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hb₀ : Tendsto b atTop (𝓝 0))
    (hX : ∀ n i j, ∀ᵐ ω ∂(P n : Measure Ω), |X n i ω j| ≤ b n)
    (v : Fin d → ℝ≥0)
    (hcov : ∀ j l, Tendsto (fun n ↦ ∑ i, ∫ ω, X n i ω j * X n i ω l ∂(P n : Measure Ω))
      atTop (𝓝 (if j = l then (v j : ℝ) else 0)))
    {B : Fin d → Θ → ℝ} (hB : ∀ j, Measurable (B j))
    (hGaussian : ∀ t : Fin d → ℝ,
      charFun ((Q : Measure Θ).map (fun ω ↦ ∑ j, t j * B j ω)) 1 =
        Complex.exp (-(↑(∑ j, t j ^ 2 * (v j : ℝ)) : ℂ) / 2))
    (read : EuclideanSpace ℝ (Fin d) → I → ℝ) (hread : Continuous read)
    {drift : ℕ → I → ℝ} {limitDrift : I → ℝ}
    (hdrift : ∀ i, Tendsto (fun n ↦ drift n i) atTop (𝓝 (limitDrift i))) :
    let S (n : ℕ) (ω : Ω) : I → ℝ :=
      read ((WithLp.equiv 2 _).symm (fun j ↦ ∑ i, X n i ω j)) + drift n
    let S₀ (ω : Θ) : I → ℝ :=
      read ((WithLp.equiv 2 _).symm (fun j ↦ B j ω)) + limitDrift
    ∃ (hS : ∀ n, Measurable (S n)) (hS₀ : Measurable S₀),
      Tendsto (fun n ↦ (P n).map (hS n).aemeasurable) atTop (𝓝 (Q.map hS₀.aemeasurable)) := by
  let toEuclid := (WithLp.equiv 2 (Fin d → ℝ)).symm
  let target (ω : Θ) := toEuclid (fun j ↦ B j ω)
  have htarget : Measurable target :=
    (PiLp.continuous_equiv_symm 2 _).measurable.comp (measurable_pi_lambda _ hB)
  have hchar (a : EuclideanSpace ℝ (Fin d)) :
      charFun (↑(Q.map htarget.aemeasurable) : Measure _) a =
        ∏ j, charFun (gaussianReal 0 (v j)) (a j) :=
    charFun_of_diagonal_gaussian_kernel Q v hB hGaussian a
  letI (n : ℕ) : IsProbabilityMeasure (P n : Measure Ω) := (P n).2
  obtain ⟨hS, hweak⟩ := GW.LEANFCLT2.tendsto_incrementLaw_bounded_array
    (Ω := fun _ ↦ Ω) (fun n ↦ (P n : Measure Ω)) X hm hind hmean hb hb₀ hX v hcov
    (Q.map htarget.aemeasurable) hchar
  exact tendsto_finite_trace_of_incrementLaw P Q hS htarget hweak read hread hdrift

/-- A uniform per-mark first-moment bound removes the row covariance
correction when the row length times the squared bound tends to zero. -/
theorem tendsto_centering_correction
    {k : ℕ → ℕ} {m : ∀ n, Fin (k n) → ℝ} {m' : ∀ n, Fin (k n) → ℝ}
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hm : ∀ n i, |m n i| ≤ b n) (hm' : ∀ n i, |m' n i| ≤ b n)
    (hsize : Tendsto (fun n ↦ (k n : ℝ) * b n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i, m n i * m' n i) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ hsize
  intro n
  calc
    ‖∑ i, m n i * m' n i‖ ≤ ∑ i, ‖m n i * m' n i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (k n), b n ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs, abs_mul, pow_two]
      exact mul_le_mul (hm n i) (hm' n i) (abs_nonneg _) (hb n)
    _ = (k n : ℝ) * b n ^ 2 := by simp

/-- The exclusive-mark array needs only uncentered second moments and
a first-moment bound of the order used for the retained scores in §6. -/
theorem tendsto_finite_trace_of_exclusive_marks
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {I : Type} [Fintype I] {d : ℕ} {k : ℕ → ℕ}
    (P : ℕ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Θ)
    (M : ∀ n, Fin (k n) → Ω → Fin d → ℝ)
    (hm : ∀ n i, Measurable (M n i))
    (hind : ∀ n, iIndepFun (M n) (P n : Measure Ω))
    {b c : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hb₀ : Tendsto b atTop (𝓝 0))
    (hM : ∀ n i j, ∀ᵐ ω ∂(P n : Measure Ω), |M n i ω j| ≤ b n)
    (hexclusive : ∀ n i j l, j ≠ l →
      ∀ᵐ ω ∂(P n : Measure Ω), M n i ω j * M n i ω l = 0)
    (hc : ∀ n, 0 ≤ c n)
    (hcSize : Tendsto (fun n ↦ (k n : ℝ) * c n ^ 2) atTop (𝓝 0))
    (hfirst : ∀ n i j, |∫ ω, M n i ω j ∂(P n : Measure Ω)| ≤ c n)
    (v : Fin d → ℝ≥0)
    (hvar : ∀ j, Tendsto (fun n ↦ ∑ i, ∫ ω, (M n i ω j) ^ 2 ∂(P n : Measure Ω))
      atTop (𝓝 (v j : ℝ)))
    {B : Fin d → Θ → ℝ} (hB : ∀ j, Measurable (B j))
    (hGaussian : ∀ t : Fin d → ℝ,
      charFun ((Q : Measure Θ).map (fun ω ↦ ∑ j, t j * B j ω)) 1 =
        Complex.exp (-(↑(∑ j, t j ^ 2 * (v j : ℝ)) : ℂ) / 2))
    (read : EuclideanSpace ℝ (Fin d) → I → ℝ) (hread : Continuous read)
    {drift : ℕ → I → ℝ} {limitDrift : I → ℝ}
    (hdrift : ∀ i, Tendsto (fun n ↦ drift n i) atTop (𝓝 (limitDrift i))) :
    let S (n : ℕ) (ω : Ω) : I → ℝ := read ((WithLp.equiv 2 _).symm (fun j ↦
      ∑ i, (M n i ω j - ∫ x, M n i x j ∂(P n : Measure Ω)))) + drift n
    let S₀ (ω : Θ) : I → ℝ :=
      read ((WithLp.equiv 2 _).symm (fun j ↦ B j ω)) + limitDrift
    ∃ (hS : ∀ n, Measurable (S n)) (hS₀ : Measurable S₀),
      Tendsto (fun n ↦ (P n).map (hS n).aemeasurable) atTop (𝓝 (Q.map hS₀.aemeasurable)) := by
  let m n i j := ∫ ω, M n i ω j ∂(P n : Measure Ω)
  let center n i (x : Fin d → ℝ) : Fin d → ℝ := fun j ↦ x j - m n i j
  let X n i := center n i ∘ M n i
  have hmcenter n i : Measurable (center n i) :=
    measurable_pi_lambda _ fun j ↦ (measurable_pi_apply j).sub measurable_const
  have hcoord n i j : Measurable (fun ω ↦ M n i ω j) :=
    (measurable_pi_apply j).comp (hm n i)
  letI (n : ℕ) : IsProbabilityMeasure (P n : Measure Ω) := (P n).2
  have hInt n i j : Integrable (fun ω ↦ M n i ω j) (P n : Measure Ω) :=
    ⟨(hcoord n i j).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (by simpa only [Real.norm_eq_abs] using hM n i j)⟩
  have hmean n i j : ∫ ω, X n i ω j ∂(P n : Measure Ω) = 0 := by
    change (∫ ω, M n i ω j - m n i j ∂(P n : Measure Ω)) = 0
    rw [integral_sub (hInt n i j) (integrable_const (m n i j))]
    simp [m]
  have hX n i j : ∀ᵐ ω ∂(P n : Measure Ω), |X n i ω j| ≤ 2 * b n := by
    have hmabs : |m n i j| ≤ b n := by
      change |∫ ω, M n i ω j ∂(P n : Measure Ω)| ≤ b n
      rw [← Real.norm_eq_abs]
      have hnorm : ∀ᵐ ω ∂(P n : Measure Ω), ‖M n i ω j‖ ≤ b n := by
        simpa only [Real.norm_eq_abs] using hM n i j
      simpa using norm_integral_le_of_norm_le (integrable_const (b n)) hnorm
    filter_upwards [hM n i j] with ω hω
    exact (abs_sub _ _).trans (by linarith)
  have hraw j l : Tendsto (fun n ↦ ∑ i, ∫ ω, M n i ω j * M n i ω l ∂(P n : Measure Ω))
      atTop (𝓝 (if j = l then (v j : ℝ) else 0)) := by
    by_cases hjl : j = l
    · subst l
      simpa only [if_pos rfl, pow_two] using hvar j
    · have hz n i : ∫ ω, M n i ω j * M n i ω l ∂(P n : Measure Ω) = 0 := by
        rw [integral_congr_ae (hexclusive n i j l hjl)]
        simp
      simpa only [if_neg hjl, hz, Finset.sum_const_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  have hcov j l : Tendsto (fun n ↦ ∑ i, ∫ ω, X n i ω j * X n i ω l ∂(P n : Measure Ω))
      atTop (𝓝 (if j = l then (v j : ℝ) else 0)) := by
    have heq n i : (∫ ω, X n i ω j * X n i ω l ∂(P n : Measure Ω)) =
        (∫ ω, M n i ω j * M n i ω l ∂(P n : Measure Ω)) - m n i j * m n i l := by
      apply GW.LEANFCLT.integral_centered_mul (hInt n i j) (hInt n i l)
      refine ⟨((hcoord n i j).mul (hcoord n i l)).aestronglyMeasurable,
        hasFiniteIntegral_of_bounded (C := b n * b n) ?_⟩
      filter_upwards [hM n i j, hM n i l] with ω hj hl
      simpa only [Real.norm_eq_abs, abs_mul] using mul_le_mul hj hl (abs_nonneg _) (hb n)
    simp_rw [heq, Finset.sum_sub_distrib]
    simpa only [sub_zero] using (hraw j l).sub
      (tendsto_centering_correction hc (fun n i ↦ hfirst n i j) (fun n i ↦ hfirst n i l) hcSize)
  exact tendsto_finite_trace_of_bounded_increments P Q X
    (fun n i ↦ (hmcenter n i).comp (hm n i))
    (fun n ↦ (hind n).comp (center n) (hmcenter n)) hmean
    (fun n ↦ mul_nonneg (by norm_num) (hb n))
    (by simpa only [mul_zero] using hb₀.const_mul 2) hX v hcov hB hGaussian read hread hdrift

#print axioms charFun_of_diagonal_gaussian_kernel
#print axioms tendsto_finite_trace_of_incrementLaw
#print axioms tendsto_finite_trace_of_bounded_increments
#print axioms tendsto_centering_correction
#print axioms tendsto_finite_trace_of_exclusive_marks

end GW.LEANFCLT3
