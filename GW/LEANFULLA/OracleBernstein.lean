import GW.LEANFULLA.OracleMoments

/-! Bernstein control and the finite comparison prefix on the mixed sample. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANFBALL2

noncomputable section

/-- The deterministic family is tested on the independent occupied cells.
Each response can have its own envelope and raw second-moment budget. -/
theorem mixed_oracle_mesh (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    {κ : Type*} [Fintype κ] (n : ℕ) (g : κ → Cell → ℝ)
    (hg : ∀ k, Measurable (g k)) (A V : κ → ℝ)
    (hA : ∀ k, 0 < A k) (hV : ∀ k, 0 ≤ V k)
    (hbound : ∀ k, ∀ᵐ o ∂cellLaw μ, |g k o| ≤ A k)
    (hmoment : ∀ k, (∫ o, g k o ^ 2 ∂cellLaw μ) ≤ V k)
    {u : ℝ} (hu : 0 < u) :
    LEANG3.Except (cellSampleLaw μ n)
      (ENNReal.ofReal (Fintype.card κ * (2 * Real.exp (-u)))) (fun row =>
        ∀ k, |(∑ i, g k (row i)) - (n : ℝ) * (∫ o, g k o ∂cellLaw μ)| ≤
          2 * Real.sqrt ((n : ℝ) * V k * u) + 4 * A k * u) := by
  classical
  let P := cellLaw μ
  let Q := cellSampleLaw μ n
  haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (cellLaw μ))
  haveI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (cellSampleLaw μ n))
  let mean (k : κ) := ∫ o, g k o ∂P
  let X (k : κ) (i : Fin n) (row : CellSample n) := g k (row i) - mean k
  let threshold (k : κ) := 2 * Real.sqrt ((n : ℝ) * V k * u) + 4 * A k * u
  let bad (k : κ) := {row | threshold k ≤ |∑ i : Fin n, X k i row|}
  have hiid := cell_sample_iid μ n
  have htransfer (f : Cell → ℝ) (hf : Measurable f) (i : Fin n) :
      (∫ row : CellSample n, f (row i) ∂Q) = ∫ o, f o ∂P := by
    change _ = ∫ o, f o ∂cellLaw μ
    rw [← hiid.2 i, integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]
  have htail (k : κ) : Q.real (bad k) ≤ 2 * Real.exp (-u) := by
    have hgI : Integrable (g k) P :=
      (integrable_const (A k)).mono' (hg k).aestronglyMeasurable (by
        simpa only [Real.norm_eq_abs] using hbound k)
    have hg₂ : Integrable (fun o => g k o ^ 2) P :=
      (integrable_const (A k ^ 2)).mono' ((hg k).pow_const 2).aestronglyMeasurable (by
        filter_upwards [hbound k] with o ho
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ho 2)
    have hmean : |mean k| ≤ A k := by
      refine abs_integral_le_integral_abs.trans ?_
      simpa using integral_mono_ae hgI.abs (integrable_const (A k)) (hbound k)
    have hXi (i : Fin n) : Measurable (X k i) :=
      ((hg k).comp (measurable_pi_apply i)).sub measurable_const
    have hX : iIndepFun (X k) Q :=
      hiid.1.comp (fun _ o => g k o - mean k) (fun _ => (hg k).sub measurable_const)
    have hbounded (i : Fin n) : ∀ᵐ row ∂Q, |X k i row| ≤ 2 * A k := by
      have ho : ∀ᵐ o ∂(Q.map (fun row : CellSample n => row i)), |g k o| ≤ A k := by
        rw [hiid.2 i]
        exact hbound k
      have h := ae_of_ae_map (measurable_pi_apply i).aemeasurable ho
      filter_upwards [h] with row hrow
      exact (abs_sub _ _).trans (by linarith only [hrow, hmean])
    have hvar : (∫ o, (g k o - mean k) ^ 2 ∂P) ≤ V k := by
      calc
        _ = (∫ o, g k o ^ 2 ∂P) - (mean k) ^ 2 := by
          have hfun : (fun o => (g k o - mean k) ^ 2) =
              fun o => (g k o ^ 2 - (2 * mean k) * g k o) + mean k ^ 2 := by
            funext o
            ring
          have hmul : Integrable (fun o => (2 * mean k) * g k o) P :=
            hgI.const_mul (2 * mean k)
          rw [hfun]
          have hsum := integral_add (hg₂.sub hmul) (integrable_const (mean k ^ 2))
          simp only [Pi.sub_apply] at hsum
          rw [hsum, integral_sub hg₂ hmul, integral_const_mul, integral_const]
          have hP : P.real univ = 1 := by simp [Measure.real]
          rw [smul_eq_mul, hP, one_mul]
          change _ - 2 * mean k * mean k + mean k ^ 2 = _
          ring
        _ ≤ V k := sub_le_self _ (sq_nonneg _) |>.trans (hmoment k)
    have hc : (∫ o, g k o - mean k ∂P) = 0 := by
      rw [integral_sub hgI (integrable_const _), integral_const]
      simp [mean]
    have H := LEANEMP.bernstein_sqrt (Finset.univ : Finset (Fin n)) hXi hX
      (b := 2 * A k) (mul_pos (by norm_num) (hA k)) hu (fun _ => V k) (fun _ _ => hV k)
      (fun i _ => hbounded i) (fun i _ => (htransfer _ ((hg k).sub measurable_const) i).trans hc)
      (fun i _ => (htransfer _ (((hg k).sub measurable_const).pow_const 2) i).trans_le hvar)
    simpa [bad, threshold, nsmul_eq_mul, mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num,
      ← mul_assoc (2 : ℝ) 2 (A k)] using H
  have hbad : Q.real (⋃ k, bad k) ≤ Fintype.card κ * (2 * Real.exp (-u)) := by
    exact (measureReal_iUnion_fintype_le bad).trans (by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => htail k))
  have hmeasure : Q (⋃ k, bad k) ≤ ENNReal.ofReal (Fintype.card κ * (2 * Real.exp (-u))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q _)]
    exact ENNReal.ofReal_le_ofReal hbad
  apply LEANG3.Except.of_outer
  refine (measure_mono (t := ⋃ k, bad k) ?_).trans hmeasure
  intro row hrow
  push_neg at hrow
  obtain ⟨k, hk⟩ := hrow
  apply mem_iUnion.mpr
  refine ⟨k, ?_⟩
  change threshold k ≤ |∑ i : Fin n, X k i row|
  simpa [X, mean, threshold, Finset.sum_sub_distrib, nsmul_eq_mul] using hk.le

#print axioms mixed_oracle_mesh

end
end GW.LEANFULLA
