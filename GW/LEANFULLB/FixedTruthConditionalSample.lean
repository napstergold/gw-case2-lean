import GW.LEANFULLB.FixedTruthConditionalScore
import GW.BT3L_GAUSS.Gaussian
import Mathlib.Probability.Integration

/-! Independence of the truncated score coordinates after conditioning
on the complete row-wise record. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

namespace GW.LEANFULLB

noncomputable section

private def coordinateBoxes (ι X : Type*) [MeasurableSpace X] : Set (Set (ι → X)) :=
  (pi univ) '' pi univ (fun _ : ι => {s : Set X | MeasurableSet s})

private theorem coordinateBoxes_spanning (ι X : Type*) [Finite ι] [MeasurableSpace X] :
    IsCountablySpanning (coordinateBoxes ι X) :=
  IsCountablySpanning.pi (fun _ => isCountablySpanning_measurableSet)

private def rowProductKernel {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ] :
    Kernel (ι → X) (ι → Y) where
  toFun x := Measure.pi (fun i => κ (x i))
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (S := coordinateBoxes ι Y) generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ (fun i _ =>
      (κ.measurable_coe (hs i (mem_univ i))).comp (measurable_pi_apply i))

private instance rowProductKernel_markov {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsMarkovKernel (rowProductKernel (ι := ι) κ) where
  isProbabilityMeasure x := (inferInstance : IsProbabilityMeasure (Measure.pi (fun i => κ (x i))))

private theorem rowProductKernel_setLIntegral {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Y] (P : Measure X) [IsProbabilityMeasure P]
    (κ : Kernel X Y) [IsMarkovKernel κ] (s : ι → Set X) (t : ι → Set Y)
    (hs : ∀ i, MeasurableSet (s i)) (ht : ∀ i, MeasurableSet (t i)) :
    ∫⁻ x in pi univ s, rowProductKernel κ x (pi univ t) ∂Measure.pi (fun _ : ι => P) =
      ∏ i, ∫⁻ x in s i, κ x (t i) ∂P := by
  classical
  let g (i : ι) := (s i).indicator (fun x => κ x (t i))
  have hg (i : ι) : Measurable (g i) := (κ.measurable_coe (ht i)).indicator (hs i)
  have hsplit : (pi univ s).indicator (fun x => rowProductKernel κ x (pi univ t)) =
      fun x => ∏ i, g i (x i) := by
    funext x
    by_cases hx : x ∈ pi univ s
    · rw [indicator_of_mem hx]
      change Measure.pi (fun i => κ (x i)) (pi univ t) = _
      rw [Measure.pi_pi]
      exact Finset.prod_congr rfl (fun i _ =>
        (indicator_of_mem (hx i (mem_univ i)) (fun a => κ a (t i))).symm)
    · rw [indicator_of_not_mem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [mem_pi, not_forall] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_not_mem hi _)).symm
  have hi := (GW.BT3L_GAUSS.iIndepFun_eval_pi (fun _ : ι => P)).comp (g := g) hg
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs), hsplit]
  calc
    _ = ∏ i, ∫⁻ x : ι → X, g i (x i) ∂Measure.pi (fun _ : ι => P) :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i (x : ι → X) => g i (x i)) hi
        (fun i => (hg i).comp (measurable_pi_apply i))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← lintegral_map (hg i) (measurable_pi_apply i), GW.BT3L_GAUSS.map_eval_pi]
      exact lintegral_indicator (hs i) (fun a => κ a (t i))

private theorem rowProductKernel_disintegrates {ι Ω X Y : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → X} {g : Ω → Y}
    (hf : Measurable f) (hg : Measurable g) (κ : Kernel X Y) [IsMarkovKernel κ]
    (hκ : P.map f ⊗ₘ κ = P.map (fun a => (f a, g a))) :
    let sample := Measure.pi (fun _ : ι => P)
    (sample.map (fun row i => f (row i))) ⊗ₘ rowProductKernel κ =
      sample.map (fun row => ((fun i => f (row i)), (fun i => g (row i)))) := by
  classical
  let sample := Measure.pi (fun _ : ι => P)
  have hmF : Measurable (fun row : ι → Ω => fun i => f (row i)) :=
    measurable_pi_iff.mpr (fun i => hf.comp (measurable_pi_apply i))
  have hmG : Measurable (fun row : ι → Ω => fun i => g (row i)) :=
    measurable_pi_iff.mpr (fun i => hg.comp (measurable_pi_apply i))
  letI : IsProbabilityMeasure (P.map f) := isProbabilityMeasure_map hf.aemeasurable
  have hmap : sample.map (fun row i => f (row i)) = Measure.pi (fun _ : ι => P.map f) :=
    (measurePreserving_pi (fun _ : ι => P) (fun _ => P.map f) (fun _ => ⟨hf, rfl⟩)).map_eq
  dsimp only
  change sample.map (fun row i => f (row i)) ⊗ₘ _ = _
  rw [hmap]
  refine ext_of_generate_finite (image2 (· ×ˢ ·) (coordinateBoxes ι X) (coordinateBoxes ι Y))
    (generateFrom_eq_prod generateFrom_pi generateFrom_pi
      (coordinateBoxes_spanning ι X) (coordinateBoxes_spanning ι Y)).symm
    (isPiSystem_pi.prod isPiSystem_pi) ?_ ?_
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    have hs' (i : ι) : MeasurableSet (s i) := hs i (mem_univ i)
    have ht' (i : ι) : MeasurableSet (t i) := ht i (mem_univ i)
    rw [Measure.compProd_apply_prod (MeasurableSet.univ_pi hs') (MeasurableSet.univ_pi ht'),
      rowProductKernel_setLIntegral _ κ s t hs' ht', Measure.map_apply (hmF.prodMk hmG)
        ((MeasurableSet.univ_pi hs').prod (MeasurableSet.univ_pi ht'))]
    have hpre : (fun row : ι → Ω => ((fun i => f (row i)), (fun i => g (row i)))) ⁻¹'
        (pi univ s ×ˢ pi univ t) = pi univ (fun i => (fun a => (f a, g a)) ⁻¹' (s i ×ˢ t i)) := by
      ext row
      simp [mem_pi, forall_and]
    rw [hpre, Measure.pi_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Measure.compProd_apply_prod (hs' i) (ht' i), hκ,
      Measure.map_apply (hf.prodMk hg) ((hs' i).prod (ht' i))]
  · rw [Measure.compProd_apply_univ, measure_univ,
      Measure.map_apply (hmF.prodMk hmG) MeasurableSet.univ, preimage_univ, measure_univ]

open LEANMIX (Cell Design)
open LEANFULLA (cellLaw)

def fixedTruthSampleScoreKernel (μ : Design) [IsProbabilityMeasure (cellLaw μ)] (n : ℕ)
    (W : Set ℝ) (D : ℝ) : Kernel (Rows (ℝ ⊕ Unit) n) (Rows ℝ n) :=
  rowProductKernel (fixedTruthScoreKernel μ W D)

instance fixedTruthSampleScoreKernel_markov (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) (W : Set ℝ) (D : ℝ) : IsMarkovKernel (fixedTruthSampleScoreKernel μ n W D) := by
  unfold fixedTruthSampleScoreKernel
  infer_instance

/-- Given the complete record, the conditional score coordinates have
the product of the one-record kernels as their law. -/
theorem fixed_truth_sample_score_kernel_disintegrates {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {W : Set ℝ} (hW : MeasurableSet W)
    (n : ℕ) (D : ℝ) :
    letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
      rw [LEANFULLA.cellLaw, LEANFULLA.withDensity_eq_occupied,
        LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
    (mixedSamples μ n).map (fun row i => fixedTruthRecord W (row i)) ⊗ₘ
      fixedTruthSampleScoreKernel μ n W D = (mixedSamples μ n).map (fun row =>
        ((fun i => fixedTruthRecord W (row i)), (fun i => fixedTruthRecordedScore W D (row i)))) := by
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [LEANFULLA.cellLaw, LEANFULLA.withDensity_eq_occupied,
      LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
  have hsample : mixedSamples μ n = Measure.pi (fun _ : Fin n => cellLaw μ) := by
    unfold mixedSamples cellLaw
    simp only [LEANFULLA.withDensity_eq_occupied]
  rw [hsample]
  exact rowProductKernel_disintegrates (cellLaw μ) (measurable_fixedTruthRecord hW)
    (measurable_fixedTruthRecordedScore hW D) (fixedTruthScoreKernel μ W D)
    (fixed_truth_score_kernel_disintegrates μ hW D)

theorem fixed_truth_conditional_scores_independent (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) (W : Set ℝ) (D : ℝ) (record : Rows (ℝ ⊕ Unit) n) :
    iIndepFun (fun i (score : Rows ℝ n) => score i) (fixedTruthSampleScoreKernel μ n W D record) :=
  GW.BT3L_GAUSS.iIndepFun_eval_pi (fun i : Fin n => fixedTruthScoreKernel μ W D (record i))

theorem fixed_truth_conditional_score_marginal (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) (W : Set ℝ) (D : ℝ) (record : Rows (ℝ ⊕ Unit) n) (i : Fin n) :
    (fixedTruthSampleScoreKernel μ n W D record).map (fun score => score i) =
      fixedTruthScoreKernel μ W D (record i) :=
  GW.BT3L_GAUSS.map_eval_pi (fun j : Fin n => fixedTruthScoreKernel μ W D (record j)) i

#print axioms fixed_truth_sample_score_kernel_disintegrates
#print axioms fixed_truth_conditional_scores_independent
#print axioms fixed_truth_conditional_score_marginal

end
end GW.LEANFULLB
