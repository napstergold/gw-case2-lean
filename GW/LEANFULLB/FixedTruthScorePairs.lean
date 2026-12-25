import GW.LEANFULLB.FixedTruthAnticoncentration
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Constructions.Pi

/-! Two copies of each score let us apply the finite subset estimate
while preserving the original product law. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFULLB

noncomputable section

/-- Any deterministic choice of one copy in each coordinate has the
original score law. -/
theorem fixed_truth_paired_score_selection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (s : Finset ι) :
    MeasurePreserving
      (fun z : ι → ℝ × ℝ => fun i => if i ∈ s then (z i).1 else (z i).2)
      (Measure.pi (fun i => (P i).prod (P i))) (Measure.pi P) := by
  refine measurePreserving_pi _ _ (f := fun i (x : ℝ × ℝ) => if i ∈ s then x.1 else x.2) ?_
  intro i
  by_cases hi : i ∈ s
  · simpa only [hi, if_true] using
      (show MeasurePreserving Prod.fst ((P i).prod (P i)) (P i) from
        ⟨measurable_fst, by simp⟩)
  · simpa only [hi, if_false] using
      (show MeasurePreserving Prod.snd ((P i).prod (P i)) (P i) from
        ⟨measurable_snd, by simp⟩)

/-- Averaging all fair subset choices on the space of paired scores
recovers the original product-law event probability, multiplied by
the number of choices. -/
theorem fixed_truth_paired_choice_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    {E : Set (ι → ℝ)} (hE : MeasurableSet E) :
    (∫⁻ z, ∑ s : Finset ι, E.indicator (fun _ => (1 : ℝ≥0∞))
      (fun i => if i ∈ s then (z i).1 else (z i).2)
      ∂Measure.pi (fun i => (P i).prod (P i))) =
      (2 ^ Fintype.card ι : ℝ≥0∞) * (Measure.pi P) E := by
  let Q := Measure.pi (fun i => (P i).prod (P i))
  let F (s : Finset ι) (z : ι → ℝ × ℝ) (i : ι) :=
    if i ∈ s then (z i).1 else (z i).2
  let f := E.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hE
  have hF (s : Finset ι) : MeasurePreserving (F s) Q (Measure.pi P) :=
    fixed_truth_paired_score_selection P s
  change (∫⁻ z, ∑ s : Finset ι, f (F s z) ∂Q) = _
  rw [lintegral_finset_sum Finset.univ (f := fun s z => f (F s z))
    (fun s _ => hf.comp (hF s).measurable)]
  calc
    _ = ∑ _s : Finset ι, (Measure.pi P) E := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← lintegral_map hf (hF s).measurable, (hF s).map_eq]
      simp [f, lintegral_indicator_const hE]
    _ = _ := by simp [Fintype.card_finset, nsmul_eq_mul]

/-- Both separated sign probabilities yield a positive lower bound for
the event that the first copy lies at least two above the second. -/
theorem fixed_truth_paired_score_gap (P : Measure ℝ) [IsProbabilityMeasure P]
    {π : ℝ≥0∞} (hplus : π ≤ P (Ici 1)) (hminus : π ≤ P (Iic (-1))) :
    π^2 ≤ P.prod P {z : ℝ × ℝ | 2 ≤ z.1-z.2} := by
  calc
    π^2 ≤ P (Ici 1) * P (Iic (-1)) := by simpa [pow_two] using mul_le_mul' hplus hminus
    _ = P.prod P (Ici 1 ×ˢ Iic (-1)) := (Measure.prod_prod _ _).symm
    _ ≤ _ := measure_mono fun z hz => by
      change (1 : ℝ) ≤ z.1 ∧ z.2 ≤ -1 at hz
      exact show 2 ≤ z.1-z.2 by linarith [hz.1, hz.2]

/-- When all pairs in a section are separated, uniform subset choice
has the claimed closed-interval probability bound. An arbitrary
offset accounts for fixed choices outside the section. -/
theorem fixed_truth_paired_section_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    (z : ι → ℝ × ℝ) (hz : ∀ i, 1 < (z i).1-(z i).2)
    (a b d : ℝ) (hd : 0 ≤ d) :
    (uniformOn (univ : Set (Finset ι))).real
        {s : Finset ι | b + ∑ i, (if i ∈ s then (z i).1 else (z i).2) ∈ Icc a (a+d)}
      ≤ (d+1) / Real.sqrt ((Fintype.card ι : ℝ)+1) := by
  classical
  have hscore (s : Finset ι) :
      b + ∑ i, (if i ∈ s then (z i).1 else (z i).2) =
        (b + ∑ i, (z i).2) + ∑ i ∈ s, ((z i).1-(z i).2) := by
    have hrow (i : ι) :
        (if i ∈ s then (z i).1 else (z i).2) =
          (z i).2 + (if i ∈ s then (z i).1-(z i).2 else 0) := by
      split_ifs <;> ring
    simp only [hrow, Finset.sum_add_distrib]
    rw [add_assoc, ← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun i => i ∈ s) = s := by
      ext i
      simp
    rw [hfilter]
  simp only [hscore]
  let E : Finset (Finset ι) := Finset.univ.filter
    (fun s => (b + ∑ i, (z i).2) + ∑ i ∈ s, ((z i).1-(z i).2) ∈ Icc a (a+d))
  have hE : (E : Set (Finset ι)) =
      {s : Finset ι | b + (∑ i, (z i).2) + ∑ i ∈ s, ((z i).1-(z i).2) ∈ Icc a (a+d)} := by
    ext s
    simp [E]
  rw [← hE, Measure.real, uniformOn_univ, Measure.count_apply_finset, Fintype.card_finset,
    ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
  exact fixed_truth_interval_subset_fraction (fun i => (z i).1-(z i).2)
    hz a (b+∑ i, (z i).2) d hd

end

end GW.LEANFULLB
