import GW.LEANK2.Cut
import GW.LEANINT8.Minimum
import GW.LEANINT8.Crossing

/-! The round K sampling interface for the compact-design Chernoff limit. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANINT8

open LEANG1 LEANG2 LEANG3 LEANI2 LEANINT2 LEANINT3 LEANINT7 LEANK2 LEANMIX

noncomputable section

/-- Estimate a single oriented slab against an oracle near-minimizer,
uniformly over fits and their minimizing cuts. -/
def SlabBudget (μ : Measure (Schedule 1)) (y : ℝ) : Prop :=
  ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ ξ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
      let x := LEANINT.testLevel y z n
      let raw F := sampleScore (observations w) F x y (radius n) R
      let W := Icc (-(R : ℝ)) R
      ∀ F ∈ fits w, ∀ cut ∈ W, (∀ s ∈ W, raw F cut ≤ raw F s) →
        ∃ t ∈ W, raw id t ≤ sInf (raw id '' W) + ξ ∧
          adverseExterior (observations w) F x y (radius n) R cut t ≤ ξ)

/-- A slab bound tested against exact oracle minimizers supplies the
comparator without an approximate selection assumption. -/
theorem slabBudget_of_exact_minimizers {μ : Measure (Schedule 1)} {y : ℝ}
    (h : ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ ξ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
        let x := LEANINT.testLevel y z n
        let raw F := sampleScore (observations w) F x y (radius n) R
        let W := Icc (-(R : ℝ)) R
        ∀ F ∈ fits w, ∀ cut ∈ W, (∀ s ∈ W, raw F cut ≤ raw F s) →
          ∀ t ∈ W, raw id t = sInf (raw id '' W) →
            adverseExterior (observations w) F x y (radius n) R cut t ≤ ξ)) :
    SlabBudget μ y := by
  intro z ε hε
  filter_upwards [h z ε hε] with R hR
  intro ξ hξ
  filter_upwards [hR ξ hξ] with n hn
  refine hn.mono le_rfl ?_
  intro w hw
  dsimp only at hw ⊢
  intro F hF cut hcut hmin
  obtain ⟨t, ht, heq⟩ := exists_score_minimizer (observations w) id
    (LEANINT.testLevel y z n) y (radius n) R ⟨cut, hcut⟩
  exact ⟨t, ht, heq.le.trans (le_add_of_nonneg_right hξ.le), hw F hF cut hcut hmin t ht heq⟩

/-- Keep the two sampling estimates separate, including the order of
window size, comparison tolerance and sample size. -/
theorem cut_budgets_of_crossings_and_slabs {μ : Measure (Schedule 1)} {y : ℝ}
    (hcross : ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε)
        (fun w => ∀ F ∈ fits w, F (y - radius n * R) ≤ LEANINT.testLevel y z n ∧
          LEANINT.testLevel y z n ≤ F (y + radius n * R)))
    (hslab : SlabBudget μ y) : FiniteRowCutBudgets μ y := by
  refine ⟨hcross, ?_⟩
  intro z ε hε
  filter_upwards [hslab z ε hε] with R hR
  intro ξ hξ
  filter_upwards [hR ξ hξ] with n hn
  apply cutComparison_except_of_adverseExterior _ hn
  unfold radius
  positivity

/-- Every measurable maximizing selection has the compact Chernoff limit
given the right-crossing and signed-slab estimates. -/
theorem compact_design_of_crossings_and_slabs
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀, t₀))
    (chooseFit : (n : ℕ) → Sample n → ℝ → ℝ)
    (hvalue : ∀ n, Measurable (fun s => chooseFit n s (cdf ν t₀))) :
    let y := cdf ν t₀
    let μ := compactScheduleLaw a b k (cdf ν)
    letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
    RightCrossings μ y →
    RightCrossings (μ.map LEANJ5B.reverseVisits) (1 - y) →
    SlabBudget μ y →
    (∀ n, ∀ᵐ s ∂sampleLaw μ id n, chooseFit n s ∈ fits s) →
    let scaled := fun (n : ℕ) s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (chooseFit n s y - y)
    let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨sampleLaw μ id n, sampleLaw_probability μ validCDF_id n⟩ :
        ProbabilityMeasure (Sample n))
          (measurable_const.mul ((hvalue n).sub measurable_const) :
            Measurable (scaled n)).aemeasurable) atTop
      (𝓝 (chernoffLaw.map (measurable_const.mul measurable_id :
        Measurable dilation).aemeasurable)) := by
  intro y μ hright hleft hslab
  letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
  exact compact_design_of_cut_comparison ht hf hpos ν hν k hk hkpos chooseFit hvalue
    (cut_budgets_of_crossings_and_slabs (weak_crossings_of_reflection μ hright hleft) hslab)

/-- The compact Chernoff limit for the measurable maximizing representative
under the round K crossing and signed-slab estimates. -/
theorem compact_representative_of_crossings_and_slabs
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀, t₀)) :
    let y := cdf ν t₀
    let μ := compactScheduleLaw a b k (cdf ν)
    letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
    RightCrossings μ y →
    RightCrossings (μ.map LEANJ5B.reverseVisits) (1 - y) →
    SlabBudget μ y →
    let hvalue (n : ℕ) : Measurable (fun s : Sample n => LEANH4.representative s y) :=
      LEANH4.measurable_representative.comp (measurable_id.prodMk measurable_const)
    let scaled := fun (n : ℕ) s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (LEANH4.representative s y - y)
    let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨sampleLaw μ id n, sampleLaw_probability μ validCDF_id n⟩ :
        ProbabilityMeasure (Sample n))
          (measurable_const.mul ((hvalue n).sub measurable_const) :
            Measurable (scaled n)).aemeasurable) atTop
      (𝓝 (chernoffLaw.map (measurable_const.mul measurable_id :
        Measurable dilation).aemeasurable)) := by
  intro y μ hright hleft hslab
  exact compact_design_of_crossings_and_slabs ht hf hpos ν hν k hk hkpos
    (fun _ => LEANH4.representative)
    (fun _ => LEANH4.measurable_representative.comp (measurable_id.prodMk measurable_const))
    hright hleft hslab (fun _ => Eventually.of_forall LEANH4.representative_mem_fits)

#print axioms slabBudget_of_exact_minimizers
#print axioms cut_budgets_of_crossings_and_slabs
#print axioms compact_design_of_crossings_and_slabs
#print axioms compact_representative_of_crossings_and_slabs

end
end GW.LEANINT8
