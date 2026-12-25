import GW.LEANFULLB.Statement
import GW.LEANFULLA.Rectangles

/-! Rectangle estimates for the two partner coordinates of the S8 window. -/

open MeasureTheory Set

namespace GW.LEANFULLB

open LEANMIX LEANG1
open LEANFULLA (RectangleCounts taggedCell cellLaw tailDensity mixed_marked_strip)
open LEANEMP2 (TaggedRectangle)

private def partnerRectangle (tag : Fin 3) {a b l r : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hl : l ∈ Icc 0 1) (hr : r ∈ Icc 0 1) : TaggedRectangle 3 where
  tag := tag
  a := a
  b := b
  c := l
  d := r
  ha := ha
  hb := hb
  hc := hl
  hd := hr
  region := Ioc a b ×ˢ Ioc l r
  measurable_region := measurableSet_Ioc.prod measurableSet_Ioc
  inner := prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self
  outer := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

/-- The rectangle event controls all middle-mark partner prefixes for a
fixed window. Either inspection may be the endpoint inside the window. -/
theorem mixed_partner_prefix_counts {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    [IsProbabilityMeasure (cellLaw μ)]
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hm₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ M)
    (hm₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ M) (hmJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} {row : Rows Cell n} (hrect : RectangleCounts μ row)
    {a b l r : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a ≤ b)
    (hl : l ∈ Icc 0 1) (hr : r ∈ Icc 0 1) :
    let P := (cellLaw μ).map taggedCell
    let u := 20 * Real.log ((n : ℝ) + 1)
    let A := 2 * Real.sqrt (n * ((3*M)*(b-a)) * u) + 5*u
    let L := {(1 : Fin 3)} ×ˢ (Ioc a b ×ˢ Ioc l r)
    let R := {(1 : Fin 3)} ×ˢ (Ioc l r ×ˢ Ioc a b)
    |(∑ i, L.indicator (fun _ => (1 : ℝ)) (taggedCell (row i))) - n * P.real L| ≤ A ∧
    |(∑ i, R.indicator (fun _ => (1 : ℝ)) (taggedCell (row i))) - n * P.real R| ≤ A := by
  dsimp only
  let P := (cellLaw μ).map taggedCell
  let u := 20 * Real.log ((n : ℝ) + 1)
  have hu : 0 ≤ u := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hbound := mixed_marked_strip μ hbase hM hm₀ hm₁ hmJ 1 hab
  have hcomparison (Q : TaggedRectangle 3) (hQ : P.real Q.event ≤ (3*M)*(b-a)) :
      |(∑ i, Q.event.indicator (fun _ => (1 : ℝ)) (taggedCell (row i))) - n * P.real Q.event| ≤
        2 * Real.sqrt (n * ((3*M)*(b-a)) * u) + 5*u := by
    exact (hrect Q).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg n)) hu)) (by norm_num)) _)
  refine ⟨hcomparison (partnerRectangle 1 ha hb hl hr) ?_,
    hcomparison (partnerRectangle 1 hl hr ha hb) ?_⟩
  · refine (measureReal_mono (prod_mono Subset.rfl (prod_mono Ioc_subset_Icc_self
      (subset_univ _))) : P.real ({(1 : Fin 3)} ×ˢ (Ioc a b ×ˢ Ioc l r)) ≤ _).trans hbound.1
  · refine (measureReal_mono (prod_mono Subset.rfl (prod_mono (subset_univ _)
      Ioc_subset_Icc_self)) : P.real ({(1 : Fin 3)} ×ˢ (Ioc l r ×ˢ Ioc a b)) ≤ _).trans hbound.2

#print axioms mixed_partner_prefix_counts

end GW.LEANFULLB
