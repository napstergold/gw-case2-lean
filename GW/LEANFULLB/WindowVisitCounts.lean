import GW.LEANFULLB.PartnerRectangle

/-! The common rectangle event supplies the window visit counts for all marks. -/

open MeasureTheory Set

namespace GW.LEANFULLB

open LEANMIX LEANG1
open LEANFULLA (legalCells RectangleCounts cellLaw taggedCell tailDensity mixed_marked_strip)
open private partnerRectangle from GW.LEANFULLB.PartnerRectangle

/-- The number of recorded endpoints touching an interior window is
bounded by the strip mass and its Bernstein discrepancy. Repeating the
tail time in the two coordinates gives a valid upper bound. -/
theorem mixed_window_visit_counts {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    [IsProbabilityMeasure (cellLaw μ)]
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hm₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ M)
    (hm₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ M) (hmJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} {row : Rows Cell n} (hrow : ∀ i, row i ∈ legalCells) (hrect : RectangleCounts μ row)
    {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a ≤ b) :
    let W := Ioc a b
    let z := taggedCell ∘ row
    let p := (3*M)*(b-a)
    let u := 20*Real.log ((n : ℝ)+1)
    (∑ i, (W.indicator (fun _ => (1 : ℝ)) (z i).2.1 + W.indicator (fun _ => 1) (z i).2.2)) ≤
      6*(n*p + (2*Real.sqrt (n*p*u) + 5*u)) := by
  classical
  dsimp only
  let P := (cellLaw μ).map taggedCell
  let W := Ioc a b
  let z := taggedCell ∘ row
  let p := (3*M)*(b-a)
  let u := 20*Real.log ((n : ℝ)+1)
  let C := n*p + (2*Real.sqrt (n*p*u) + 5*u)
  have hu : 0 ≤ u := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let left (i : Fin 3) := partnerRectangle i ha hb hzero hone
  let right (i : Fin 3) := partnerRectangle i hzero hone ha hb
  have hbound (R : LEANEMP2.TaggedRectangle 3) (hR : P.real R.event ≤ p) :
      ∑ i, R.event.indicator (fun _ => (1 : ℝ)) (z i) ≤ C := by
    have hmass := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) n)
    have hrad := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmass hu)
    have hD := (le_abs_self _).trans (hrect R)
    change (∑ i, R.event.indicator (fun _ => (1 : ℝ)) (z i)) - n*P.real R.event ≤
      2*Real.sqrt (n*P.real R.event*u) + 5*u at hD
    dsimp only [C]
    linarith only [hD, hmass, hrad]
  have hleft (i : Fin 3) : ∑ j, (left i).event.indicator (fun _ => (1 : ℝ)) (z j) ≤ C := by
    apply hbound
    exact (measureReal_mono (prod_mono Subset.rfl (prod_mono Ioc_subset_Icc_self (subset_univ _))) :
      P.real ({i} ×ˢ (Ioc a b ×ˢ Ioc 0 1)) ≤ _).trans
      (mixed_marked_strip μ hbase hM hm₀ hm₁ hmJ i hab).1
  have hright (i : Fin 3) : ∑ j, (right i).event.indicator (fun _ => (1 : ℝ)) (z j) ≤ C := by
    apply hbound
    exact (measureReal_mono (prod_mono Subset.rfl (prod_mono (subset_univ _) Ioc_subset_Icc_self)) :
      P.real ({i} ×ˢ (Ioc 0 1 ×ˢ Ioc a b)) ≤ _).trans
      (mixed_marked_strip μ hbase hM hm₀ hm₁ hmJ i hab).2
  have hpair (c : Cell) (hc : c ∈ legalCells) :
      (taggedCell c).2.1 ∈ Ioc (0 : ℝ) 1 ∧ (taggedCell c).2.2 ∈ Ioc (0 : ℝ) 1 := by
    rcases c with t | q | t
    · exact ⟨Ioo_subset_Ioc_self hc, Ioo_subset_Ioc_self hc⟩
    · have hq : q ∈ orderedTriangle (0 : ℝ) 1 := hc
      exact ⟨Ioo_subset_Ioc_self hq.1, Ioo_subset_Ioc_self hq.2.1⟩
    · exact ⟨Ioo_subset_Ioc_self hc, Ioo_subset_Ioc_self hc⟩
  have hsplit (i : Fin n) :
      W.indicator (fun _ => (1 : ℝ)) (z i).2.1 + W.indicator (fun _ => 1) (z i).2.2 =
        (∑ j : Fin 3, (left j).event.indicator (fun _ => (1 : ℝ)) (z i)) +
        (∑ j : Fin 3, (right j).event.indicator (fun _ => (1 : ℝ)) (z i)) := by
    have hq : (z i).2.1 ∈ Ioc (0 : ℝ) 1 ∧ (z i).2.2 ∈ Ioc (0 : ℝ) 1 := hpair (row i) (hrow i)
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    generalize z i = v at hq ⊢
    obtain ⟨tag, p⟩ := v
    by_cases hfst : p.1 ∈ W <;> by_cases hsnd : p.2 ∈ W <;> fin_cases tag <;>
      simp [left, right, partnerRectangle, LEANEMP2.TaggedRectangle.event, Set.indicator, hq.1, hq.2,
        hfst, hsnd, W]
  change (∑ i, (W.indicator (fun _ => (1 : ℝ)) (z i).2.1 + W.indicator (fun _ => 1) (z i).2.2)) ≤ 6*C
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ (α := Fin n)),
    Finset.sum_comm (s := Finset.univ (α := Fin n))]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  linarith only [hleft 0, hleft 1, hleft 2, hright 0, hright 1, hright 2]

#print axioms mixed_window_visit_counts

end GW.LEANFULLB
