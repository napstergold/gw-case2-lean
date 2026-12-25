import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.UpperLower.Basic

/-! Rational lower half-lines control both kinds of upper tail for
two finite measures. The measures may have atoms at real cuts. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

private theorem rat_iUnion_Iic (x : ℝ) :
    (⋃ q : {q : ℚ // (q : ℝ) < x}, Iic ((q : ℚ) : ℝ)) = Iio x := by
  ext y
  constructor
  · intro hy
    obtain ⟨q, hq⟩ := mem_iUnion.1 hy
    exact lt_of_le_of_lt hq q.property
  · intro hy
    obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn (show y < x from hy)
    exact mem_iUnion.2 ⟨⟨q, hqx⟩, hyq.le⟩

private theorem rat_iInter_Iic (x : ℝ) :
    (⋂ q : {q : ℚ // x < (q : ℝ)}, Iic ((q : ℚ) : ℝ)) = Iic x := by
  ext y
  constructor
  · intro hy
    change y ≤ x
    apply le_of_not_gt
    intro hxy
    obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn (show x < y from hxy)
    exact hqy.not_le (mem_iInter.1 hy ⟨q, hxq⟩)
  · intro hy
    exact mem_iInter.2 fun q => (show y ≤ x from hy).trans q.property.le

private theorem rat_iUnion_Iic_univ :
    (⋃ q : ℚ, Iic (q : ℝ)) = univ := by
  ext y
  simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
  obtain ⟨q, hq⟩ := exists_rat_gt y
  exact ⟨q, hq.le⟩

private theorem lower_bound_lift (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ q : ℚ, μ.real (Iic (q : ℝ)) ≤ ν.real (Iic (q : ℝ)) + R) :
    μ.real univ ≤ ν.real univ + R ∧
      ∀ x : ℝ, μ.real (Iic x) ≤ ν.real (Iic x) + R ∧
        μ.real (Iio x) ≤ ν.real (Iio x) + R := by
  have hq (q : ℚ) : μ (Iic (q : ℝ)) ≤ ν (Iic (q : ℝ)) + ENNReal.ofReal R := by
    have H := ENNReal.ofReal_le_ofReal (h q)
    rw [ENNReal.ofReal_add measureReal_nonneg hR] at H
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using H
  have reduce {s : Set ℝ} (hs : μ s ≤ ν s + ENNReal.ofReal R) :
      μ.real s ≤ ν.real s + R := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hR] using
      ENNReal.toReal_le_add hs (measure_ne_top _ _) ENNReal.ofReal_ne_top
  constructor
  · apply reduce
    have hm : Monotone (fun q : ℚ => Iic (q : ℝ)) :=
      fun _ _ hle => Iic_subset_Iic.2 (Rat.cast_le.2 hle)
    rw [← rat_iUnion_Iic_univ, hm.measure_iUnion, hm.measure_iUnion, ENNReal.iSup_add]
    exact iSup_mono hq
  intro x
  constructor
  · apply reduce
    let J := {q : ℚ // x < (q : ℝ)}
    obtain ⟨q, hqx⟩ := exists_rat_gt x
    have hdir : Directed (· ⊇ ·) (fun q : J => Iic ((q : ℚ) : ℝ)) := by
      intro a b
      refine ⟨min a b, Iic_subset_Iic.2 (Rat.cast_le.2 ?_),
        Iic_subset_Iic.2 (Rat.cast_le.2 ?_)⟩
      · exact min_le_left a b
      · exact min_le_right a b
    have hm (η : Measure ℝ) [IsFiniteMeasure η] :
        η (Iic x) = ⨅ q : J, η (Iic ((q : ℚ) : ℝ)) := by
      rw [← rat_iInter_Iic x]
      exact Directed.measure_iInter (fun _ => measurableSet_Iic.nullMeasurableSet)
        hdir ⟨⟨q, hqx⟩, measure_ne_top _ _⟩
    rw [hm μ, hm ν, ENNReal.iInf_add]
    exact iInf_mono fun q => hq q
  · apply reduce
    let J := {q : ℚ // (q : ℝ) < x}
    obtain ⟨q, hqx⟩ := exists_rat_lt x
    letI : Nonempty J := ⟨⟨q, hqx⟩⟩
    have hdir : Directed (· ⊆ ·) (fun q : J => Iic ((q : ℚ) : ℝ)) := by
      intro a b
      refine ⟨max a b, Iic_subset_Iic.2 (Rat.cast_le.2 ?_),
        Iic_subset_Iic.2 (Rat.cast_le.2 ?_)⟩
      · exact le_max_left a b
      · exact le_max_right a b
    rw [← rat_iUnion_Iic x, hdir.measure_iUnion, hdir.measure_iUnion, ENNReal.iSup_add]
    exact iSup_mono fun q => hq q

theorem rational_halfline_discrepancy {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ q : ℚ, |μ.real (Iic (q : ℝ)) - ν.real (Iic (q : ℝ))| ≤ R) :
    |μ.real univ - ν.real univ| ≤ R ∧
      ∀ x : ℝ, |μ.real (Iic x) - ν.real (Iic x)| ≤ R ∧
        |μ.real (Iio x) - ν.real (Iio x)| ≤ R := by
  obtain ⟨h₀, h₁⟩ := lower_bound_lift μ ν hR fun q => by
    have := (abs_le.1 (h q)).2
    linarith
  obtain ⟨h₂, h₃⟩ := lower_bound_lift ν μ hR fun q => by
    have := (abs_le.1 (h q)).1
    linarith
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun x => ⟨?_, ?_⟩⟩
  · exact abs_le.2 ⟨by linarith only [(h₃ x).1], by linarith only [(h₁ x).1]⟩
  · exact abs_le.2 ⟨by linarith only [(h₃ x).2], by linarith only [(h₁ x).2]⟩

private theorem upperSet_form {s : Set ℝ} (hs : IsUpperSet s) :
    s = ∅ ∨ s = univ ∨ ∃ x : ℝ, s = Ioi x ∨ s = Ici x := by
  by_cases hempty : s = ∅
  · exact Or.inl hempty
  by_cases huniv : s = univ
  · exact Or.inr (Or.inl huniv)
  have hne : s.Nonempty := nonempty_iff_ne_empty.2 hempty
  have hout : ∃ a, a ∉ s := by
    by_contra! hall
    exact huniv (eq_univ_of_forall hall)
  obtain ⟨a, ha⟩ := hout
  have hb : BddBelow s := ⟨a, fun x hx => le_of_not_ge fun hax => ha (hs hax hx)⟩
  have hsub : Ioi (sInf s) ⊆ s := fun _ hx => by
    obtain ⟨z, hz, hzx⟩ := exists_lt_of_csInf_lt hne hx
    exact hs hzx.le hz
  have hsup : s ⊆ Ici (sInf s) := fun _ hx => csInf_le hb hx
  refine Or.inr (Or.inr ⟨sInf s, ?_⟩)
  by_cases hm : sInf s ∈ s
  · exact Or.inr (hsup.antisymm (fun _ hx => hs hx hm))
  · refine Or.inl (Subset.antisymm ?_ hsub)
    intro x hx
    change sInf s < x
    exact lt_of_le_of_ne (show sInf s ≤ x from hsup hx) fun heq => hm (heq.symm ▸ hx)

theorem upper_set_discrepancy {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ q : ℚ, |μ.real (Iic (q : ℝ)) - ν.real (Iic (q : ℝ))| ≤ R)
    {s : Set ℝ} (hs : IsUpperSet s) : |μ.real s - ν.real s| ≤ 2*R := by
  obtain ⟨h₀, h₁⟩ := rational_halfline_discrepancy hR h
  have compl_bound {t : Set ℝ} (ht : MeasurableSet t)
      (htR : |μ.real t - ν.real t| ≤ R) : |μ.real tᶜ - ν.real tᶜ| ≤ 2*R := by
    rw [measureReal_compl ht, measureReal_compl ht]
    calc
      |(μ.real univ - μ.real t) - (ν.real univ - ν.real t)| =
          |(μ.real univ - ν.real univ) - (μ.real t - ν.real t)| := by ring_nf
      _ ≤ |μ.real univ - ν.real univ| + |μ.real t - ν.real t| := abs_sub _ _
      _ ≤ 2*R := by linarith
  rcases upperSet_form hs with rfl | rfl | ⟨x, rfl | rfl⟩
  · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR
  · linarith
  · simpa only [compl_Iic] using compl_bound measurableSet_Iic (h₁ x).1
  · simpa only [compl_Iio] using compl_bound measurableSet_Iio (h₁ x).2

#print axioms rational_halfline_discrepancy
#print axioms upper_set_discrepancy

end GW.LEANFULLC
