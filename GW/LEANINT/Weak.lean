import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-! The real-line CDF criterion in Mathlib's weak topology. -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace GW.LEANINT

private theorem measureReal_union_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (U V : Set ℝ) (hV : MeasurableSet V) :
    μ.real (U ∪ V) = μ.real U + μ.real V - μ.real (U ∩ V) :=
  eq_sub_of_add_eq (measureReal_union_add_inter hV)

/-- Convergence on all closed lower half-lines implies weak convergence.
Finite unions of rational half-open intervals approximate each open set
from within. The limit need not be atomless when convergence is given at
every threshold. -/
theorem tendsto_of_cdf {μ : ProbabilityMeasure ℝ} {μs : ℕ → ProbabilityMeasure ℝ}
    (h : ∀ z, Tendsto (fun n => (μs n : Measure ℝ).real (Iic z)) atTop
      (𝓝 ((μ : Measure ℝ).real (Iic z)))) :
    Tendsto μs atTop (𝓝 μ) := by
  classical
  have interval (a b : ℝ) : Tendsto (fun n => (μs n : Measure ℝ).real (Ioc a b))
      atTop (𝓝 ((μ : Measure ℝ).real (Ioc a b))) := by
    by_cases hab : a ≤ b
    · have heq : Ioc a b = Iic b \ Iic a := by ext x; simp [and_comm]
      simpa only [heq, measureReal_diff (Iic_subset_Iic.mpr hab) measurableSet_Iic
        (measure_ne_top _ _)] using
        (h b).sub (h a)
    · simp [Ioc_eq_empty_of_le (le_of_not_ge hab)]
  have unions (f : ℚ × ℚ → ℝ × ℝ) (s : Finset (ℚ × ℚ)) :
      Tendsto (fun n => (μs n : Measure ℝ).real (⋃ p ∈ s, Ioc (f p).1 (f p).2))
        atTop (𝓝 ((μ : Measure ℝ).real (⋃ p ∈ s, Ioc (f p).1 (f p).2))) := by
    induction s using Finset.induction_on generalizing f with
    | empty => simp
    | @insert p s hp ih =>
      let U := Ioc (f p).1 (f p).2
      let V := ⋃ q ∈ s, Ioc (f q).1 (f q).2
      have hV : MeasurableSet V := MeasurableSet.biUnion s.countable_toSet
        (fun _ _ => measurableSet_Ioc)
      have hUV : U ∩ V =
          ⋃ q ∈ s, Ioc (max (f p).1 (f q).1) (min (f p).2 (f q).2) := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_iUnion, max_lt_iff, le_min_iff, U, V]
        aesop
      simp only [Finset.set_biUnion_insert]
      change Tendsto (fun n => (μs n : Measure ℝ).real (U ∪ V)) atTop
        (𝓝 ((μ : Measure ℝ).real (U ∪ V)))
      simpa only [measureReal_union_eq _ U V hV, hUV] using
        ((interval (f p).1 (f p).2).add (ih f)).sub
          (ih (fun q => (max (f p).1 (f q).1, min (f p).2 (f q).2)))
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  let f : ℚ × ℚ → ℝ × ℝ := fun p =>
    if Ioc (p.1 : ℝ) (p.2 : ℝ) ⊆ G then (p.1, p.2) else (0, 0)
  let W : Finset (ℚ × ℚ) → Set ℝ := fun s => ⋃ p ∈ s, Ioc (f p).1 (f p).2
  have hW (s : Finset (ℚ × ℚ)) : W s ⊆ G := by
    intro x hx
    simp only [W, mem_iUnion] at hx
    obtain ⟨p, _, hx⟩ := hx
    by_cases hp : Ioc (p.1 : ℝ) (p.2 : ℝ) ⊆ G
    · exact hp (by simpa [f, hp] using hx)
    · simp [f, hp] at hx
  have cover : (⋃ s, W s) = G := by
    apply Subset.antisymm (iUnion_subset hW)
    intro x hx
    obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hG.mem_nhds hx)
    obtain ⟨p, hp₁, hp₂⟩ := exists_rat_btwn hax
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hxb
    have hpq : Ioc (p : ℝ) (q : ℝ) ⊆ G :=
      fun _ ht => hab ⟨hp₁.trans ht.1, ht.2.trans_lt hq₂⟩
    exact mem_iUnion.mpr ⟨{(p,q)}, by simpa [W, f, hpq] using
      (show x ∈ Ioc (p : ℝ) (q : ℝ) from ⟨hp₂, hq₁.le⟩)⟩
  have monoW : Monotone W := by
    intro s t hst x hx
    simp only [W, mem_iUnion] at hx ⊢
    obtain ⟨p, hp, hx⟩ := hx
    exact ⟨p, hst hp, hx⟩
  have approx : Tendsto (fun s => (μ : Measure ℝ) (W s)) atTop (𝓝 ((μ : Measure ℝ) G)) := by
    rw [← cover]
    exact tendsto_measure_iUnion_atTop monoW
  have hle : (μ : Measure ℝ) G ≤
      atTop.liminf (fun n => (μs n : Measure ℝ) G) := by
    apply le_of_tendsto' approx
    intro s
    have hs := ENNReal.continuous_ofReal.tendsto ((μ : Measure ℝ).real (W s)) |>.comp (unions f s)
    have hs' : Tendsto (fun n => (μs n : Measure ℝ) (W s)) atTop
        (𝓝 ((μ : Measure ℝ) (W s))) := by
      simpa [Function.comp_def, Measure.real, ENNReal.ofReal_toReal, measure_ne_top] using hs
    rw [← hs'.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => measure_mono (μ := (μs n : Measure ℝ)) (hW s))
  have hcoe : ((atTop.liminf (fun n => μs n G) : ℝ≥0) : ℝ≥0∞) =
      atTop.liminf (fun n => ((μs n G : ℝ≥0) : ℝ≥0∞)) := by
    refine Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono
      (μs · G) ?_ ?_ ?_
    · exact ENNReal.continuous_coe.continuousAt
    · exact IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  apply ENNReal.coe_le_coe.mp
  simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hcoe] using hle

#print axioms tendsto_of_cdf

end GW.LEANINT
