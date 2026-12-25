import GW.LEANINT.Weak
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! A weak convergence criterion for finite-dimensional lower rectangles. -/

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace GW.LEANFULLA

private def cutBox {ι : Type*} (l u : ι → ℝ) (s : Finset ι) : Set (ι → ℝ) :=
  {v | (∀ j, v j ≤ u j) ∧ ∀ j ∈ s, l j < v j}

private theorem measurableSet_cutBox {ι : Type*} [Fintype ι]
    (l u : ι → ℝ) (s : Finset ι) : MeasurableSet (cutBox l u s) := by
  have he : cutBox l u s = (⋂ j, {v | v j ≤ u j}) ∩ ⋂ j ∈ s, {v | l j < v j} := by
    ext v
    simp only [cutBox, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [he]
  exact (MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const).inter
    (MeasurableSet.biInter s.countable_toSet fun j _ => measurableSet_lt measurable_const (measurable_pi_apply j))

private theorem tendsto_cutBox {ι : Type*} [Fintype ι]
    {μ : ProbabilityMeasure (ι → ℝ)} {μs : ℕ → ProbabilityMeasure (ι → ℝ)}
    (h : ∀ u : ι → ℝ, Tendsto (fun n => (μs n : Measure (ι → ℝ)).real {v | ∀ j, v j ≤ u j})
      atTop (𝓝 ((μ : Measure (ι → ℝ)).real {v | ∀ j, v j ≤ u j})))
    (l u : ι → ℝ) (s : Finset ι) :
    Tendsto (fun n => (μs n : Measure (ι → ℝ)).real (cutBox l u s))
      atTop (𝓝 ((μ : Measure (ι → ℝ)).real (cutBox l u s))) := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => simpa [cutBox] using h u
  | @insert i s hi ih =>
    let u' := update u i (min (u i) (l i))
    have hsub (v : ι → ℝ) (hv : ∀ j, v j ≤ u' j) (j : ι) : v j ≤ u j := by
      by_cases hji : j = i
      · subst j
        exact (by simpa [u'] using hv i : v i ≤ min (u i) (l i)).trans (min_le_left _ _)
      · simpa [u', update_of_ne hji] using hv j
    have hs : cutBox l u' s ⊆ cutBox l u s := fun v hv => ⟨hsub v hv.1, hv.2⟩
    have he : cutBox l u (insert i s) = cutBox l u s \ cutBox l u' s := by
      ext v
      constructor
      · rintro ⟨hv,hl⟩
        exact ⟨⟨hv, fun j hj => hl j (Finset.mem_insert_of_mem hj)⟩, fun hu =>
          (not_lt_of_ge ((show v i ≤ min (u i) (l i) by simpa [u'] using hu.1 i).trans
            (min_le_right _ _))) (hl i (Finset.mem_insert_self _ _))⟩
      · rintro ⟨⟨hv,hl⟩,hu⟩
        refine ⟨hv, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with heq | hj
        · subst j
          apply lt_of_not_ge
          intro hi
          apply hu
          refine ⟨fun j => ?_, hl⟩
          by_cases hji : j = i
          · subst j
            simpa [u'] using le_min (hv i) hi
          · simpa [u', update_of_ne hji] using hv j
        · exact hl j hj
    simpa only [he, measureReal_diff hs (measurableSet_cutBox l u' s) (measure_ne_top _ _)]
      using (ih u).sub (ih u')

private def halfOpenBox {ι : Type*} (p : (ι → ℝ) × (ι → ℝ)) : Set (ι → ℝ) :=
  univ.pi fun j => Ioc (p.1 j) (p.2 j)

private theorem measurableSet_halfOpenBox {ι : Type*} [Fintype ι]
    (p : (ι → ℝ) × (ι → ℝ)) : MeasurableSet (halfOpenBox p) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private theorem halfOpenBox_inter {ι : Type*} (p q : (ι → ℝ) × (ι → ℝ)) :
    halfOpenBox p ∩ halfOpenBox q =
      halfOpenBox (fun j => max (p.1 j) (q.1 j), fun j => min (p.2 j) (q.2 j)) := by
  ext v
  simp only [halfOpenBox, mem_inter_iff, Set.mem_pi, mem_univ, true_implies, mem_Ioc, max_lt_iff, le_min_iff]
  aesop

private theorem tendsto_box_unions {ι K : Type*} [Fintype ι]
    {μ : ProbabilityMeasure (ι → ℝ)} {μs : ℕ → ProbabilityMeasure (ι → ℝ)}
    (h : ∀ u : ι → ℝ, Tendsto (fun n => (μs n : Measure (ι → ℝ)).real {v | ∀ j, v j ≤ u j})
      atTop (𝓝 ((μ : Measure (ι → ℝ)).real {v | ∀ j, v j ≤ u j})))
    (p : K → (ι → ℝ) × (ι → ℝ)) (s : Finset K) :
    Tendsto (fun n => (μs n : Measure (ι → ℝ)).real (⋃ k ∈ s, halfOpenBox (p k)))
      atTop (𝓝 ((μ : Measure (ι → ℝ)).real (⋃ k ∈ s, halfOpenBox (p k)))) := by
  classical
  have box (a b : ι → ℝ) : Tendsto (fun n => (μs n : Measure (ι → ℝ)).real (halfOpenBox (a,b)))
      atTop (𝓝 ((μ : Measure (ι → ℝ)).real (halfOpenBox (a,b)))) := by
    rw [show halfOpenBox (a,b) = cutBox a b Finset.univ by
      ext v; simp only [halfOpenBox, cutBox, Set.mem_pi, mem_univ, true_implies, mem_Ioc,
        mem_setOf_eq, Finset.mem_univ]
      exact ⟨fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩,
        fun h j => ⟨h.2 j, h.1 j⟩⟩]
    exact tendsto_cutBox h a b _
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert k s hk ih =>
    let U := halfOpenBox (p k)
    let V := ⋃ l ∈ s, halfOpenBox (p l)
    have hm : MeasurableSet V := MeasurableSet.biUnion s.countable_toSet
      (fun _ _ => measurableSet_halfOpenBox _)
    let q (l : K) : (ι → ℝ) × (ι → ℝ) :=
      (fun j => max ((p k).1 j) ((p l).1 j), fun j => min ((p k).2 j) ((p l).2 j))
    have he : U ∩ V = ⋃ l ∈ s, halfOpenBox (q l) := by
      simp only [V, inter_iUnion, U, halfOpenBox_inter, q]
    have hmass (m : Measure (ι → ℝ)) [IsFiniteMeasure m] :
        m.real (U ∪ V) = m.real U + m.real V - m.real (U ∩ V) :=
      eq_sub_of_add_eq (measureReal_union_add_inter hm)
    simp only [Finset.set_biUnion_insert]
    change Tendsto (fun n => (μs n : Measure (ι → ℝ)).real (U ∪ V)) atTop
      (𝓝 ((μ : Measure (ι → ℝ)).real (U ∪ V)))
    simpa only [hmass, he] using ((box (p k).1 (p k).2).add (ih p)).sub (ih q)

set_option maxHeartbeats 500000 in
/-- Convergence of all lower rectangle probabilities implies weak
convergence on a finite product of real lines. -/
theorem tendsto_of_lower_rectangles {ι : Type*} [Fintype ι]
    {μ : ProbabilityMeasure (ι → ℝ)} {μs : ℕ → ProbabilityMeasure (ι → ℝ)}
    (h : ∀ u : ι → ℝ, Tendsto (fun n => (μs n : Measure (ι → ℝ)).real {v | ∀ j, v j ≤ u j})
      atTop (𝓝 ((μ : Measure (ι → ℝ)).real {v | ∀ j, v j ≤ u j}))) :
    Tendsto μs atTop (𝓝 μ) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  let K := {p : (ι → ℚ) × (ι → ℚ) // halfOpenBox (fun j => (p.1 j : ℝ), fun j => (p.2 j : ℝ)) ⊆ G}
  let p (k : K) : (ι → ℝ) × (ι → ℝ) := (fun j => (k.val.1 j : ℝ), fun j => (k.val.2 j : ℝ))
  let W (s : Finset K) := ⋃ k ∈ s, halfOpenBox (p k)
  have hW (s : Finset K) : W s ⊆ G := by
    intro x hx
    obtain ⟨k, _, hk⟩ := mem_iUnion₂.mp hx
    exact k.property hk
  have hcover : (⋃ s, W s) = G := by
    apply Subset.antisymm (iUnion_subset hW)
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG x hx
    have hl (j : ι) : x j - r < x j := by linarith
    have hu (j : ι) : x j < x j + r := by linarith
    choose a ha₁ ha₂ using fun j => exists_rat_btwn (hl j)
    choose b hb₁ hb₂ using fun j => exists_rat_btwn (hu j)
    let q : K := ⟨(a,b), by
      intro v hv
      apply hball
      rw [ball_pi _ hr]
      intro j _
      have hvj := hv j (mem_univ j)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hvj.1,ha₁ j], by linarith [hvj.2,hb₂ j]⟩⟩
    exact mem_iUnion.mpr ⟨{q}, mem_iUnion₂.mpr ⟨q, Finset.mem_singleton_self q,
      fun j _ => ⟨ha₂ j, (hb₁ j).le⟩⟩⟩
  have hmono : Monotone W := by
    intro s t hst x hx
    obtain ⟨k, hk, hmem⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k, hst hk,hmem⟩
  have happrox : Tendsto (fun s => (μ : Measure (ι → ℝ)) (W s)) atTop (𝓝 ((μ : Measure (ι → ℝ)) G)) := by
    rw [← hcover]
    exact tendsto_measure_iUnion_atTop hmono
  have hle : (μ : Measure (ι → ℝ)) G ≤ atTop.liminf (fun n => (μs n : Measure (ι → ℝ)) G) := by
    apply le_of_tendsto' happrox
    intro s
    have hs := (ENNReal.continuous_ofReal.tendsto ((μ : Measure (ι → ℝ)).real (W s))).comp
      (tendsto_box_unions h p s)
    have hs' : Tendsto (fun n => (μs n : Measure (ι → ℝ)) (W s)) atTop
        (𝓝 ((μ : Measure (ι → ℝ)) (W s))) := by
      simpa [Function.comp_def, Measure.real, ENNReal.ofReal_toReal, measure_ne_top] using hs
    rw [← hs'.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => measure_mono (μ := (μs n : Measure (ι → ℝ))) (hW s))
  have hcoe : ((atTop.liminf (fun n => μs n G) : ℝ≥0) : ℝ≥0∞) =
      atTop.liminf (fun n => ((μs n G : ℝ≥0) : ℝ≥0∞)) := by
    refine Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono (μs · G) ?_ ?_ ?_
    · exact ENNReal.continuous_coe.continuousAt
    · exact IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  apply ENNReal.coe_le_coe.mp
  simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hcoe] using hle

#print axioms tendsto_of_lower_rectangles

end GW.LEANFULLA
