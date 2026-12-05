import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Transfer of a weak limit through finite-mesh approximations using the
Lévy–Prokhorov metric already available on the pinned Mathlib. -/

open Filter Set MeasureTheory Metric
open scoped ENNReal Topology

namespace GW.LEANFCLT2

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- A coupling whose error exceeds δ on mass at most δ gives a
Lévy–Prokhorov distance at most δ. The exceptional event uses outer measure. -/
theorem levyProkhorovDist_le_of_coupling {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : Measurable X) (hY : Measurable Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : P {ω | δ < dist (X ω) (Y ω)} ≤ ENNReal.ofReal δ) :
    levyProkhorovDist (P.map X) (P.map Y) ≤ δ := by
  letI := isProbabilityMeasure_map hX.aemeasurable (μ := P)
  letI := isProbabilityMeasure_map hY.aemeasurable (μ := P)
  apply levyProkhorovDist_le_of_forall_le _ _ hδ
  intro ε B hε hB
  rw [Measure.map_apply hX hB, Measure.map_apply hY isOpen_thickening.measurableSet]
  have hsub : X ⁻¹' B ⊆ (Y ⁻¹' thickening ε B) ∪ {ω | δ < dist (X ω) (Y ω)} := by
    intro ω hω
    by_cases hbad : δ < dist (X ω) (Y ω)
    · exact Or.inr hbad
    · refine Or.inl (mem_thickening_iff.mpr ⟨X ω, hω, ?_⟩)
      rw [dist_comm]
      exact (le_of_not_gt hbad).trans_lt hε
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add_left (h.trans (ENNReal.ofReal_le_ofReal hε.le)) _))

/-- Convergence together for probability laws. At every tolerance one
may choose a different finite mesh. Its approximation must converge
weakly and approximate both the sample law eventually and the target law. -/
theorem tendsto_law_of_approximating_laws [TopologicalSpace.SeparableSpace E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h : ∀ ε > 0, ∃ (μ' : ℕ → ProbabilityMeasure E) (ν' : ProbabilityMeasure E),
      Tendsto μ' atTop (𝓝 ν') ∧
      (∀ᶠ n in atTop, levyProkhorovDist (μ n : Measure E) (μ' n : Measure E) ≤ ε) ∧
      levyProkhorovDist (ν' : Measure E) (ν : Measure E) ≤ ε) :
    Tendsto μ atTop (𝓝 ν) := by
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := E)
  have he : Tendsto (fun n ↦ e (μ n)) atTop (𝓝 (e ν)) := by
    rw [Metric.tendsto_nhds]
    intro a ha
    obtain ⟨μ', ν', hweak, hμ, hν⟩ := h (a / 4) (by positivity)
    have ht := Metric.tendsto_nhds.mp ((e.continuous.tendsto ν').comp hweak) (a / 4)
      (by positivity)
    filter_upwards [hμ, ht] with n hn ht
    have h₁ := dist_triangle (e (μ n)) (e (μ' n)) (e ν)
    have h₂ := dist_triangle (e (μ' n)) (e ν') (e ν)
    change dist (e (μ n)) (e (μ' n)) ≤ a / 4 at hn
    change dist (e ν') (e ν) ≤ a / 4 at hν
    change dist (e (μ' n)) (e ν') < a / 4 at ht
    linarith
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
    (e.symm.continuous.tendsto (e ν)).comp he

#print axioms levyProkhorovDist_le_of_coupling
#print axioms tendsto_law_of_approximating_laws

end GW.LEANFCLT2
