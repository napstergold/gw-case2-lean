import GW.LEANFULLC.CombPopulationLink

/-! The population test in (S10.5) before smoothing. Open return bands
give the same integrals and avoid assigning two values at band boundaries. -/

open MeasureTheory Set

namespace GW.LEANFULLC

noncomputable section

private def openRectangleBand (i : Fin 3) : Set ℝ :=
  Ioo ((68 : ℝ)/100 + (i : ℕ)/50) ((70 : ℝ)/100 + (i : ℕ)/50)

private def openProfileRegion (D : CombDesign) (i : Fin 3) : Set ℝ :=
  D.profileRegion i ∩ Ioo (3/4 : ℝ) (87/100)

private theorem rectangle_open_ae (i : Fin 3) :
    ∀ᵐ u ∂combRectangleLink i, u ∈ openRectangleBand i := by
  apply Measure.ae_smul_measure _ _
  unfold returnBand openRectangleBand
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

private theorem profile_open_ae {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∀ᵐ u ∂D.profileLink i, u ∈ openProfileRegion D i := by
  obtain ⟨hm,hs⟩ := comb_profile_region h i
  have hband : ∀ᵐ u ∂(volume : Measure ℝ).restrict (D.profileRegion i),
      u ∈ Ioo (3/4:ℝ) (87/100) := by
    apply (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo (3/4:ℝ) (87/100))
      measurableSet_Ioo).filter_mono
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_mono (Measure.restrict_mono hs le_rfl)
  exact Measure.ae_smul_measure ((ae_restrict_mem (μ := (volume : Measure ℝ)) hm).and hband) _

private theorem core_separate {i j : Fin 3} (hij : i ≠ j) {x : ℝ} (hx : x ∈ core i) :
    x ∉ core j := by
  intro hy
  fin_cases i <;> fin_cases j <;> norm_num [core,coreStart] at hij hx hy <;> linarith

private theorem rectangle_separate {i j : Fin 3} (hij : i ≠ j) {u : ℝ}
    (hu : u ∈ openRectangleBand i) : u ∉ openRectangleBand j := by
  intro hv
  fin_cases i <;> fin_cases j <;> norm_num [openRectangleBand] at hij hu hv <;> linarith

private theorem profile_separate {D : CombDesign} (h : D.allowed) {i j : Fin 3}
    (hij : i ≠ j) {u : ℝ} (hu : u ∈ openProfileRegion D i) : u ∉ openProfileRegion D j := by
  intro hv
  have hu' := hu.1
  have hv' := hv.1
  have hdis := Set.disjoint_left.mp (comb_return_sets_disjoint h)
  fin_cases i <;> fin_cases j <;> norm_num [CombDesign.profileRegion] at hij hu' hv'
  all_goals first
    | exact hu'.2.1 hv'
    | exact hu'.2.2 hv'
    | exact hv'.2.1 hu'
    | exact hv'.2.2 hu'
    | exact hdis hu' hv'
    | exact hdis hv' hu'

private theorem rectangle_open_range {i : Fin 3} {x : ℝ} (hx : x ∈ openRectangleBand i) :
    x ∈ Ioo (68/100 : ℝ) (74/100) := by
  fin_cases i <;> norm_num [openRectangleBand] at hx ⊢ <;>
    constructor <;> linarith only [hx.1,hx.2]

def combPopulationTest (D : CombDesign) (i : Fin 3) (removed : Set ℝ) (v : ℝ → ℝ) : ℝ → ℝ :=
  (core i).indicator v +
    (openRectangleBand i).indicator
      (fun u => combLinkTest (combCoreLaw i) (fun _ => 10) v u / combLinkDiagonal i (fun _ => 10) u) +
    (openProfileRegion D i ∩ removed).indicator
      (fun u => combLinkTest (combCoreLaw i) (D.peakAt i) v u / combLinkDiagonal i (D.peakAt i) u)

theorem comb_population_test_values {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {removed : Set ℝ} (hs : MeasurableSet removed) {v : ℝ → ℝ} (hv : Measurable v) :
    let φ := combPopulationTest D i removed v
    Measurable φ ∧
    (∀ j x, x ∈ core j → φ x = if j = i then v x else 0) ∧
    (∀ j, ∀ᵐ u ∂combRectangleLink j, φ u = if j = i then
      combLinkTest (combCoreLaw i) (fun _ => 10) v u / combLinkDiagonal i (fun _ => 10) u else 0) ∧
    (∀ j, ∀ᵐ u ∂D.profileLink j, φ u = if j = i then
      removed.indicator (fun u => combLinkTest (combCoreLaw i) (D.peakAt i) v u /
        combLinkDiagonal i (D.peakAt i) u) u else 0) := by
  intro φ
  have hc := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_,_,_⟩ := hc
  have hpM : Measurable (D.peakAt i) :=
    hp.continuous.measurable.comp (measurable_id.sub measurable_const)
  refine ⟨((hv.indicator measurableSet_Icc).add
    (((comb_link_test_measurable i measurable_const hv).div
      (comb_link_diagonal_measurable i measurable_const)).indicator measurableSet_Ioo)).add
    (((comb_link_test_measurable i hpM hv).div (comb_link_diagonal_measurable i hpM)).indicator
      (((comb_profile_region h i).1.inter measurableSet_Ioo).inter hs)), ?_, ?_, ?_⟩
  · intro j x hx
    have hxr := comb_core_range hx
    have hrect : x ∉ openRectangleBand i := fun h => by
      linarith only [hxr.2,(rectangle_open_range h).1]
    have hprof : x ∉ openProfileRegion D i ∩ removed := fun h => by
      linarith only [hxr.2,h.1.2.1]
    by_cases hij : j = i
    · subst j
      simp [φ,combPopulationTest,hx,hrect,hprof]
    · simp [φ,combPopulationTest,core_separate hij hx,hrect,hprof,hij]
  · intro j
    filter_upwards [rectangle_open_ae j] with u hu
    have hur := rectangle_open_range hu
    have hcore : u ∉ core i := fun h => by linarith only [(comb_core_range h).2,hur.1]
    have hprof : u ∉ openProfileRegion D i ∩ removed := fun h => by
      linarith only [hur.2,h.1.2.1]
    by_cases hij : j = i
    · subst j
      simp [φ,combPopulationTest,hcore,hu,hprof]
    · simp [φ,combPopulationTest,hcore,rectangle_separate hij hu,hprof,hij]
  · intro j
    filter_upwards [profile_open_ae h j] with u hu
    have hcore : u ∉ core i := fun h => by linarith only [(comb_core_range h).2,hu.2.1]
    have hrect : u ∉ openRectangleBand i := fun h => by linarith only [(rectangle_open_range h).2,hu.2.1]
    by_cases hij : j = i
    · subst j
      by_cases hmem : u ∈ removed
      · simp [φ,combPopulationTest,hcore,hrect,hmem,hu]
      · simp [φ,combPopulationTest,hcore,hrect,hmem]
    · simp [φ,combPopulationTest,hcore,hrect,profile_separate h hij hu,hij]

theorem comb_population_test_outside (D : CombDesign) (i : Fin 3) (removed : Set ℝ)
    (v : ℝ → ℝ) (z : ℝ × ℝ)
    (hz : z ∈ (((Icc (0 : ℝ) (68/100) \ ⋃ j : Fin 3, core j) ∪ Icc (74/100) (75/100)) ×ˢ
      Icc (87/100) 1)) :
    combPopulationTest D i removed v z.1 = 0 ∧ combPopulationTest D i removed v z.2 = 0 := by
  have hcore₁ : z.1 ∉ core i := by
    intro h
    rcases hz.1 with hleft | hright
    · exact hleft.2 (mem_iUnion.2 ⟨i,h⟩)
    · linarith only [hright.1,(comb_core_range h).2]
  have hrect₁ : z.1 ∉ openRectangleBand i := by
    intro h
    have hr := rectangle_open_range h
    rcases hz.1 with hleft | hright
    · linarith only [hleft.1.2,hr.1]
    · linarith only [hright.1,hr.2]
  have hprof₁ : z.1 ∉ openProfileRegion D i ∩ removed := by
    intro h
    rcases hz.1 with hleft | hright
    · linarith only [hleft.1.2,h.1.2.1]
    · linarith only [hright.2,h.1.2.1]
  have hcore₂ : z.2 ∉ core i := fun h => by linarith only [hz.2.1,(comb_core_range h).2]
  have hrect₂ : z.2 ∉ openRectangleBand i := fun h => by linarith only [hz.2.1,(rectangle_open_range h).2]
  have hprof₂ : z.2 ∉ openProfileRegion D i ∩ removed := fun h => by linarith only [hz.2.1,h.1.2.2]
  simp [combPopulationTest,hcore₁,hrect₁,hprof₁,hcore₂,hrect₂,hprof₂]

end

end GW.LEANFULLC
