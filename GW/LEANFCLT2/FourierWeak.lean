import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.PiNat

/-! Lévy's weak-convergence implication with compact containment supplied
separately. Work in the compact product of character coordinates, so that
Stone–Weierstrass provides approximants with uniform control. -/

open Filter Set MeasureTheory BoundedContinuousFunction Complex Real TopologicalSpace
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace GW.LEANFCLT2

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem tendsto_compact_of_separates {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    {μ : ℕ → ProbabilityMeasure K} {ν : ProbabilityMeasure K}
    (A : StarSubalgebra ℂ C(K, ℂ)) (hsep : A.SeparatesPoints)
    (h : ∀ f ∈ A, Tendsto (fun n ↦ ∫ x, f x ∂(μ n : Measure K)) atTop
        (𝓝 (∫ x, f x ∂(ν : Measure K)))) :
    Tendsto μ atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  let F : C(K, ℂ) := f.toContinuousMap
  have hd : F ∈ closure (A : Set C(K, ℂ)) := by
    change F ∈ A.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
    trivial
  rw [Metric.mem_closure_iff] at hd
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hFg⟩ := hd (ε / 3) (by positivity)
  have hdist x : ‖f x - g x‖ ≤ ε / 3 := by
    calc
      _ = ‖(F - g) x‖ := rfl
      _ ≤ ‖F - g‖ := ContinuousMap.norm_coe_le_norm _ _
      _ ≤ _ := (by simpa only [dist_eq_norm] using hFg : ‖F - g‖ < ε / 3).le
  have hInt (p : ProbabilityMeasure K) :
      dist (∫ x, f x ∂(p : Measure K)) (∫ x, g x ∂(p : Measure K)) ≤ ε / 3 := by
    have gi : Integrable g (p : Measure K) := by
      exact (ofNormedAddCommGroup g g.continuous ‖g‖ (ContinuousMap.norm_coe_le_norm g)).integrable _
    rw [dist_eq_norm, ← integral_sub (f.integrable _) gi]
    simpa using norm_integral_le_of_norm_le (μ := (p : Measure K))
      (integrable_const (ε / 3)) (ae_of_all _ hdist)
  filter_upwards [(Metric.tendsto_nhds.mp (h g hg)) (ε / 3) (by positivity)] with n hn
  have h₁ := dist_triangle (∫ x, f x ∂(μ n : Measure K))
    (∫ x, g x ∂(μ n : Measure K)) (∫ x, f x ∂(ν : Measure K))
  have h₂ := dist_triangle (∫ x, g x ∂(μ n : Measure K))
    (∫ x, g x ∂(ν : Measure K)) (∫ x, f x ∂(ν : Measure K))
  have h₃ := hInt (μ n)
  have h₄ := hInt ν
  rw [dist_comm] at h₄
  linarith

private def FourierSpace := ℕ → Metric.closedBall (0 : ℂ) 1

local instance : MetricSpace FourierSpace := PiCountable.metricSpace
local instance : CompactSpace FourierSpace := by
  letI : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact inferInstanceAs (CompactSpace (ℕ → Metric.closedBall (0 : ℂ) 1))
local instance : MeasurableSpace FourierSpace := borel _
local instance : BorelSpace FourierSpace := ⟨rfl⟩

variable [SeparableSpace E]

private noncomputable def fourierMap : C(E, FourierSpace) :=
  ⟨fun x t ↦ ⟨innerProbChar (denseSeq E t) x, by
    simp [Metric.mem_closedBall, innerProbChar_apply, Complex.norm_exp]⟩,
    continuous_pi fun t ↦ (innerProbChar (denseSeq E t)).continuous.subtype_mk _⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem fourierMap_injective : Function.Injective (fourierMap (E := E)) := by
  intro x y hxy
  have hc (z : E) : Continuous (fun t : E ↦ innerProbChar t z) := by
    simp only [innerProbChar_apply]
    fun_prop
  have ht := (denseRange_denseSeq E).equalizer (hc x) (hc y)
    (funext fun j ↦ congrArg (fun p : FourierSpace ↦ (p j : ℂ)) hxy)
  exact ext_of_char_eq (L := (bilinFormOfRealInner : E →ₗ[ℝ] E →ₗ[ℝ] ℝ))
    continuous_probChar probChar_ne_one continuous_inner
    (fun v hv ↦ DFunLike.ne_iff.mpr ⟨v, inner_self_ne_zero.mpr hv⟩) (congrFun ht)

private theorem tendsto_fourierMap {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h : ∀ t, Tendsto (fun n ↦ charFun (μ n : Measure E) t) atTop
      (𝓝 (charFun (ν : Measure E) t))) :
    Tendsto (fun n ↦ (μ n).map fourierMap.continuous.measurable.aemeasurable) atTop
      (𝓝 (ν.map fourierMap.continuous.measurable.aemeasurable)) := by
  let chars : StarSubalgebra ℂ (E →ᵇ ℂ) :=
    charPoly continuous_probChar (L := (bilinFormOfRealInner : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)) continuous_inner
  let A : StarSubalgebra ℂ C(FourierSpace, ℂ) :=
    (chars.map (toContinuousMapStarₐ ℂ)).comap (ContinuousMap.compStarAlgHom' ℂ ℂ fourierMap)
  apply tendsto_compact_of_separates A
  · intro x y hxy
    obtain ⟨t, ht⟩ : ∃ t, x t ≠ y t := Function.ne_iff.mp hxy
    let p : C(FourierSpace, ℂ) :=
      ⟨fun v ↦ v t, continuous_subtype_val.comp (continuous_apply t)⟩
    refine ⟨p, ?_, fun he ↦ ht (Subtype.ext he)⟩
    refine ⟨p, ?_, rfl⟩
    change p.comp fourierMap ∈ chars.map (toContinuousMapStarₐ ℂ)
    exact ⟨innerProbChar (denseSeq E t), char_mem_charPoly _, rfl⟩
  · intro f hf
    change f.comp fourierMap ∈ chars.map (toContinuousMapStarₐ ℂ) at hf
    obtain ⟨g, hg, heq⟩ := hf
    obtain ⟨w, hw⟩ := (mem_charPoly _).mp hg
    have he (p : ProbabilityMeasure E) :
        (∫ x, f x ∂(p.map fourierMap.continuous.measurable.aemeasurable).toMeasure) =
          ∑ t ∈ w.support, w t * charFun (p : Measure E) t := by
      rw [ProbabilityMeasure.toMeasure_map, integral_map fourierMap.continuous.measurable.aemeasurable
        f.continuous.aestronglyMeasurable]
      change (∫ x, (f.comp fourierMap) x ∂(p : Measure E)) = _
      change g.toContinuousMap = f.comp fourierMap at heq
      rw [← heq]
      change (∫ x, g x ∂(p : Measure E)) = _
      rw [hw]
      change (∫ x, ∑ t ∈ w.support, w t * innerProbChar t x ∂(p : Measure E)) = _
      rw [integral_finset_sum _ (fun t _ ↦ ((innerProbChar t).integrable (p : Measure E)).const_mul (w t))]
      simp_rw [integral_const_mul, ← charFun_eq_integral_innerProbChar]
    simp_rw [he]
    exact tendsto_finset_sum _ fun t _ ↦ tendsto_const_nhds.mul (h t)

/-- Fourier convergence plus eventual compact containment implies weak convergence.
Eventual containment suffices, so the bound need only hold on a tail of the array. -/
theorem tendsto_of_charFun_of_compactContainment
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h : ∀ t, Tendsto (fun n ↦ charFun (μ n : Measure E) t) atTop
      (𝓝 (charFun (ν : Measure E) t)))
    (hK : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set E, IsCompact K ∧ ∀ᶠ n in atTop, (μ n : Measure E) Kᶜ ≤ ε) :
    Tendsto μ atTop (𝓝 ν) := by
  apply tendsto_of_forall_isOpen_le_liminf
  have hClosed (F : Set E) (hF : IsClosed F) :
      (atTop.limsup fun n => (μ n : Measure E) F) ≤ (ν : Measure E) F := by
    apply ENNReal.le_of_forall_pos_le_add
    intro e he _
    obtain ⟨K, hc, hK⟩ := hK e (by exact_mod_cast he)
    let B : Set (FourierSpace) := fourierMap '' (K ∩ F)
    have hB : IsClosed B := ((hc.inter_right hF).image fourierMap.continuous).isClosed
    have hPre : fourierMap ⁻¹' B = K ∩ F := fourierMap_injective.preimage_image _
    have hm B' (hB' : MeasurableSet B') (p : ProbabilityMeasure E) :
        (p.map fourierMap.continuous.measurable.aemeasurable : Measure (FourierSpace)) B' =
          (p : Measure E) (fourierMap ⁻¹' B') := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply_of_aemeasurable
        fourierMap.continuous.measurable.aemeasurable hB']
    have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (tendsto_fourierMap h) hB
    simp_rw [hm B hB.measurableSet, hPre] at hp
    have hb : ∀ᶠ n in atTop, (μ n : Measure E) F ≤ (μ n : Measure E) (K ∩ F) + e := by
      filter_upwards [hK] with n hn
      calc
        _ ≤ (μ n : Measure E) ((K ∩ F) ∪ Kᶜ) :=
          measure_mono (fun x hx ↦ by by_cases hk : x ∈ K <;> simp [hk, hx])
        _ ≤ _ := (measure_union_le _ _).trans (add_le_add_left hn _)
    calc
      _ ≤ atTop.limsup (fun n => (μ n : Measure E) (K ∩ F) + e) := limsup_le_limsup hb
      _ = (atTop.limsup fun n => (μ n : Measure E) (K ∩ F)) + e :=
        limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)
      _ ≤ _ := add_le_add_right (hp.trans (measure_mono inter_subset_right)) _
  intro G hG
  have hOpen := le_measure_liminf_of_limsup_measure_compl_le hG.measurableSet
    (hClosed Gᶜ hG.isClosed_compl)
  have hcoe : (↑(atTop.liminf fun n => μ n G) : ℝ≥0∞) =
      atTop.liminf (fun n => ((μ n G : ℝ≥0) : ℝ≥0∞)) := by
    refine Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono (fun n => μ n G) ?_ ?_ ?_
    · exact ENNReal.continuous_coe.continuousAt
    · exact IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  apply ENNReal.coe_le_coe.mp
  rw [hcoe]
  simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hOpen

#print axioms tendsto_of_charFun_of_compactContainment

end

end GW.LEANFCLT2
