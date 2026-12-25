import GW.LEANFULLC.CombLinkIntegrals

/-! The two separated link measures are the corresponding components
of the density on the original observation triangle. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 (orderedTriangle originalDesign)

noncomputable section

def CombDesign.profileComponent (D : CombDesign) (i : Fin 3) (z : ℝ × ℝ) : ℝ :=
  (D.profileRegion i).indicator (fun _ => D.profileHeight i * D.peakAt i z.1) z.2

def combRectangleComponent (i : Fin 3) : ℝ × ℝ → ℝ :=
  (core i ×ˢ returnBand i).indicator (fun _ => 1)

private theorem separated_link_factor (i : Fin 3)
    {B : Set ℝ} (hB : MeasurableSet B) (hBand : B ⊆ Icc (68/100:ℝ) (87/100))
    {p : ℝ → ℝ} (hp : Measurable p) {d : ℝ} (hd : 0 ≤ d) :
    originalDesign 0 1 ((core i ×ˢ B).indicator (fun z => d*p z.1)) =
      ((combCoreLaw i).withDensity (ENNReal.ofReal ∘ p)).prod
        (ENNReal.ofReal d • volume.restrict B) := by
  have hsub : core i ×ˢ B ⊆ orderedTriangle 0 1 := by
    intro z hz
    have hx := comb_core_range hz.1
    have hu := hBand hz.2
    exact ⟨⟨by linarith only [hx.1],by linarith only [hx.2]⟩,
      ⟨by linarith only [hu.1],by linarith only [hu.2]⟩,by linarith only [hx.2,hu.1]⟩
  have hfun :
      ENNReal.ofReal ∘ (core i ×ˢ B).indicator (fun z => d*p z.1) =
        (core i ×ˢ B).indicator (fun z => ENNReal.ofReal (p z.1) * ENNReal.ofReal d) := by
    funext z
    by_cases hz : z ∈ core i ×ˢ B
    · simp only [Function.comp_apply,indicator_of_mem hz,ENNReal.ofReal_mul hd,mul_comm]
    · simp only [Function.comp_apply,indicator_of_not_mem hz,ENNReal.ofReal_zero]
  have hC : MeasurableSet (core i) := measurableSet_Icc
  rw [originalDesign,hfun,withDensity_indicator (hC.prod hB),
    Measure.restrict_restrict_of_subset hsub, Measure.volume_eq_prod, ← Measure.prod_restrict]
  unfold combCoreLaw
  rw [← withDensity_const (μ := volume.restrict B) (ENNReal.ofReal d),prod_withDensity (ENNReal.measurable_ofReal.comp hp)
    measurable_const]
  rfl

theorem comb_profile_link_factor {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    originalDesign 0 1 (D.profileComponent i) =
      ((combCoreLaw i).withDensity (ENNReal.ofReal ∘ D.peakAt i)).prod (D.profileLink i) := by
  classical
  have hcopy := h
  obtain ⟨_,_,ht,_,_,_,hw,_,hfill,_,_,_,_,_,_,_,hq,hqSupp,_,_⟩ := hcopy
  have hp : Measurable (D.peakAt i) := hq.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hd : 0 ≤ D.profileHeight i := by
    unfold CombDesign.profileHeight
    split_ifs
    · exact hfill.le
    · exact div_nonneg (by norm_num) ht.le
  have hzero (x : ℝ) (hx : x ∉ core i) : D.peakAt i x = 0 := by
    by_contra hne
    have hpeak := hqSupp (subset_closure (Function.mem_support.mpr
      (show D.peak (x-coreStart i) ≠ 0 from hne)))
    apply hx
    exact ⟨by linarith only [hpeak.1,hw],by linarith only [hpeak.2,hw]⟩
  have heq : D.profileComponent i =
      (core i ×ˢ D.profileRegion i).indicator (fun z => D.profileHeight i * D.peakAt i z.1) := by
    funext z
    by_cases h₁ : z.1 ∈ core i <;> by_cases h₂ : z.2 ∈ D.profileRegion i <;>
      simp [CombDesign.profileComponent,indicator_apply,h₁,h₂,hzero z.1]
  obtain ⟨hB,hB'⟩ := comb_profile_region h i
  rw [heq]
  exact separated_link_factor i hB (hB'.trans (Icc_subset_Icc_left (by norm_num))) hp hd

theorem comb_rectangle_link_factor (i : Fin 3) :
    originalDesign 0 1 (combRectangleComponent i) =
      ((combCoreLaw i).withDensity (fun _ => (10:ℝ≥0∞))).prod (combRectangleLink i) := by
  have heq : combRectangleComponent i =
      (core i ×ˢ returnBand i).indicator (fun _ => (1/10:ℝ)*10) := by
    norm_num [combRectangleComponent]
  rw [heq,separated_link_factor i (B := returnBand i) (show MeasurableSet (returnBand i) from measurableSet_Icc)
    (fun _ hx => comb_rectangle_range hx) (p := fun _ => 10) (d := 1/10)
    measurable_const (by norm_num)]
  norm_num [combRectangleLink,Function.comp_def,ENNReal.ofReal_div_of_pos]

end

end GW.LEANFULLC
