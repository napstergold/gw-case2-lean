import GW.LEANFULLC.CombLawDecomposition
import GW.LEANFULLC.CombNormalization

/-! A smoothing collar cannot see a pair internal to any of the
three cores. The other components have a uniform visit gap. -/

open Set MeasureTheory
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 (orderedTriangle originalDesign)
open private bumpAt_nonzero from GW.LEANFULLC.CombNormalization
open private component_sum from GW.LEANFULLC.CombLawDecomposition

/-- A common range for the extra support of the two return tests,
together with the collar of the selected core at radius `ε`. -/
def combCollarRegion (i : Fin 3) (ε : ℝ) : Set ℝ :=
  (Icc (coreStart i-ε) (coreStart i+1/10+ε) \ core i) ∪ Icc (67/100 : ℝ) (88/100)

theorem comb_collar_region_interior (i : Fin 3) {ε : ℝ}
    (hε : ε ≤ 1/100) : combCollarRegion i ε ⊆ Icc (9/100 : ℝ) (88/100) := by
  intro x hx
  rcases hx with hx | hx
  · have h := hx.1
    fin_cases i <;> norm_num [coreStart] at h <;>
      exact ⟨by linarith only [h.1,hε],by linarith only [h.2,hε]⟩
  · exact ⟨(by norm_num : (9:ℝ)/100 ≤ 67/100).trans hx.1,hx.2⟩

private theorem comb_collar_excludes_core {i j : Fin 3} {x ε : ℝ}
    (hε : ε ≤ 1/100) (hx : x ∈ combCollarRegion i ε) :
    x ∉ Ioo (coreStart j) (coreStart j+1/10) := by
  intro hj
  rcases hx with hx | hx
  · by_cases hji : j = i
    · subst j
      exact hx.2 (Ioo_subset_Icc_self hj)
    · have hi := hx.1
      fin_cases i <;> fin_cases j <;> norm_num [coreStart] at hji hi hj <;>
        linarith only [hi.1,hi.2,hj.1,hj.2,hε]
  · have hcore := comb_core_range (i := j) (Ioo_subset_Icc_self hj)
    linarith only [hx.1,hcore.2]

private theorem comb_rectangle_tight_range {j : Fin 3} {u : ℝ}
    (hu : u ∈ returnBand j) : u ∈ Icc (68/100:ℝ) (74/100) := by
  fin_cases j <;> norm_num [returnBand] at hu <;>
    exact ⟨by linarith only [hu.1],by linarith only [hu.2]⟩

/-- On any pair from the visit law incident to the collar, the
middle-mark denominator is at least `.08`. The other marked
denominators at a tested endpoint are bounded by its interior
range. -/
theorem comb_collar_pair_gap {D : CombDesign} (h : D.allowed)
    (i : Fin 3) {ε : ℝ} (hε : ε ≤ 1/100) :
    ∀ᵐ z ∂D.visitLaw,
      z ∈ orderedTriangle 0 1 ∧
      (z.1 ∈ combCollarRegion i ε ∨ z.2 ∈ combCollarRegion i ε → (2/25 : ℝ) ≤ z.2-z.1) := by
  classical
  have hm := comb_density_measurable h
  have htri : MeasurableSet (orderedTriangle (0:ℝ) 1) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  unfold CombDesign.visitLaw originalDesign
  rw [ae_withDensity_iff (ENNReal.measurable_ofReal.comp hm)]
  filter_upwards [ae_restrict_mem (μ := volume) htri] with z hz hp
  refine ⟨hz,fun hcollar => ?_⟩
  by_contra hn
  have hsmall : z.2-z.1 < (2/25:ℝ) := lt_of_not_ge hn
  have hi (j : Fin 3) : combInternalComponent D j z = 0 := by
    unfold combInternalComponent
    rcases hcollar with h₁ | h₂
    · have hb : D.bumpAt j z.1 = 0 :=
        not_not.mp (fun hb => comb_collar_excludes_core hε h₁ (bumpAt_nonzero h hb))
      rw [hb,zero_mul,mul_zero]
    · have hb : D.bumpAt j z.2 = 0 :=
        not_not.mp (fun hb => comb_collar_excludes_core hε h₂ (bumpAt_nonzero h hb))
      rw [hb,mul_zero,mul_zero]
  have hr (j : Fin 3) : combRectangleComponent j z = 0 := by
    apply indicator_of_not_mem
    intro hz'
    have hc := comb_core_range (i := j) hz'.1
    have hb := comb_rectangle_tight_range (j := j) hz'.2
    linarith only [hc.2,hb.1,hsmall]
  have hq (j : Fin 3) : D.profileComponent j z = 0 := by
    have hp₀ : ∀ x, D.peakAt j x ≠ 0 → x ∈ core j := by
      obtain ⟨_,_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,_,hs,_,_⟩ := h
      intro x hx
      have hxs := hs (subset_closure (Function.mem_support.mpr hx))
      dsimp only [CombDesign.peakAt] at hx
      change (1/20 : ℝ)-D.peakWidth/2 ≤ x-coreStart j ∧
        x-coreStart j ≤ 1/20+D.peakWidth/2 at hxs
      exact ⟨by linarith only [hxs.1,hw],by linarith only [hxs.2,hw]⟩
    unfold CombDesign.profileComponent
    rw [indicator_apply]
    split_ifs with hu
    · have hu' := (comb_profile_region h j).2 hu
      have hzero : D.peakAt j z.1 = 0 := by
        by_contra hne
        have hc := comb_core_range (hp₀ _ hne)
        linarith only [hc.2,hu'.1,hsmall]
      simp [hzero]
    · rfl
  have ho : combOutsideComponent z = 0 := by
    apply indicator_of_not_mem
    rintro ⟨hz₁,hz₂⟩
    rcases hz₁ with hz₁ | hz₁
    · linarith only [hz₁.1.2,hz₂.1,hsmall]
    · linarith only [hz₁.2,hz₂.1,hsmall]
  have hd : D.density z = 0 := by rw [component_sum z hz]; simp [hi,hr,hq,ho]
  exact hp (by simp [Function.comp_def,hd])

#print axioms comb_collar_region_interior
#print axioms comb_collar_pair_gap

end GW.LEANFULLC
