import GW.LEANFULLC.CombStrip
import GW.LEANFULLC.CombNormalization
import GW.LEANFULLC.CombLinkIntegrals
import GW.LEANFULLC.AnchorMoment

/-! The anchor cutoff in S10.2 is confined to the flat part of core 1. -/

open Filter MeasureTheory Set
open scoped Topology

namespace GW.LEANFULLC

open LEANQR (symmetricRow)
open LEANANCH (cutoffForcing)
open private bumpAt_nonzero from GW.LEANFULLC.CombNormalization

abbrev combAnchorFlatCore := Icc (325/1000 : ℝ) (375/1000)

theorem comb_anchor_flat_subset : combAnchorFlatCore ⊆ core 1 := by
  intro x hx
  have h := mem_Icc.mp hx
  constructor <;> norm_num [coreStart] <;> linarith

theorem comb_anchor_neighborhood {t : ℝ} (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000)) :
    ∃ d > (0 : ℝ), d ≤ 1/100 ∧
      ∀ y, |y-t| ≤ d → Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore := by
  let d := min (1/100 : ℝ) (min (t-325/1000) (375/1000-t)/3)
  refine ⟨d, lt_min (by norm_num) (div_pos (lt_min (sub_pos.mpr ht.1)
    (sub_pos.mpr ht.2)) (by norm_num)), min_le_left _ _, ?_⟩
  intro y hy x hx
  obtain ⟨hyl,hyr⟩ := abs_le.mp hy
  have hd : d ≤ min (t-325/1000) (375/1000-t)/3 := min_le_right (1/100 : ℝ) (min (t-325/1000) (375/1000-t)/3)
  have hl := (div_le_div_of_nonneg_right (min_le_left (t-325/1000) (375/1000-t))
    (by norm_num : (0:ℝ) ≤ 3))
  have hr := (div_le_div_of_nonneg_right (min_le_right (t-325/1000) (375/1000-t))
    (by norm_num : (0:ℝ) ≤ 3))
  exact ⟨by linarith only [hd,hl,hyl,hx.1], by linarith only [hd,hr,hyr,hx.2]⟩

private theorem bump_flat {D : CombDesign} (hD : D.allowed) {x : ℝ} (hx : x ∈ combAnchorFlatCore) :
    D.bumpAt 0 x = 0 ∧ D.bumpAt 1 x = 1 ∧ D.bumpAt 2 x = 0 := by
  have hconditions := hD
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hflat,_⟩ := hconditions
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    have h := (bumpAt_nonzero hD hn).2
    norm_num [coreStart] at h
    linarith only [h,hx.1]
  · apply hflat
    exact ⟨by norm_num [coreStart]; linarith only [hx.1],
      by norm_num [coreStart]; linarith only [hx.2]⟩
  · by_contra hn
    have h := (bumpAt_nonzero hD hn).1
    norm_num [coreStart] at h
    linarith only [h,hx.2]

theorem comb_anchor_flat_row {D : CombDesign} (hD : D.allowed)
    {x y : ℝ} (hx : x ∈ combAnchorFlatCore) (hy : y ∈ combAnchorFlatCore) :
    symmetricRow D.density y x = D.kappa := by
  have hmin : min y x ∈ combAnchorFlatCore := ⟨le_min hy.1 hx.1, (min_le_left _ _).trans hy.2⟩
  have hmax : max y x ∈ combAnchorFlatCore := ⟨hy.1.trans (le_max_left _ _), max_le hy.2 hx.2⟩
  have hu (z : ℝ) (hz : z ∈ combAnchorFlatCore) : z ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hp : (min y x, max y x) ∈ orderedStrip 0 1 (7/100) :=
    ⟨⟨hu _ hmin, hu _ hmax, (min_le_left _ _).trans (le_max_left _ _)⟩,
      by change max y x - min y x ≤ (7/100:ℝ); linarith only [hmin.1,hmax.2]⟩
  obtain ⟨hm₀,hm₁,hm₂⟩ := bump_flat hD hmin
  obtain ⟨hx₀,hx₁,hx₂⟩ := bump_flat hD hmax
  unfold symmetricRow
  rw [comb_density_eq_core_on_strip hD hp]
  simp [Fin.sum_univ_three,hm₀,hm₁,hm₂,hx₀,hx₁,hx₂]

noncomputable def anchorProfile (κ : ℝ) (χ ω : ℝ → ℝ) (s r : ℝ) : ℝ :=
  κ / r * χ (r/s) * ω r

theorem comb_anchor_forcing {D : CombDesign} (hD : D.allowed) {χ ω : ℝ → ℝ}
    {y d s x : ℝ} (hd : 0 ≤ d) (hflat : Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore)
    (hω₀ : ∀ r, 2*d ≤ r → ω r = 0) :
    cutoffForcing (symmetricRow D.density) χ ω y s x =
      anchorProfile D.kappa χ ω s |x-y| := by
  by_cases hx : 2*d ≤ |x-y|
  · simp [cutoffForcing,anchorProfile,hω₀ _ hx]
  · have hb := abs_le.mp (le_of_not_ge hx)
    have hxy := comb_anchor_flat_row hD (hflat (show x ∈ Icc (y-2*d) (y+2*d) from
      ⟨by linarith only [hb.1], by linarith only [hb.2]⟩))
      (hflat (show y ∈ Icc (y-2*d) (y+2*d) from ⟨by linarith, by linarith⟩))
    simp only [cutoffForcing,anchorProfile,hxy]

theorem comb_anchor_moment_core {D : CombDesign} (hD : D.allowed) {χ ω F : ℝ → ℝ}
    {y d s : ℝ} (hd : 0 ≤ d) (hflat : Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore)
    (hω₀ : ∀ r, 2*d ≤ r → ω r = 0) :
    cutoffMoment (fun p => symmetricRow D.density p.1 p.2) χ ω F y s =
      ∫ x, (F x-x)*anchorProfile D.kappa χ ω s |x-y| ∂combCoreLaw 1 := by
  let f (x : ℝ) := (F x-x)*anchorProfile D.kappa χ ω s |x-y|
  have hf (x : ℝ) (hx : x ∉ core 1) : f x = 0 := by
    have hdist : 2*d ≤ |x-y| := by
      by_contra h
      have hb := abs_le.mp (le_of_not_ge h)
      exact hx (comb_anchor_flat_subset (hflat (show x ∈ Icc (y-2*d) (y+2*d) from
        ⟨by linarith only [hb.1], by linarith only [hb.2]⟩)))
    simp [f,anchorProfile,hω₀ _ hdist]
  have heq : (∫ x, f x ∂LEANANC.rowMeasure) = ∫ x, f x ∂combCoreLaw 1 := by
    apply setIntegral_eq_of_subset_of_ae_diff_eq_zero
    · exact measurableSet_Icc.nullMeasurableSet
    · intro x hx
      have h := comb_core_range hx
      exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · exact ae_of_all _ fun x hx => hf x hx.2
  unfold cutoffMoment
  simp_rw [comb_anchor_forcing hD hd hflat hω₀]
  exact heq

#print axioms comb_anchor_neighborhood
#print axioms comb_anchor_flat_row
#print axioms comb_anchor_forcing
#print axioms comb_anchor_moment_core

end GW.LEANFULLC
