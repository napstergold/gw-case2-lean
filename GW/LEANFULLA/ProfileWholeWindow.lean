import GW.LEANFULLA.ProfileSpatialGap

/-! Two endpoint tilts suffice to remove the spatial cutoff on a level band. -/

open Filter Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

private theorem profile_inf_eq_of_no_lower_outside {f : ℝ → ℝ} {A W : Set ℝ}
    (hA : 0 ∈ A) (hW : 0 ∈ W) (hb : BddBelow (f '' (A ∩ W)))
    (hfar : ∀ x ∈ A, x ∉ W → f 0 ≤ f x) :
    sInf (f '' (A ∩ W)) = sInf (f '' A) := by
  have hmin : ∀ x ∈ A, sInf (f '' (A ∩ W)) ≤ f x := by
    intro x hx
    by_cases hw : x ∈ W
    · exact csInf_le hb (mem_image_of_mem _ ⟨hx,hw⟩)
    · exact (csInf_le hb (mem_image_of_mem _ ⟨hA,hW⟩)).trans (hfar x hx hw)
  have hfull : BddBelow (f '' A) := by
    refine ⟨sInf (f '' (A ∩ W)),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hmin x hx
  refine le_antisymm (le_csInf ⟨f 0,mem_image_of_mem _ hA⟩ ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact hmin x hx
  · exact csInf_le_csInf hfull ⟨f 0,mem_image_of_mem _ ⟨hA,hW⟩⟩ (image_mono inter_subset_left)

/-- Coercivity at the two endpoints of a bounded level band gives one
spatial cutoff for the full minimum and both constrained minima at all
levels in the band. Each domain contains the comparison point zero. -/
theorem profile_tilted_inf_eventually_whole {f : ℝ → ℝ} (hf : Continuous f)
    {c K : ℝ} (hc : 0 ≤ c)
    (hneg : Tendsto (fun x : ℝ => f x - (-K)*(c*x)) (cocompact ℝ) atTop)
    (hpos : Tendsto (fun x : ℝ => f x - K*(c*x)) (cocompact ℝ) atTop) :
    ∀ᶠ R : ℝ in atTop, ∀ z ∈ Icc (-K) K, ∀ A : Set ℝ, 0 ∈ A →
      sInf ((fun x => f x-z*(c*x)) '' (A ∩ Icc (-R) R)) =
        sInf ((fun x => f x-z*(c*x)) '' A) := by
  have hbot : (atBot : Filter ℝ) ≤ cocompact ℝ := by
    rw [cocompact_eq_atBot_atTop]
    exact le_sup_left
  have htop : (atTop : Filter ℝ) ≤ cocompact ℝ := by
    rw [cocompact_eq_atBot_atTop]
    exact le_sup_right
  obtain ⟨L,hL⟩ := eventually_atBot.mp ((tendsto_atTop.1 hneg (f 0)).filter_mono hbot)
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((tendsto_atTop.1 hpos (f 0)).filter_mono htop)
  filter_upwards [eventually_ge_atTop (max 0 (max (-L) U))] with R hR z hz A hA
  have hR₀ := (le_max_left 0 (max (-L) U)).trans hR
  have hRL : -L ≤ R := (le_max_left (-L) U).trans ((le_max_right 0 _).trans hR)
  have hRU : U ≤ R := (le_max_right (-L) U).trans ((le_max_right 0 _).trans hR)
  let g (x : ℝ) := f x - z*(c*x)
  have hg : Continuous g := hf.sub (by fun_prop)
  have hw : 0 ∈ Icc (-R) R := ⟨neg_nonpos.mpr hR₀,hR₀⟩
  apply profile_inf_eq_of_no_lower_outside hA hw
    ((isCompact_Icc.image hg).bddBelow.mono (image_mono inter_subset_right))
  intro x _ hx
  change f 0 - z*(c*0) ≤ f x-z*(c*x)
  simp only [mul_zero,sub_zero]
  by_cases hxL : x < -R
  · have hx₀ : 0 ≤ -x := by linarith only [hxL,hR₀]
    have hl := hL x (by linarith only [hxL,hRL])
    have hm := mul_nonneg (sub_nonneg.mpr hz.1) (mul_nonneg hc hx₀)
    change f 0 ≤ f x - (-K)*(c*x) at hl
    nlinarith only [hl,hm]
  · have hxR : R < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt hxL,h⟩
    have hu := hU x (hRU.trans hxR.le)
    have hm := mul_nonneg (sub_nonneg.mpr hz.2) (mul_nonneg hc (hR₀.trans hxR.le))
    change f 0 ≤ f x - K*(c*x) at hu
    nlinarith only [hu,hm]

/-- A fixed test point beats every point in the opposite half-line when
the tilt is large enough. This uses only a lower bound on the untilted path. -/
theorem profile_end_tilt_strict {f : ℝ → ℝ} (hf : BddBelow (range f))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ K : ℝ in atTop,
      (∀ z ≥ K, f 1 - z*(c*1) < sInf ((fun x => f x-z*(c*x)) '' Iic 0)) ∧
      (∀ z ≤ -K, f (-1) - z*(c*(-1)) < sInf ((fun x => f x-z*(c*x)) '' Ici 0)) := by
  obtain ⟨B,hB⟩ := hf
  filter_upwards [eventually_gt_atTop (max 0 (max ((f 1-B)/c) ((f (-1)-B)/c)))] with K hK
  have hK₀ := (le_max_left 0 _).trans_lt hK
  have hK₁ := (le_max_left ((f 1-B)/c) ((f (-1)-B)/c)).trans_lt
    ((le_max_right 0 _).trans_lt hK)
  have hK₂ := (le_max_right ((f 1-B)/c) ((f (-1)-B)/c)).trans_lt
    ((le_max_right 0 _).trans_lt hK)
  refine ⟨fun z hz => ?_,fun z hz => ?_⟩
  · have hpoint : f 1-z*(c*1) < B := by
      have hm := (div_lt_iff₀ hc).mp (hK₁.trans_le hz)
      nlinarith only [hm]
    apply hpoint.trans_le
    apply le_csInf ((show (Iic (0:ℝ)).Nonempty from ⟨0,mem_Iic.mpr le_rfl⟩).image (fun x => f x-z*(c*x)))
    rintro _ ⟨x,hx,rfl⟩
    have hmul := mul_nonpos_of_nonneg_of_nonpos (hK₀.le.trans hz)
      (mul_nonpos_of_nonneg_of_nonpos hc.le (mem_Iic.mp hx))
    exact (hB (mem_range_self x)).trans ((le_sub_self_iff (f x)).mpr hmul)
  · have hz' : K ≤ -z := by linarith only [hz]
    have hpoint : f (-1)-z*(c*(-1)) < B := by
      have hm := (div_lt_iff₀ hc).mp (hK₂.trans_le hz')
      nlinarith only [hm]
    apply hpoint.trans_le
    apply le_csInf ((show (Ici (0:ℝ)).Nonempty from ⟨0,mem_Ici.mpr le_rfl⟩).image (fun x => f x-z*(c*x)))
    rintro _ ⟨x,hx,rfl⟩
    have hz₀ : z ≤ 0 := by linarith only [hz,hK₀]
    have hmul := mul_nonpos_of_nonpos_of_nonneg hz₀ (mul_nonneg hc.le (mem_Ici.mp hx))
    exact (hB (mem_range_self x)).trans ((le_sub_self_iff (f x)).mpr hmul)

#print axioms profile_tilted_inf_eventually_whole
#print axioms profile_end_tilt_strict

end GW.LEANFULLA
