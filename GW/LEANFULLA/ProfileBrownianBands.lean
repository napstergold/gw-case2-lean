import GW.LEANFULLA.ProfileBrownianWindow

/-! The Brownian level tails vanish and the strict sign exceptions go to zero. -/

open Filter Function MeasureTheory Set
open scoped Topology ENNReal Interval

noncomputable section

namespace GW.LEANFULLA

private theorem profile_inf_union_halves (g : ℝ → ℝ) (hb : BddBelow (range g)) :
    sInf (g '' univ) = min (sInf (g '' Iic 0)) (sInf (g '' Ici 0)) := by
  have hU : Iic (0:ℝ) ∪ Ici 0 = univ := by
    apply eq_univ_of_forall
    intro x
    exact (le_total x 0).imp mem_Iic.mpr mem_Ici.mpr
  have hL : (Iic (0:ℝ)).Nonempty := ⟨0,mem_Iic.mpr le_rfl⟩
  have hR : (Ici (0:ℝ)).Nonempty := ⟨0,mem_Ici.mpr le_rfl⟩
  rw [← hU,image_union,csInf_union
    (hb.mono (image_subset_range _ _)) (hL.image g)
    (hb.mono (image_subset_range _ _)) (hR.image g)]

/-- Once the comparison point is better than every point in the opposite
half, the constrained and free minima agree at that level. -/
theorem eventually_profile_whole_gap_support {f : ℝ → ℝ}
    (hf : BddBelow (range f)) {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ z, BddBelow (range fun x => f x-z*(c*x))) :
    ∀ᶠ K : ℝ in atTop, support (profileWholeGap f c) ⊆ Ioc (-K) K := by
  filter_upwards [profile_end_tilt_strict hf hc,eventually_gt_atTop (0:ℝ)] with K hK hK₀
  intro z hz
  by_contra h
  let g (x : ℝ) := f x-z*(c*x)
  have hb := hbelow z
  have hInf := profile_inf_union_halves g hb
  have hL : BddBelow (g '' Iic 0) := hb.mono (image_subset_range _ _)
  have hR : BddBelow (g '' Ici 0) := hb.mono (image_subset_range _ _)
  apply (mem_support.mp hz)
  change sInf (g '' profileHalfLine z) - sInf (g '' univ) = 0
  rw [hInf]
  by_cases hzL : z ≤ -K
  · have hsign : z < 0 := hzL.trans_lt (neg_lt_zero.mpr hK₀)
    have h1 : g (-1) ∈ g '' Iic 0 := mem_image_of_mem _ (mem_Iic.mpr (by norm_num))
    have hLt : sInf (g '' Iic 0) < sInf (g '' Ici 0) :=
      (csInf_le hL h1).trans_lt (hK.2 z hzL)
    simp only [profileHalfLine,if_pos hsign,min_eq_left hLt.le,sub_self]
  · have hzU : K < z := lt_of_not_ge fun hz' => h ⟨lt_of_not_ge hzL,hz'⟩
    have hsign : ¬ z < 0 := not_lt_of_ge (hK₀.trans hzU).le
    have h1 : g 1 ∈ g '' Ici 0 := mem_image_of_mem _ (mem_Ici.mpr (by norm_num))
    have hLt : sInf (g '' Ici 0) < sInf (g '' Iic 0) :=
      (csInf_le hR h1).trans_lt (hK.1 z hzU.le)
    simp only [profileHalfLine,if_neg hsign,min_eq_right hLt.le,sub_self]

private theorem profile_tilt_bddBelow {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ}
    (hcoer : ∀ z, Tendsto (fun x => f x-z*(c*x)) (cocompact ℝ) atTop) (z : ℝ) :
    BddBelow (range fun x => f x-z*(c*x)) := by
  let g (x : ℝ) := f x-z*(c*x)
  have hg : Continuous g := hf.sub (by fun_prop)
  refine ⟨g (LEANINT.wholeMin g),?_⟩
  rintro _ ⟨x,rfl⟩
  exact LEANINT.wholeMin_optimal hg (hcoer z) x

def profileBrownianWholeGapIntegral (c : ℝ) (ω : LEANI1.BrownianPair) : ℝ :=
  2 * ∫ z, profileWholeGap (profileBrownianScore c ω) c z

theorem ae_eventually_profile_brownian_band_complete {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂(LEANI1.brownianProbability : Measure LEANI1.BrownianPair), ∀ᶠ K : ℕ in atTop,
      let S := profileWholeStatistics (profileBrownianScore c ω) K c
      S.1 = profileBrownianWholeGapIntegral c ω ∧ 0 < S.2.1 ∧ 0 < S.2.2 := by
  filter_upwards [ae_profile_brownian_coercive hc] with ω hω
  have hb := profile_tilt_bddBelow hω.1 hω.2
  have h0 : BddBelow (range (profileBrownianScore c ω)) := by
    simpa only [zero_mul,sub_zero] using hb 0
  have hsup := eventually_profile_whole_gap_support h0 hc hb
  have hsign := eventually_profile_whole_statistics_signs h0 hc hb
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (hsup.and hsign)]
    with K ⟨hK,hS⟩
  exact ⟨congrArg (fun x : ℝ => 2*x) (intervalIntegral.integral_eq_integral_of_support_subset hK),hS⟩

theorem aemeasurable_profile_brownian_whole_gap {c : ℝ} (hc : 0 < c) :
    AEMeasurable (profileBrownianWholeGapIntegral c)
      (LEANI1.brownianProbability : Measure LEANI1.BrownianPair) := by
  apply aemeasurable_of_tendsto_metrizable_ae'
    (f := fun K ω => (profileWholeStatistics (profileBrownianScore c ω) K c).1)
    (fun K => measurable_fst.comp_aemeasurable
      (aemeasurable_profile_brownian_band hc (Nat.cast_nonneg K)))
  filter_upwards [ae_eventually_profile_brownian_band_complete hc] with ω hω
  exact tendsto_const_nhds.congr' (hω.mono fun _ h => h.1.symm)

#print axioms eventually_profile_whole_gap_support
#print axioms ae_eventually_profile_brownian_band_complete
#print axioms aemeasurable_profile_brownian_whole_gap

end GW.LEANFULLA
