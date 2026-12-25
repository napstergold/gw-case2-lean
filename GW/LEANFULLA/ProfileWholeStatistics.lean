import GW.LEANFULLA.ProfileWholeWindow
import GW.LEANFULLA.ProfileCompactIntegral

/-! Identify all three compact statistics on a common large Brownian window. -/

open Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace GW.LEANFULLA

def profileHalfLine (z : ℝ) : Set ℝ := if z < 0 then Iic 0 else Ici 0

def profileWholeGap (f : ℝ → ℝ) (c z : ℝ) : ℝ :=
  let g (x : ℝ) := f x-z*(c*x)
  sInf (g '' profileHalfLine z) - sInf (g '' univ)

def profileWholeStatistics (f : ℝ → ℝ) (K c : ℝ) : ℝ × ℝ × ℝ :=
  let L (x : ℝ) := f x-(-K)*(c*x)
  let U (x : ℝ) := f x-K*(c*x)
  (2 * ∫ z in -K..K, profileWholeGap f c z,
    sInf (L '' Ici 0) - sInf (L '' univ),
    sInf (U '' Iic 0) - sInf (U '' univ))

private theorem profile_inf_anchor {A : Set ℝ} {u v : ℝ → ℝ} {d : ℝ}
    (hA : A.Nonempty) (hv : BddBelow (v '' A)) (h : ∀ t ∈ A, u t = v t + d) :
    sInf (u '' A) = sInf (v '' A) + d := by
  have he : u '' A = (OrderIso.addRight d) '' (v '' A) := by
    rw [image_image]
    exact (show EqOn u (OrderIso.addRight d ∘ v) A from h).image_eq
  rw [he,← (OrderIso.addRight d).map_csInf' (hA.image v) hv]
  rfl

/-- Once the endpoint tilts localize, anchoring the path at the left
endpoint cancels from every minimum difference and from its integral. -/
theorem eventual_profile_compact_statistics_eq_whole {f : ℝ → ℝ} (hf : Continuous f)
    {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hneg : Tendsto (fun x : ℝ => f x - (-K)*(c*x)) (cocompact ℝ) atTop)
    (hpos : Tendsto (fun x : ℝ => f x - K*(c*x)) (cocompact ℝ) atTop) :
    ∀ᶠ R : ℕ in atTop, ∀ F : C(LEANG4.Window (R : ℝ), ℝ),
      (∀ p : LEANG4.Window (R : ℝ), F p = f p - f (-(R : ℝ))) →
      profileCompactStatistics (R := (R : ℝ)) K c F = profileWholeStatistics f K c := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (profile_tilted_inf_eventually_whole hf hc hneg hpos)] with R hloc F hF
  let W := Icc (-(R : ℝ)) (R : ℝ)
  have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
  have h0W : 0 ∈ W := ⟨neg_nonpos.mpr hR,hR⟩
  have hmin (z : ℝ) (hz : z ∈ Icc (-K) K) (A : Set ℝ) (hA : 0 ∈ A) :
      sInf (profilePathTilt F c z '' (A ∩ W)) =
        sInf ((fun x => f x-z*(c*x)) '' A) + (-f (-(R : ℝ))-z*(c*R)) := by
    let v (x : ℝ) := f x-z*(c*x)
    have hv : Continuous v := hf.sub (by fun_prop)
    have hb : BddBelow (v '' (A ∩ W)) :=
      ((isCompact_Icc.image hv).bddBelow).mono (image_mono inter_subset_right)
    rw [profile_inf_anchor (show (A ∩ W).Nonempty from ⟨0,hA,h0W⟩) hb,hloc z hz A hA]
    intro x hx
    rw [profilePathTilt,dif_pos hx.2,hF]
    dsimp only [v]
    ring
  have hu : univ ∩ W = W := univ_inter _
  have hL : Iic (0:ℝ) ∩ W = Icc (-(R:ℝ)) 0 := by
    ext x
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,h.2.trans hR⟩
  have hU : Ici (0:ℝ) ∩ W = Icc 0 (R:ℝ) := by
    ext x
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,(neg_nonpos.mpr hR).trans h.1,h.2⟩
  have hgap (z : ℝ) (hz : z ∈ Icc (-K) K) :
      profileSpatialGap R (profilePathTilt F c) z = profileWholeGap f c z := by
    have hA : 0 ∈ profileHalfLine z := by
      unfold profileHalfLine
      split
      · exact mem_Iic.mpr le_rfl
      · exact mem_Ici.mpr le_rfl
    have hA' : profileHalfLine z ∩ W = profileHalfWindow R z := by
      simp only [profileHalfLine,profileHalfWindow]
      split <;> assumption
    have hhalf := hmin z hz (profileHalfLine z) hA
    have hfull := hmin z hz univ (mem_univ _)
    rw [hA'] at hhalf
    rw [hu] at hfull
    dsimp only [W] at hfull
    simp only [profileSpatialGap,profileWholeGap,hhalf,hfull,add_sub_add_right_eq_sub]
  have hKK : -K ≤ K := (neg_nonpos.mpr hK).trans hK
  have hlow := hmin (-K) (left_mem_Icc.mpr hKK) _ (mem_Ici.mpr (le_refl (0:ℝ)))
  have hhigh := hmin K (right_mem_Icc.mpr hKK) _ (mem_Iic.mpr (le_refl (0:ℝ)))
  have hfullL := hmin (-K) (left_mem_Icc.mpr hKK) univ (mem_univ _)
  have hfullU := hmin K (right_mem_Icc.mpr hKK) univ (mem_univ _)
  rw [hU] at hlow
  rw [hL] at hhigh
  rw [hu] at hfullL hfullU
  dsimp only [W] at hfullL hfullU
  have hInt : profileWindowGapIntegral R K (profilePathTilt F c) =
      2 * ∫ z in -K..K, profileWholeGap f c z := by
    unfold profileWindowGapIntegral
    congr 1
    apply intervalIntegral.integral_congr
    rwa [uIcc_of_le hKK]
  simp only [profileCompactStatistics,profileWholeStatistics,hInt,hlow,hhigh,hfullL,hfullU,
    add_sub_add_right_eq_sub]

/-- The same two endpoint comparisons become strict on the line for
all sufficiently large bands. -/
theorem eventually_profile_whole_statistics_signs {f : ℝ → ℝ}
    (hf : BddBelow (range f)) {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ z, BddBelow (range fun x => f x-z*(c*x))) :
    ∀ᶠ K : ℝ in atTop,
      0 < (profileWholeStatistics f K c).2.1 ∧ 0 < (profileWholeStatistics f K c).2.2 := by
  filter_upwards [profile_end_tilt_strict hf hc] with K hK
  refine ⟨sub_pos.mpr ?_,sub_pos.mpr ?_⟩
  · rw [image_univ]
    exact (csInf_le (hbelow (-K)) ⟨-1,rfl⟩).trans_lt
      (hK.2 (-K) le_rfl)
  · rw [image_univ]
    exact (csInf_le (hbelow K) ⟨1,rfl⟩).trans_lt
      (hK.1 K le_rfl)

#print axioms eventual_profile_compact_statistics_eq_whole
#print axioms eventually_profile_whole_statistics_signs

end GW.LEANFULLA
