import GW.LEANFULLA.ProfileSpatialGap
import GW.LEANFULLA.ProfileLikelihoodEvent

/-! Change to the quantile spatial and level coordinates in the finite gap. -/

open Set MeasureTheory
open scoped Interval

noncomputable section

namespace GW.LEANFULLA

open LEANG2 (observations sampleScore)
open LEANSW (Mark)
open private profile_vector_split_window_ends from GW.LEANFULLA.ProfileWindowMin
open private profile_vector_split_le from GW.LEANFULLA.ProfileContracted
open private retained_mark_score_antitone from GW.LEANFULLA.ProfileFullBand

private theorem profile_affine_image_Icc {r : ℝ} (hr : 0 < r) (y a b : ℝ) :
    (fun x : ℝ => y+r*x) '' Icc a b = Icc (y+r*a) (y+r*b) := by
  ext x
  constructor
  · rintro ⟨p,⟨hpa,hpb⟩,rfl⟩
    exact ⟨add_le_add_left (mul_le_mul_of_nonneg_left hpa hr.le) y,
      add_le_add_left (mul_le_mul_of_nonneg_left hpb hr.le) y⟩
  · intro hx
    refine ⟨(x-y)/r,⟨(le_div_iff₀ hr).mpr ?_,(div_le_iff₀ hr).mpr ?_⟩,?_⟩
    · have h := hx.1
      linarith only [h]
    · have h := hx.2
      linarith only [h]
    · field_simp [hr.ne']

/-- The minimum on each closed half and on the full window is preserved
by the increasing affine change of spatial coordinates. -/
theorem profile_scaled_prefix_minima {N : ℕ} {T : Fin N → ℝ} (ht : StrictMono T)
    {y r R z : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hw : ∀ i, T i ∈ Ioo (y-r*R) (y+r*R))
    {score : ℕ → ℝ → ℝ} {cu cp : ℕ}
    (hu : IsLeastProfileSplit score (y+r*z) (Finset.range (N+1)) cu)
    (hp : IsLeastProfileSplit score (y+r*z)
      (pinnedProfileCuts (Finset.range (N+1)) (profileVectorSplit T y) y (y+r*z)) cp) :
    let S (p : ℝ) := r*profilePrefix score (y+r*z) (profileVectorSplit T (y+r*p))
    sInf (S '' Icc (-R) R) = r*profilePrefix score (y+r*z) cu ∧
      sInf (S '' profileHalfWindow R z) = r*profilePrefix score (y+r*z) cp := by
  let F (x : ℝ) := r*profilePrefix score (y+r*z) (profileVectorSplit T x)
  have hpin : y ∈ Icc (y-r*R) (y+r*R) := by constructor <;> linarith [mul_nonneg hr.le hR]
  obtain ⟨hu',hp'⟩ := profile_window_minima_eq ht hpin hw hr.le hu hp
  have hA (a b : ℝ) :
      (fun p : ℝ => F (y+r*p)) '' Icc a b = F '' Icc (y+r*a) (y+r*b) := by
    rw [← image_image,profile_affine_image_Icc hr]
  have hminus : y+r*(-R) = y-r*R := by ring
  have hsgn : y+r*z < y ↔ z < 0 := by
    constructor
    · intro h
      by_contra! hz
      linarith only [h,mul_nonneg hr.le hz]
    · intro hz
      linarith only [mul_neg_of_pos_of_neg hr hz]
  change sInf ((fun p : ℝ => F (y+r*p)) '' Icc (-R) R) = _ ∧
    sInf ((fun p : ℝ => F (y+r*p)) '' profileHalfWindow R z) = _
  refine ⟨by simpa only [hA,hminus] using hu',?_⟩
  by_cases hz : z < 0
  · simpa only [profileHalfWindow,if_pos hz,hA,hminus,mul_zero,add_zero]
      using (by simpa only [if_pos (hsgn.mpr hz)] using hp' :
        sInf (F '' Icc (y-r*R) y) = _)
  · simpa only [profileHalfWindow,if_neg hz,hA,mul_zero,add_zero]
      using (by simpa only [if_neg (hsgn.not.mpr hz)] using hp' :
        sInf (F '' Icc y (y+r*R)) = _)

/-- If the full minimum is strictly lower than the opposite half's
infimum, a free minimizing split belongs to the required half. -/
theorem profile_scaled_endpoint_split {N : ℕ} {T : Fin N → ℝ} (ht : StrictMono T)
    {y r R v : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hw : ∀ i, T i ∈ Ioo (y-r*R) (y+r*R))
    {score : ℕ → ℝ → ℝ} {cu : ℕ}
    (hu : IsLeastProfileSplit score v (Finset.range (N+1)) cu) :
    let S (p : ℝ) := r*profilePrefix score v (profileVectorSplit T (y+r*p))
    (sInf (S '' Icc (-R) R) < sInf (S '' Icc 0 R) → cu ≤ profileVectorSplit T y) ∧
      (sInf (S '' Icc (-R) R) < sInf (S '' Icc (-R) 0) → profileVectorSplit T y ≤ cu) := by
  let F (p : ℝ) := r*profilePrefix score v (profileVectorSplit T p)
  have hleft : y-r*R ≤ y := by linarith [mul_nonneg hr.le hR]
  have hright : y ≤ y+r*R := by linarith [mul_nonneg hr.le hR]
  obtain ⟨ha,hb⟩ := profile_vector_split_window_ends ht.monotone hw
  have hA (a b : ℝ) :
      (fun p : ℝ => F (y+r*p)) '' Icc a b = F '' Icc (y+r*a) (y+r*b) := by
    rw [← image_image,profile_affine_image_Icc hr]
  have hminus : y+r*(-R) = y-r*R := by ring
  have hcut : ((Finset.range (N+1) : Finset ℕ) : Set ℕ) =
      Icc (profileVectorSplit T (y-r*R)) (profileVectorSplit T (y+r*R)) := by
    simp [ha,hb,Set.ext_iff,Nat.lt_succ_iff]
  have hfull := profile_prefix_spatial_inf ht (hleft.trans hright) hr.le hu hcut
  have hlow (a b : ℝ) : BddBelow (F '' Icc a b) := by
    refine ⟨r*profilePrefix score v cu,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have hmem : profileVectorSplit T p ∈ (Finset.range (N+1) : Finset ℕ) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (profile_vector_split_le T p))
    exact mul_le_mul_of_nonneg_left (hu.2.1 _ hmem) hr.le
  have hop (a b : ℝ) (hab : a ≤ b)
      (hc : cu ∈ Icc (profileVectorSplit T a) (profileVectorSplit T b)) :
      sInf (F '' Icc a b) ≤ r*profilePrefix score v cu := by
    rw [← profile_vector_split_image ht hab] at hc
    obtain ⟨p,hp,hp'⟩ := hc
    exact csInf_le (hlow a b) ⟨p,hp,by simp only [F,hp']⟩
  let S (p : ℝ) := F (y+r*p)
  change (sInf (S '' Icc (-R) R) < sInf (S '' Icc 0 R) → cu ≤ profileVectorSplit T y) ∧
    (sInf (S '' Icc (-R) R) < sInf (S '' Icc (-R) 0) → profileVectorSplit T y ≤ cu)
  change sInf (F '' Icc (y-r*R) (y+r*R)) = r*profilePrefix score v cu at hfull
  simp only [S,hA,hminus,mul_zero,add_zero,hfull]
  have hcu := Nat.le_of_lt_succ (Finset.mem_range.mp hu.1)
  refine ⟨fun h => le_of_not_gt fun hc => (not_le_of_gt h) ?_,
    fun h => le_of_not_gt fun hc => (not_le_of_gt h) ?_⟩
  · exact hop y (y+r*R) hright ⟨hc.le,hb.symm ▸ hcu⟩
  · exact hop (y-r*R) y hleft ⟨ha.symm ▸ Nat.zero_le cu,hc.le⟩

private theorem profile_integral_subband {f : ℝ → ℝ} {a b l u : ℝ}
    (hal : a ≤ l) (hlu : l ≤ u) (hub : u ≤ b)
    (hz : ∀ v ∈ Icc a b, v ≤ l ∨ u ≤ v → f v = 0) :
    (∫ v in a..b, f v) = ∫ v in l..u, f v := by
  rw [intervalIntegral.integral_of_le (hal.trans (hlu.trans hub)),intervalIntegral.integral_of_le hlu]
  have hsub : Ioc l u ⊆ Ioc a b := Ioc_subset_Ioc hal hub
  calc
    (∫ v in Ioc a b, f v) = ∫ v in Ioc a b, (Ioc l u).indicator f v := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro v hv
      by_cases h : v ∈ Ioc l u
      · simp only [indicator_of_mem h]
      · rw [indicator_of_not_mem h]
        apply hz v ⟨hv.1.le,hv.2⟩
        by_cases h' : v ≤ l
        · exact Or.inl h'
        · exact Or.inr (le_of_not_ge fun h'' => h ⟨lt_of_not_ge h',h''⟩)
    _ = _ := by
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,Measure.restrict_restrict
        measurableSet_Ioc,inter_eq_left.mpr hsub]

/-- After the opposite-half comparisons at the two trial levels, the
finite gap is exactly the rescaled integral over the bounded level band. -/
theorem mixed_frozen_window_gap_rescale {n : ℕ} {s : LEANG1.Sample n}
    {y r R K : ℝ} (hr : 0 < r) (hR : 0 < R) (hK : 0 < K)
    {E : ℝ → ℝ} (hid : MixedFrozenWindowIdentity s y r R E)
    (hl : E (y-r*R) ≤ y+r*(-K)) (hu : y+r*K ≤ E (y+r*R))
    (hleft : let S p := sampleScore (observations s) E (y+r*(-K)) y r R p
      sInf (S '' Icc (-R) R) < sInf (S '' Icc 0 R))
    (hright : let S p := sampleScore (observations s) E (y+r*K) y r R p
      sInf (S '' Icc (-R) R) < sInf (S '' Icc (-R) 0)) :
    frozenProfile (quantileProfileSample s) E (y-r*R) (y+r*R) none -
      frozenProfile (quantileProfileSample s) E (y-r*R) (y+r*R) (some (y,y)) =
      ((∫ z in -K..K, profileSpatialGap R
        (fun z p => sampleScore (observations s) E (y+r*z) y r R p) z) : ℝ) := by
  obtain ⟨N,T,m,cu,cp,ht,hw,hpos,hscore,hcu,hcp,hgap⟩ := hid
  let a := E (y-r*R)
  let b := E (y+r*R)
  let l := y+r*(-K)
  let u := y+r*K
  let q := profileNatScore (fun i => (m i).score)
  let d (v : ℝ) := profilePrefix q v (cp v) - profilePrefix q v (cu v)
  let S z p := sampleScore (observations s) E (y+r*z) y r R p
  have hlp : l < y := by dsimp only [l]; nlinarith [mul_pos hr hK]
  have hup : y ≤ u := by dsimp only [u]; linarith [mul_pos hr hK]
  have hlu := hlp.le.trans hup
  have hl' : l ∈ Icc a b := ⟨hl,hlu.trans hu⟩
  have hu' : u ∈ Icc a b := ⟨hl.trans hlu,hu⟩
  have hcutl := (profile_scaled_endpoint_split ht hr hR.le (fun i => (hw i).1) (hcu l hl')).1
  have hcutu := (profile_scaled_endpoint_split ht hr hR.le (fun i => (hw i).1) (hcu u hu')).2
  have hleft' := hcutl (by simpa only [hscore] using hleft)
  have hright' := hcutu (by simpa only [hscore] using hright)
  have hanti (i : ℕ) : AntitoneOn (q i) (Icc a b) := by
    by_cases hi : i < N
    · intro v hv w hw hvw
      simp only [q,profileNatScore,dif_pos hi]
      exact retained_mark_score_antitone (m ⟨i,hi⟩) (hl.trans (hlu.trans hu)) (hpos ⟨i,hi⟩) hv hw hvw
    · simp [q,profileNatScore,hi,AntitoneOn]
  have hzero (v : ℝ) (hv : v ∈ Icc a b) (hout : v ≤ l ∨ u ≤ v) : d v = 0 :=
    sub_eq_zero.mpr (profile_prefix_eq_outside hanti hv hl' hu' hlp hup
      (hcu v hv) (hcp v hv) (hcu l hl') hleft' (hcu u hu') hright' hout).symm
  have hchange (z : ℝ) (hz : z ∈ Icc (-K) K) : profileSpatialGap R S z = r*d (y+r*z) := by
    have hzlo := add_le_add_left (mul_le_mul_of_nonneg_left hz.1 hr.le) y
    have hzhi := add_le_add_left (mul_le_mul_of_nonneg_left hz.2 hr.le) y
    have hv : y+r*z ∈ Icc a b := ⟨hl.trans hzlo,hzhi.trans hu⟩
    obtain ⟨hfree,hpin⟩ := profile_scaled_prefix_minima ht hr hR.le (fun i => (hw i).1)
      (hcu _ hv) (hcp _ hv)
    simp only [profileSpatialGap,S,hscore,hfree,hpin,d,q,mul_sub]
  have hval : (∫ v in a..b, d v) = ∫ z in -K..K, profileSpatialGap R S z := by
    rw [profile_integral_subband hl hlu hu hzero]
    symm
    calc
      (∫ z in -K..K, profileSpatialGap R S z) = ∫ z in -K..K, r*d (y+r*z) := by
        apply intervalIntegral.integral_congr
        simpa only [uIcc_of_le ((neg_nonpos.mpr hK.le).trans hK.le)] using hchange
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,← smul_eq_mul,
          intervalIntegral.smul_integral_comp_add_mul]
  exact hgap.trans (congrArg (fun v : ℝ => (v : EReal)) hval)

#print axioms profile_scaled_prefix_minima
#print axioms profile_scaled_endpoint_split
#print axioms mixed_frozen_window_gap_rescale

end GW.LEANFULLA
