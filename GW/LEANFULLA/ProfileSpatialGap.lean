import GW.LEANFULLA.ProfileWindowMin

/-! Spatial minima and integrated gaps on a fixed window. -/

open Set MeasureTheory
open scoped Interval NNReal

noncomputable section

namespace GW.LEANFULLA

/-- Both halves contain the spatial split at zero. The value at the single
trial level zero is taken from the right half. -/
def profileHalfWindow (R z : ℝ) : Set ℝ :=
  if z < 0 then Icc (-R) 0 else Icc 0 R

def profileSpatialGap (R : ℝ) (S : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  sInf ((S z) '' profileHalfWindow R z) - sInf ((S z) '' Icc (-R) R)

def profileWindowGapIntegral (R K : ℝ) (S : ℝ → ℝ → ℝ) : ℝ :=
  2 * ∫ z in -K..K, profileSpatialGap R S z

theorem profile_half_window_subset {R : ℝ} (hR : 0 ≤ R) (z : ℝ) :
    profileHalfWindow R z ⊆ Icc (-R) R := by
  unfold profileHalfWindow
  split
  · exact Icc_subset_Icc le_rfl hR
  · exact Icc_subset_Icc (neg_nonpos.mpr hR) le_rfl

theorem profile_half_window_nonempty {R : ℝ} (hR : 0 ≤ R) (z : ℝ) :
    (profileHalfWindow R z).Nonempty := by
  use 0
  unfold profileHalfWindow
  split
  · exact right_mem_Icc.mpr (neg_nonpos.mpr hR)
  · exact left_mem_Icc.mpr hR

/-- On any common nonempty set, the difference between infima is
bounded by the pointwise uniform error. -/
theorem profile_spatial_inf_abs_sub_le {A : Set ℝ} (hA : A.Nonempty) {f g : ℝ → ℝ}
    (hf : BddBelow (f '' A)) (hg : BddBelow (g '' A))
    {δ : ℝ} (h : ∀ x ∈ A, |f x - g x| ≤ δ) :
    |sInf (f '' A) - sInf (g '' A)| ≤ δ := by
  have bound {u v : ℝ → ℝ} (hu : BddBelow (u '' A))
      (hle : ∀ x ∈ A, u x - v x ≤ δ) :
      sInf (u '' A) - δ ≤ sInf (v '' A) := by
    apply le_csInf (hA.image v)
    rintro _ ⟨x,hx,rfl⟩
    have hmin := csInf_le hu (mem_image_of_mem u hx)
    linarith only [hmin,hle x hx]
  have hfg := bound hf (fun x hx => (abs_le.mp (h x hx)).2)
  have hgf := bound (v := f) hg (fun x hx => by linarith only [(abs_le.mp (h x hx)).1])
  exact abs_le.mpr ⟨by linarith only [hgf],by linarith only [hfg]⟩

theorem profile_spatial_gap_abs_sub_le {R z δ : ℝ} (hR : 0 ≤ R)
    {S T : ℝ → ℝ → ℝ}
    (hS : BddBelow ((S z) '' Icc (-R) R))
    (hT : BddBelow ((T z) '' Icc (-R) R))
    (h : ∀ x ∈ Icc (-R) R, |S z x - T z x| ≤ δ) :
    |profileSpatialGap R S z - profileSpatialGap R T z| ≤ 2*δ := by
  have hw : (Icc (-R) R).Nonempty := ⟨0,neg_nonpos.mpr hR,hR⟩
  have hs := profile_half_window_subset hR z
  have hhalf := profile_spatial_inf_abs_sub_le (profile_half_window_nonempty hR z)
    (hS.mono (image_mono hs)) (hT.mono (image_mono hs)) (fun x hx => h x (hs hx))
  have hfull := profile_spatial_inf_abs_sub_le hw hS hT h
  unfold profileSpatialGap
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add hhalf hfull).trans_eq (by ring))

/-- This is the uniform bound in S20, with the factor of two from the
likelihood ratio included. -/
theorem profile_window_gap_integral_bound {R K δ : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    {S T : ℝ → ℝ → ℝ}
    (hSi : IntervalIntegrable (profileSpatialGap R S) volume (-K) K)
    (hTi : IntervalIntegrable (profileSpatialGap R T) volume (-K) K)
    (hS : ∀ z ∈ Icc (-K) K, BddBelow ((S z) '' Icc (-R) R))
    (hT : ∀ z ∈ Icc (-K) K, BddBelow ((T z) '' Icc (-R) R))
    (h : ∀ z ∈ Icc (-K) K, ∀ x ∈ Icc (-R) R, |S z x - T z x| ≤ δ) :
    |profileWindowGapIntegral R K S - profileWindowGapIntegral R K T| ≤ 8*K*δ := by
  have hKK : -K ≤ K := (neg_nonpos.mpr hK).trans hK
  have hb : |∫ z in -K..K, (profileSpatialGap R S z - profileSpatialGap R T z)| ≤
      (2*δ)*|K - (-K)| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro z hz
    rw [Real.norm_eq_abs, uIoc_of_le hKK] at *
    have hz' := Ioc_subset_Icc_self hz
    exact profile_spatial_gap_abs_sub_le hR (hS z hz') (hT z hz') (h z hz')
  unfold profileWindowGapIntegral
  rw [← mul_sub,abs_mul,abs_of_pos two_pos,← intervalIntegral.integral_sub hSi hTi]
  have hlen : 0 ≤ K - (-K) := sub_nonneg.mpr hKK
  rw [abs_of_nonneg hlen] at hb
  calc
    _ ≤ 2*((2*δ)*(K - (-K))) := mul_le_mul_of_nonneg_left hb two_pos.le
    _ = 8*K*δ := by ring

/-- The gap is integrable if the three minima are continuous in the
trial level. The choice of half can jump at zero. -/
theorem profile_spatial_gap_intervalIntegrable {R K : ℝ} (hK : 0 ≤ K)
    {S : ℝ → ℝ → ℝ}
    (hfull : ContinuousOn (fun z => sInf (S z '' Icc (-R) R)) (Icc (-K) K))
    (hleft : ContinuousOn (fun z => sInf (S z '' Icc (-R) 0)) (Icc (-K) K))
    (hright : ContinuousOn (fun z => sInf (S z '' Icc 0 R)) (Icc (-K) K)) :
    IntervalIntegrable (profileSpatialGap R S) volume (-K) K := by
  let L z := sInf (S z '' Icc (-R) 0)
  let U z := sInf (S z '' Icc 0 R)
  let F z := sInf (S z '' Icc (-R) R)
  have hKK : -K ≤ K := (neg_nonpos.mpr hK).trans hK
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hKK]
  have hIntL : Integrable L (volume.restrict (Ioc (-K) K)) :=
    (hleft.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hIntU : Integrable U (volume.restrict (Ioc (-K) K)) :=
    (hright.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hIntF : Integrable F (volume.restrict (Ioc (-K) K)) :=
    (hfull.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hpiece := Integrable.piecewise (s := Iio (0 : ℝ)) measurableSet_Iio
    (hIntL.integrableOn (s := Iio 0)) (hIntU.integrableOn (s := (Iio 0)ᶜ))
  have heq : profileSpatialGap R S = fun z => (Iio 0).piecewise L U z - F z := by
    funext z
    by_cases hz : z < 0
    · simp only [profileSpatialGap,profileHalfWindow,Set.piecewise,mem_Iio,if_pos hz,L,F]
    · simp only [profileSpatialGap,profileHalfWindow,Set.piecewise,mem_Iio,if_neg hz,U,F]
  exact heq.symm ▸ hpiece.sub hIntF

/-- An affine level tilt of a path bounded below has minima that are
Lipschitz in the level wherever the spatial coefficient is bounded. -/
theorem profile_tilted_inf_lipschitz {A : Set ℝ} (hA : A.Nonempty)
    {f slope : ℝ → ℝ} (hf : BddBelow (f '' A)) {C : ℝ≥0}
    (hC : ∀ x ∈ A, |slope x| ≤ C) :
    LipschitzWith C (fun z => sInf ((fun x => f x - z*slope x) '' A)) := by
  have hb (z : ℝ) : BddBelow ((fun x => f x - z*slope x) '' A) := by
    obtain ⟨L,hL⟩ := hf
    refine ⟨L - |z| * C,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hprod : z*slope x ≤ |z| * C := calc
      _ ≤ |z*slope x| := le_abs_self _
      _ = |z| * |slope x| := abs_mul _ _
      _ ≤ |z| * C := mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg _)
    have hl := hL (mem_image_of_mem f hx)
    change L - |z| * (C : ℝ) ≤ f x - z*slope x
    linarith only [hprod,hl]
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Real.dist_eq,Real.dist_eq]
  apply profile_spatial_inf_abs_sub_le hA (hb z) (hb w)
  intro x hx
  rw [show f x-z*slope x-(f x-w*slope x) = slope x*(w-z) by ring,abs_mul,abs_sub_comm w z]
  exact mul_le_mul_of_nonneg_right (hC x hx) (abs_nonneg _)

theorem profile_tilted_gap_intervalIntegrable {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    {f slope : ℝ → ℝ} (hf : BddBelow (f '' Icc (-R) R)) {C : ℝ≥0}
    (hC : ∀ x ∈ Icc (-R) R, |slope x| ≤ C) :
    IntervalIntegrable (profileSpatialGap R (fun z x => f x-z*slope x)) volume (-K) K := by
  have hcont {A : Set ℝ} (hA : A.Nonempty) (hsub : A ⊆ Icc (-R) R) :
      Continuous (fun z => sInf ((fun x => f x - z*slope x) '' A)) :=
    (profile_tilted_inf_lipschitz hA (hf.mono (image_mono hsub)) (fun x hx => hC x (hsub hx))).continuous
  have hLR : -R ≤ 0 := neg_nonpos.mpr hR
  apply profile_spatial_gap_intervalIntegrable hK
  · exact (hcont (A := Icc (-R) R) ⟨0,hLR,hR⟩ Subset.rfl).continuousOn
  · exact (hcont (A := Icc (-R) 0) ⟨0,hLR,le_rfl⟩ (Icc_subset_Icc le_rfl hR)).continuousOn
  · exact (hcont (A := Icc 0 R) ⟨0,le_rfl,hR⟩ (Icc_subset_Icc hLR le_rfl)).continuousOn

#print axioms profile_half_window_subset
#print axioms profile_half_window_nonempty
#print axioms profile_spatial_inf_abs_sub_le
#print axioms profile_spatial_gap_abs_sub_le
#print axioms profile_window_gap_integral_bound
#print axioms profile_spatial_gap_intervalIntegrable
#print axioms profile_tilted_inf_lipschitz
#print axioms profile_tilted_gap_intervalIntegrable

end GW.LEANFULLA
