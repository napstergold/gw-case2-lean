import GW.LEANFULLA.ProfileFiniteIntegral
import GW.LEANFULLA.ProfileCompactIntegral

/-! Compare the exact finite likelihood with a common reference path. -/

open Set

noncomputable section

namespace GW.LEANFULLA

open LEANG2 (observations sampleScore)
open private profile_path_tilt_bdd from GW.LEANFULLA.ProfileCompactIntegral

/-- A reference gap larger than twice the uniform error transfers a strict
minimum comparison to the fitted path. -/
private theorem profile_endpoint_comparison {B A : Set ℝ}
    (hB : B.Nonempty) (hA : A.Nonempty) (hsub : A ⊆ B) {f g : ℝ → ℝ}
    (hf : BddBelow (f '' B)) (hg : BddBelow (g '' B)) {δ : ℝ}
    (herr : ∀ x ∈ B, |f x - g x| ≤ δ)
    (hsign : 2*δ < sInf (g '' A) - sInf (g '' B)) :
    sInf (f '' B) < sInf (f '' A) := by
  have hfull := (abs_le.mp (profile_spatial_inf_abs_sub_le hB hf hg herr)).2
  have hhalf := (abs_le.mp (profile_spatial_inf_abs_sub_le hA
    (hf.mono (image_mono hsub)) (hg.mono (image_mono hsub)) (fun x hx => herr x (hsub hx)))).1
  linarith only [hfull,hhalf,hsign]

/-- For a bracketed exterior, uniform approximation and the two strict
reference comparisons control the full frozen likelihood gap. -/
theorem mixed_frozen_window_gap_near_path {n : ℕ} {s : LEANG1.Sample n}
    {y r R K : ℝ} (hr : 0 < r) (hR : 0 < R) (hK : 0 < K)
    {E : ℝ → ℝ} (hid : MixedFrozenWindowIdentity s y r R E)
    (hl : E (y-r*R) ≤ y+r*(-K)) (hu : y+r*K ≤ E (y+r*R))
    (f : C(LEANG4.Window R, ℝ)) (c δ : ℝ)
    (hclose : ∀ z ∈ Icc (-K) K, ∀ p ∈ Icc (-R) R,
      |sampleScore (observations s) E (y+r*z) y r R p - profilePathTilt f c z p| ≤ δ)
    (hleft : 2*δ < sInf (profilePathTilt f c (-K) '' Icc 0 R) -
      sInf (profilePathTilt f c (-K) '' Icc (-R) R))
    (hright : 2*δ < sInf (profilePathTilt f c K '' Icc (-R) 0) -
      sInf (profilePathTilt f c K '' Icc (-R) R)) :
    ∃ g : ℝ,
      frozenProfile (quantileProfileSample s) E (y-r*R) (y+r*R) none -
        frozenProfile (quantileProfileSample s) E (y-r*R) (y+r*R) (some (y,y)) =
        ((g / 2 : ℝ) : EReal) ∧
      |g - profileWindowGapIntegral R K (profilePathTilt f c)| ≤ 8*K*δ := by
  let S z p := sampleScore (observations s) E (y+r*z) y r R p
  let F := profilePathTilt f c
  have hR₀ := neg_nonpos.mpr hR.le
  have hKK := (neg_nonpos.mpr hK.le).trans hK.le
  obtain ⟨hi,hb⟩ := mixed_frozen_window_gap_integrable hr hR.le hK.le hid hl hu
  have hF (z : ℝ) := profile_path_tilt_bdd f c z
  have hB : (Icc (-R) R).Nonempty := ⟨0,hR₀,hR.le⟩
  have hL := profile_endpoint_comparison (A := Icc 0 R) hB ⟨0,le_rfl,hR.le⟩ (Icc_subset_Icc hR₀ le_rfl)
    (hb (-K)) (hF (-K)) (hclose (-K) (left_mem_Icc.mpr hKK)) hleft
  have hU := profile_endpoint_comparison (A := Icc (-R) 0) hB ⟨0,hR₀,le_rfl⟩ (Icc_subset_Icc le_rfl hR.le)
    (hb K) (hF K) (hclose K (right_mem_Icc.mpr hKK)) hright
  refine ⟨profileWindowGapIntegral R K S,?_,?_⟩
  · rw [mixed_frozen_window_gap_rescale hr hR hK hid hl hu hL hU]
    unfold profileWindowGapIntegral
    congr 1
    ring
  · exact profile_window_gap_integral_bound hR.le hK.le hi
      (profile_path_gap_integrable hR.le hK.le f c) (fun z _ => hb z) (fun z _ => hF z) hclose

/-- The common approximation squeezes the ordinary likelihood ratio
between two real values on the sign and bracketing event. -/
theorem mixed_likelihood_ratio_near_path {n : ℕ} {s : LEANG1.Sample n}
    {y r R K : ℝ} (hr : 0 < r) (hR : 0 < R) (hK : 0 < K)
    {Ffree Fpin : ℝ → ℝ} (hfreeCDF : IsCDF Ffree) (hpinCDF : IsCDF Fpin) (hpin : Fpin y = y)
    (hfreeMax : logLikelihood (likelihood (quantileProfileSample s) Ffree) =
      freeProfile (quantileProfileSample s))
    (hpinMax : logLikelihood (likelihood (quantileProfileSample s) Fpin) =
      pinnedProfile (quantileProfileSample s) y y)
    (f : C(LEANG4.Window R, ℝ)) (c δ : ℝ)
    (hgood : ∀ E ∈ ({Ffree,Fpin} : Set (ℝ → ℝ)),
      MixedFrozenWindowIdentity s y r R E ∧ E (y-r*R) ≤ y+r*(-K) ∧
        y+r*K ≤ E (y+r*R) ∧ ∀ z ∈ Icc (-K) K, ∀ p ∈ Icc (-R) R,
          |sampleScore (observations s) E (y+r*z) y r R p - profilePathTilt f c z p| ≤ δ)
    (hleft : 2*δ < sInf (profilePathTilt f c (-K) '' Icc 0 R) -
      sInf (profilePathTilt f c (-K) '' Icc (-R) R))
    (hright : 2*δ < sInf (profilePathTilt f c K '' Icc (-R) 0) -
      sInf (profilePathTilt f c K '' Icc (-R) R)) :
    let G := profileWindowGapIntegral R K (profilePathTilt f c)
    (↑(G - 8*K*δ) : EReal) ≤ likelihoodRatio (quantileProfileSample s) y y ∧
      likelihoodRatio (quantileProfileSample s) y y ≤ (↑(G + 8*K*δ) : EReal) := by
  let G := profileWindowGapIntegral R K (profilePathTilt f c)
  obtain ⟨hidF,hlF,huF,hsF⟩ := hgood Ffree (by simp)
  obtain ⟨hidP,hlP,huP,hsP⟩ := hgood Fpin (by simp)
  obtain ⟨gF,heF,hgF⟩ := mixed_frozen_window_gap_near_path hr hR hK hidF hlF huF
    f c δ hsF hleft hright
  obtain ⟨gP,heP,hgP⟩ := mixed_frozen_window_gap_near_path hr hR hK hidP hlP huP
    f c δ hsP hleft hright
  obtain ⟨hlo,hhi⟩ := likelihoodRatio_frozen_sandwich (l := y-r*R) (u := y+r*R)
    (quantileProfileSample s) hfreeCDF hfreeMax hpinCDF hpin hpinMax
  rw [heP,← EReal.coe_add,show gP/2+gP/2 = gP by ring] at hlo
  rw [heF,← EReal.coe_add,show gF/2+gF/2 = gF by ring] at hhi
  have hgl : G - 8*K*δ ≤ gP := by
    dsimp only [G]
    linarith only [(abs_le.mp hgP).1]
  have hgu : gF ≤ G + 8*K*δ := by
    dsimp only [G]
    linarith only [(abs_le.mp hgF).2]
  exact ⟨(EReal.coe_le_coe_iff.mpr hgl).trans hlo,hhi.trans (EReal.coe_le_coe_iff.mpr hgu)⟩

#print axioms mixed_frozen_window_gap_near_path
#print axioms mixed_likelihood_ratio_near_path

end GW.LEANFULLA
