import GW.LEANFULLA.ProfileRescaledGap

/-! The finite minimum-gap functional is integrable on every bracketed band. -/

open Set MeasureTheory

noncomputable section

namespace GW.LEANFULLA

open LEANG2 (observations sampleScore)
open private profile_affine_image_Icc from GW.LEANFULLA.ProfileRescaledGap
open private retained_mark_score_continuous from GW.LEANFULLA.ProfileFullBand

/-- A spatial interval gives a fixed finite set of split indices. This
remains true when one or both endpoints are sample coordinates. -/
private theorem profile_scaled_image {N : ℕ} {T : Fin N → ℝ} (ht : StrictMono T)
    {r : ℝ} (hr : 0 < r) (y : ℝ) {a b : ℝ} (hab : a ≤ b) (g : ℕ → ℝ) :
    (fun p : ℝ => g (profileVectorSplit T (y+r*p))) '' Icc a b =
      g '' ((Finset.Icc (profileVectorSplit T (y+r*a)) (profileVectorSplit T (y+r*b))) : Set ℕ) := by
  have hcomp : (fun p : ℝ => g (profileVectorSplit T (y+r*p))) '' Icc a b =
      g '' (profileVectorSplit T '' ((fun p : ℝ => y+r*p) '' Icc a b)) := by
    simp only [image_image]
  rw [hcomp,profile_affine_image_Icc hr,
    profile_vector_split_image ht (add_le_add_left (mul_le_mul_of_nonneg_left hab hr.le) y),
    Finset.coe_Icc]

theorem mixed_frozen_window_gap_integrable {n : ℕ} {s : LEANG1.Sample n}
    {y r R K : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hK : 0 ≤ K)
    {E : ℝ → ℝ} (hid : MixedFrozenWindowIdentity s y r R E)
    (hl : E (y-r*R) ≤ y+r*(-K)) (hu : y+r*K ≤ E (y+r*R)) :
    let S z p := sampleScore (observations s) E (y+r*z) y r R p
    IntervalIntegrable (profileSpatialGap R S) volume (-K) K ∧
      ∀ z : ℝ, BddBelow (S z '' Icc (-R) R) := by
  obtain ⟨N,T,m,cu,cp,ht,hw,hpos,hscore,hcu,hcp,hgap⟩ := hid
  let S z p := sampleScore (observations s) E (y+r*z) y r R p
  let q := profileNatScore (fun i => (m i).score)
  let G (k : ℕ) (z : ℝ) := r*profilePrefix q (y+r*z) k
  have himage {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
      S z '' Icc a b = (fun k => G k z) ''
        ((Finset.Icc (profileVectorSplit T (y+r*a)) (profileVectorSplit T (y+r*b))) : Set ℕ) := by
    simpa only [S,hscore,G,q] using profile_scaled_image ht hr y hab (fun k => G k z)
  have hv : MapsTo (fun z : ℝ => y+r*z) (Icc (-K) K) (Icc (E (y-r*R)) (E (y+r*R))) := by
    intro z hz
    exact ⟨hl.trans (add_le_add_left (mul_le_mul_of_nonneg_left hz.1 hr.le) y),
      (add_le_add_left (mul_le_mul_of_nonneg_left hz.2 hr.le) y).trans hu⟩
  have hq (i : ℕ) : ContinuousOn (q i) (Icc (E (y-r*R)) (E (y+r*R))) := by
    by_cases hi : i < N
    · have he : q i = (m ⟨i,hi⟩).score := by
        funext v
        simp only [q,profileNatScore,dif_pos hi]
      rw [he]
      exact retained_mark_score_continuous (m ⟨i,hi⟩) (hpos ⟨i,hi⟩)
    · have he : q i = fun _ => 0 := by
        funext v
        simp only [q,profileNatScore,dif_neg hi]
      rw [he]
      exact continuousOn_const
  have hG (k : ℕ) : ContinuousOn (G k) (Icc (-K) K) := by
    have hpre : ContinuousOn (fun v => profilePrefix q v k)
        (Icc (E (y-r*R)) (E (y+r*R))) :=
      continuousOn_finset_sum _ (fun i _ => hq i)
    exact continuousOn_const.mul
      (hpre.comp (show Continuous (fun z : ℝ => y+r*z) by fun_prop).continuousOn hv)
  have hc {a b : ℝ} (hab : a ≤ b) :
      ContinuousOn (fun z => sInf (S z '' Icc a b)) (Icc (-K) K) := by
    let cuts := Finset.Icc (profileVectorSplit T (y+r*a)) (profileVectorSplit T (y+r*b))
    have he : cuts.Nonempty := Finset.nonempty_Icc.mpr (profile_vector_split_mono ht.monotone
      (add_le_add_left (mul_le_mul_of_nonneg_left hab hr.le) y))
    have hv (z : ℝ) : sInf (S z '' Icc a b) = cuts.inf' he (fun k => G k z) := by
      rw [himage hab z]
      have hne : (cuts : Set ℕ).Nonempty := Finset.coe_nonempty.mpr he
      have hb := ((cuts.finite_toSet).image (fun k => G k z)).bddBelow
      apply le_antisymm
      · exact Finset.le_inf' he _ fun k hk => csInf_le hb ⟨k,hk,rfl⟩
      · apply le_csInf (hne.image (fun k => G k z))
        rintro _ ⟨k,hk,rfl⟩
        exact Finset.inf'_le _ hk
    simpa only [hv] using (ContinuousOn.finset_inf'_apply he (fun k _ => hG k))
  have hR₀ := neg_nonpos.mpr hR
  have hRR := hR₀.trans hR
  refine ⟨profile_spatial_gap_intervalIntegrable hK (hc hRR) (hc hR₀) (hc hR),fun z => ?_⟩
  rw [himage hRR z]
  exact ((Finset.finite_toSet _).image _).bddBelow

#print axioms mixed_frozen_window_gap_integrable

end GW.LEANFULLA
