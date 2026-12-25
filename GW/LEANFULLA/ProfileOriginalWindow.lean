import GW.LEANFULLA.ProfileCommonWindow
import GW.LEANFULLA.ProfileGapComparison
import GW.LEANFULLA.ProfileAttainment

/-! The likelihood squeeze on the original sample. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANJ4A
open LEANG3 (Except)
open LEANG2 (observations sampleScore)
open private isCDF_comp logLikelihood_le_iff from GW.LEANFULLA.Experiment
open private likelihood_pullback_clock from GW.LEANFULLA.ProfileClock
open private monotone_logLikelihood from GW.LEANFULLA.ProfileAttainment
open private scale_pos from GW.LEANJ2.SecondMoment

private theorem profile_optimizer_pair {a b t : ℝ} {n : ℕ} (w : Sample a b n)
    (ht : t ∈ Ioo a b) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hν : SmoothEventLaw a b ν f)
    (hH : StrictMonoOn (cdf ν) (Ioo a b)) (hI : MapsTo (cdf ν) (Ioo a b) (Ioo 0 1))
    (e : ℝ ≃o ℝ) (he : EqOn e (cdf ν) (Icc a b))
    {s : LEANG1.Sample n} (hs : LEANG1.reduce ∘ s = quantileOccupied hH hI ∘ w) :
    let y := cdf ν t
    let q := quantileProfileSample s
    ∃ Ffree Fpin,
      Ffree ∈ maximizingFits reducedLikelihood (LEANG1.reduce ∘ s) ∧
      IsCDF Fpin ∧ Fpin y = y ∧
      (∀ G, IsCDF G → G y = y →
        reducedLikelihood (LEANG1.reduce ∘ s) G ≤ reducedLikelihood (LEANG1.reduce ∘ s) Fpin) ∧
      logLikelihood (likelihood q Ffree) = freeProfile q ∧
      logLikelihood (likelihood q Fpin) = pinnedProfile q y y := by
  intro y q
  have hy : y ∈ Ioo 0 1 := hI ht
  obtain ⟨Ffree,hfree⟩ := maximizingFits_nonempty zero_lt_one q
  obtain ⟨Fpin,hpin,hpiny,hplog⟩ := pinnedProfile_attains q hy (Ioo_subset_Icc_self hy)
  have hfree' : Ffree ∈ maximizingFits reducedLikelihood (LEANG1.reduce ∘ s) := hfree
  have hsup : logLikelihood (likelihood q Ffree) = freeProfile q := by
    unfold freeProfile
    exact le_antisymm (le_iSup_of_le ⟨Ffree,hfree.1⟩ le_rfl)
      (iSup_le fun G => monotone_logLikelihood (hfree.2 G G.property))
  let T := cdf ν ∘ e.symm
  have hT : IsCDF T := isCDF_comp
    ⟨monotone_cdf ν,(cdf ν).right_continuous,tendsto_cdf_atBot ν,tendsto_cdf_atTop ν⟩ e.symm
  have hTy : T y = y := by
    change T (cdf ν t) = cdf ν t
    calc
      T (cdf ν t) = T (e t) := congrArg T (he (Ioo_subset_Icc_self ht)).symm
      _ = cdf ν t := by simp [T]
  have hposT : 0 < likelihood q T := by
    rw [quantileProfileSample_likelihood,hs,← likelihood_pullback_clock e
      (he.mono Ioo_subset_Icc_self) hH hI w T]
    have hcomp : T ∘ e = cdf ν := by funext x; simp [T]
    rw [hcomp]
    exact likelihood_truth_pos (ht.1.trans ht.2) hν w
  have hpinMaxLog (G : ℝ → ℝ) (hG : IsCDF G) (hGy : G y = y) :
      logLikelihood (likelihood q G) ≤ logLikelihood (likelihood q Fpin) := by
    rw [hplog]
    exact le_iSup_of_le ⟨G,hG,hGy⟩ le_rfl
  have hposF : 0 < likelihood q Fpin := by
    by_cases hp : 0 < likelihood q Fpin
    · exact hp
    · have hl := hpinMaxLog T hT hTy
      rw [logLikelihood,if_pos hposT,logLikelihood,if_neg hp] at hl
      exact (EReal.coe_ne_bot _ (le_bot_iff.mp hl)).elim
  exact ⟨Ffree,Fpin,hfree',hpin,hpiny,
    fun G hG hGy => (logLikelihood_le_iff hposF).mp (hpinMaxLog G hG hGy),hsup,hplog⟩

set_option maxHeartbeats 700000 in
/-- Away from a common model exception, a close reference path with strict
endpoint comparisons approximates the original likelihood ratio. -/
theorem eventual_mixed_profile_original_window {a b t : ℝ} (ht : t ∈ Ioo a b)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f s₀ s₁ : ℝ → ℝ}
    (hν : SmoothEventLaw a b ν f) {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {J : ℝ × ℝ → ℝ} (hd : SmoothMixedDesign η (cdf ν) s₀ s₁ J)
    (hJ : 0 < J (cdf ν t,cdf ν t))
    (hH : StrictMonoOn (cdf ν) (Ioo a b)) (hI : MapsTo (cdf ν) (Ioo a b) (Ioo 0 1))
    {K ξ ε : ℝ} (hK : 0 < K) (hξ : 0 < ξ) (hε : 0 < ε) :
    let y := cdf ν t
    let c := 2*J (y,y)/3
    ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw η ν n) (ENNReal.ofReal ε) (fun w =>
        ∀ F : C(LEANG4.Window (R : ℝ), ℝ),
          (∀ p : LEANG4.Window (R : ℝ),
            dist (F p) (mixedOracleWindow y (5/12) 0 R n (quantileOccupied hH hI ∘ w) p) ≤ ξ) →
          let S := profileCompactStatistics (R := (R : ℝ)) K c F
          4*ξ < S.2.1 → 4*ξ < S.2.2 →
            (↑(S.1 - 8*K*(2*ξ)) : EReal) ≤ likelihoodRatio w t y ∧
            likelihoodRatio w t y ≤ (↑(S.1 + 8*K*(2*ξ)) : EReal)) := by
  intro y c
  have hm : Measurable (cdf ν) := (monotone_cdf ν).measurable
  obtain ⟨e,he⟩ := orderIso_clock (ht.1.trans ht.2) hν
  have hwin := eventual_mixed_profile_common_window hm hH hI hd (hI ht) hJ hK hξ hε
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hwin,
    eventually_gt_atTop (0 : ℕ)] with R hR hR₀
  filter_upwards [hR,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hn hn₀
  let row (w : Sample a b n) := quantileOccupied hH hI ∘ w
  have hrow : Measurable row := measurable_pi_lambda _ fun i =>
    (measurable_quantileOccupied hm hH hI).comp (measurable_pi_apply i)
  have hrowLaw : (sampleLaw η ν n).map row = cellSampleLaw (transformDesign η hH hI) n := by
    simpa only [row,cellSampleLaw,cellLaw,withDensity_eq_occupied] using
      occupied_quantile_sample_law η ν n hH hI
  rw [← hrowLaw] at hn
  refine (LEANJ4B.except_map_pullback hrow hn).mono le_rfl ?_
  rintro w ⟨s,hs,hgoodF,hgoodP⟩ F herr S hleft hright
  obtain ⟨Ffree,Fpin,hfree,hpin,hpiny,hpmax,hflog,hplog⟩ :=
    profile_optimizer_pair w ht hν hH hI e he hs
  have hgood E (hE : E ∈ ({Ffree,Fpin} : Set (ℝ → ℝ))) :=
    (show MixedFrozenWindowIdentity s y (LEANI1.scale n) R E ∧
      E (y-LEANI1.scale n*R) ≤ y+LEANI1.scale n*(-K) ∧
      y+LEANI1.scale n*K ≤ E (y+LEANI1.scale n*R) ∧
      ∀ z ∈ Icc (-K) K, ∀ p ∈ Icc (-(R:ℝ)) (R:ℝ),
        |sampleScore (observations s) E (y+LEANI1.scale n*z) y (LEANI1.scale n) R p -
          (mixedOracleWindow y (5/12) 0 R n (row w) p - z*c*(p+R))| ≤ ξ from by
      rcases (mem_insert_iff.mp hE) with rfl | hE
      · exact hgoodF _ (hs ▸ hfree)
      · rw [mem_singleton_iff] at hE
        subst E
        exact hgoodP _ hpin hpiny (by rw [← hs]; exact hpmax))
  rw [likelihoodRatio_quantileProfileSample w ht e he hH hI s hs]
  apply mixed_likelihood_ratio_near_path (scale_pos hn₀) (Nat.cast_pos.mpr hR₀) hK
    hfree.1 hpin hpiny hflog hplog F c (2*ξ) ?_ ?_ ?_
  · intro E hE
    obtain ⟨hid,hl,hu,hscore⟩ := hgood E hE
    refine ⟨hid,hl,hu,?_⟩
    intro z hz p hp
    have ho := hscore z hz p hp
    have hf := herr ⟨p,hp⟩
    rw [Real.dist_eq, abs_sub_comm] at hf
    rw [profilePathTilt,dif_pos hp, ← mul_assoc]
    have heq : sampleScore (observations s) E (y+LEANI1.scale n*z) y (LEANI1.scale n) R p -
        (F ⟨p,hp⟩ - z*c*(p+R)) =
        (sampleScore (observations s) E (y+LEANI1.scale n*z) y (LEANI1.scale n) R p -
        (mixedOracleWindow y (5/12) 0 R n (row w) p-z*c*(p+R))) +
        (mixedOracleWindow y (5/12) 0 R n (row w) p-F ⟨p,hp⟩) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans ((add_le_add ho hf).trans_eq (by ring))
  · exact (show 2*(2*ξ) < _ from (by rw [show 2*(2*ξ) = 4*ξ by ring]; exact hleft))
  · exact (show 2*(2*ξ) < _ from (by rw [show 2*(2*ξ) = 4*ξ by ring]; exact hright))

#print axioms eventual_mixed_profile_original_window

end GW.LEANFULLA
