import GW.LEANFULLA.ProfileBrackets
import GW.LEANFULLA.ProfileGapEvent
import GW.LEANFULLA.ProfileTransfer

/-! Use one occupied-cell event for both frozen exteriors and the oracle. -/

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANJ4A
open LEANG3 (Except)
open LEANG2 (observations sampleScore)
open private scale_pos from GW.LEANJ2.SecondMoment
open private ofCell from GW.LEANG2.Model

private theorem profile_observations_eq_of_occupied_eq {n : ℕ} {s s' : LEANG1.Sample n}
    (h : LEANG1.reduce ∘ s = LEANG1.reduce ∘ s') :
    observations s = observations s' := by
  unfold observations
  congr 1
  funext i
  exact congrArg ofCell (congrFun h i)

set_option maxHeartbeats 800000 in
/-- The cut values bracket the trial levels and both score approximations
hold for every maximizing exterior on one occupied-cell event. -/
theorem eventual_mixed_profile_common_window {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hdiag : 0 < J (y,y)) {K ξ ε : ℝ} (hK : 0 < K) (hξ : 0 < ξ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let l := y-r*R
      let u := y+r*R
      Except (cellSampleLaw (transformDesign η hH hI) n) (ENNReal.ofReal ε) (fun cells =>
        ∃ s : LEANG1.Sample n, LEANG1.reduce ∘ s = cells ∧
          let good (E : ℝ → ℝ) :=
            MixedFrozenWindowIdentity s y r R E ∧ E l ≤ y+r*(-K) ∧ y+r*K ≤ E u ∧
            ∀ z ∈ Icc (-K) K, ∀ p ∈ Icc (-R) R,
              |sampleScore (observations s) E (y+r*z) y r R p -
                (mixedOracleWindow y (5/12) 0 R n cells p - z*(2*J (y,y)/3)*(p+R))| ≤ ξ
          (∀ E ∈ maximizingFits reducedLikelihood cells, good E) ∧
          (∀ E, IsCDF E → E y = y →
            (∀ G, IsCDF G → G y = y → reducedLikelihood cells G ≤ reducedLikelihood cells E) →
            good E)) := by
  let e := ε/3
  have he : 0 < e := by dsimp only [e]; positivity
  filter_upwards [eventual_mixed_profile_bracket hm hH hI hd hy hdiag hK he,
    eventually_gt_atTop (0:ℝ)] with R hbr hR
  filter_upwards [hbr,eventual_mixed_profile_finite_gaps hm hH hI hd hy hdiag hR he,
    eventual_mixed_profile_uniform_oracle hm hH hI hd hy hdiag hR hK.le hξ he,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1]
    with n hbr hgap hscore hn
  have hε' : ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add he.le he.le,← ENNReal.ofReal_add (add_nonneg he.le he.le) he.le]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [e]; linarith)
  refine ((hbr.union hgap).union hscore).mono hε' ?_
  rintro cells ⟨⟨hbr,⟨s,hs,hgf,hgp⟩⟩,⟨s',hs',_,hsf,hsp⟩⟩
  have hobs := profile_observations_eq_of_occupied_eq (hs.trans hs'.symm)
  have hr := scale_pos hn
  let r := LEANI1.scale n
  let l := y-r*R
  let u := y+r*R
  have hneg : y+r*(-K) < y := by
    dsimp only [r]
    linarith only [mul_neg_of_pos_of_neg hr (neg_lt_zero.mpr hK)]
  have hpos : y < y+r*K := by
    dsimp only [r]
    linarith only [mul_pos hr hK]
  have hlev : y-r*K = y+r*(-K) := by ring
  refine ⟨s,hs,fun E hE => ?_,fun E hE hEy hmax => ?_⟩
  · obtain ⟨hL,_,hU⟩ := hbr.1 E hE
    rw [hlev] at hL
    refine ⟨hgf E hE (hL.trans hneg).le (hpos.trans hU).le,hL.le,hU.le,?_⟩
    intro z hz p hp
    rw [hobs]
    exact hsf E hE p hp z (abs_le.mpr ⟨hz.1,hz.2⟩)
  · obtain ⟨hL,_,hU⟩ := hbr.2 E hE hEy hmax
    rw [hlev] at hL
    refine ⟨hgp E hE hEy hmax (hL.trans hneg).le (hpos.trans hU).le,hL.le,hU.le,?_⟩
    intro z hz p hp
    rw [hobs]
    exact hsp E hE hEy hmax p hp z (abs_le.mpr ⟨hz.1,hz.2⟩)

#print axioms eventual_mixed_profile_common_window

end GW.LEANFULLA
