import GW.LEANFULLA.ProfileLevelTransfer
import GW.LEANFULLA.FixedSwitchEvent

/-! Both frozen exteriors share one linearized oracle on the sample. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANJ4A
open LEANG3 (Except)
open LEANG2 (observations sampleScore)
open private law_le_cellBase from GW.LEANFULLA.Rectangles
open private scale_pos from GW.LEANJ2.SecondMoment

set_option maxHeartbeats 1200000 in
/-- On one event, the prefix scores of every free and true-pinned
maximizer are uniformly close to the zero-level oracle with its
deterministic level shift. The two cuts and the true pin can be avoided
by one common representation of the occupied cells. -/
theorem eventual_mixed_profile_uniform_oracle {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hdiag : 0 < J (y,y)) {R K ξ ε : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hξ : 0 < ξ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let l := y-r*R
      let u := y+r*R
      Except (cellSampleLaw (transformDesign η hH hI) n) (ENNReal.ofReal ε) (fun cells =>
        ∃ s : LEANG1.Sample n, LEANG1.reduce ∘ s = cells ∧
          (∀ i j, (s i).1.val j ∉ ({l,u,y} : Finset ℝ)) ∧
          let good (F : ℝ → ℝ) := ∀ p ∈ Icc (-R) R, ∀ z : ℝ, |z| ≤ K →
            |sampleScore (observations s) F (y+r*z) y r R p -
              (mixedOracleWindow y (5/12) 0 R n cells p - z*(2*J (y,y)/3)*(p+R))| ≤ ξ
          (∀ F ∈ maximizingFits reducedLikelihood cells, good F) ∧
          (∀ F, IsCDF F → F y = y →
            (∀ G, IsCDF G → G y = y → reducedLikelihood cells G ≤ reducedLikelihood cells F) →
            good F)) := by
  classical
  let μ := transformDesign η hH hI
  have hμ := mixed_smooth_for_halving hm hH hI hd
  obtain ⟨_,hprob⟩ := mixed_cellLaw_instances hm hH hI hd
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  let e := ε/3
  have he : 0 < e := by dsimp only [e]; positivity
  filter_upwards [eventual_mixed_profile_uniform_exteriors hm hH hI hd hy hdiag hR hK (half_pos hξ) he,
    eventual_mixed_oracle_uniform_level_shift hμ hy (by norm_num : (1:ℝ)/3 < 5/12)
      hR hK (half_pos hξ) he,
    eventual_mixed_retained_separation hμ hy hR.le he,
    LEANI1.eventually_cutoff_geometry (z := 0) (R := R) hy.1 hy.2
      (by norm_num : (0:ℝ) < 5/12),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1]
    with n hfit horacle hsep ⟨hb,_,_,_,hRb⟩ hn
  let r := LEANI1.scale n
  let l := y-r*R
  let u := y+r*R
  let cuts : Finset ℝ := {l,u,y}
  let b := LEANI1.cutoff (5/12) n
  have hr := scale_pos hn
  have hRb' : r*R < b/2 := by simpa only [abs_of_pos hR] using hRb
  have hlo : y-b < l := by dsimp only [l]; linarith only [hb,hRb']
  have hhi : u < y+b := by dsimp only [u]; linarith only [hb,hRb']
  have hlegal : Except (cellSampleLaw μ n) 0 (fun cells => ∀ i, cells i ∈ legalCells) := by
    apply Except.of_outer
    rw [le_zero_iff, ← ae_iff]
    apply eventually_all.mpr
    intro i
    have hi : Measurable (fun row : CellSample n => row i) := measurable_pi_apply i
    apply (ae_map_iff hi.aemeasurable measurableSet_legalCells).mp
    rw [(cell_sample_iid μ n).2 i]
    exact ae_mono (law_le_cellBase μ) (ae_legalCells μ)
  have hcuts := mixed_growing_cut_exception hμ n cuts
  refine ((((hfit.union horacle).union hsep).union hlegal).union hcuts).mono ?_ ?_
  · simp only [add_zero]
    rw [← ENNReal.ofReal_add he.le he.le,← ENNReal.ofReal_add (add_nonneg he.le he.le) he.le]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [e]; linarith)
  · rintro cells ⟨⟨⟨⟨hfit,horacle⟩,hsep⟩,hlegal⟩,hcuts⟩
    obtain ⟨s,hs,hcut,_⟩ := hcuts hlegal
    have hend (i j) : (s i).1.val j ≠ l ∧ (s i).1.val j ≠ u := by
      have hh := hcut i j
      simp only [cuts,Finset.mem_insert,Finset.mem_singleton,not_or] at hh
      exact ⟨hh.1,hh.2.1⟩
    have hremote i v w (heq : cells i = .inr (.inl (v,w))) :
        (v ∈ Icc l u → b ≤ |w-y|) ∧ (w ∈ Icc l u → b ≤ |v-y|) := by
      have ht : (v,w) ∈ LEANG1.orderedTriangle 0 1 := by
        have hi := hlegal i
        rw [heq] at hi
        exact hi
      simpa only [l,u,mul_comm r R] using hsep i (v,w) heq ht
    refine ⟨s,hs,hcut,?_⟩
    have hstep F (hext : ∀ p ∈ Icc (-R) R, ∀ z : ℝ, |z| ≤ K →
        |r*retainedExteriorCorrection cells y b l (y+r*p) F (fun _ => y+r*z)| ≤ ξ/2)
        p (hp : p ∈ Icc (-R) R) z (hz : |z| ≤ K) :
        |sampleScore (observations s) F (y+r*z) y r R p -
          (mixedOracleWindow y (5/12) 0 R n cells p - z*(2*J (y,y)/3)*(p+R))| ≤ ξ := by
      rw [mixed_fixed_switch_score_eq (z := z) hs F hp.2 hr hlo hhi hend hremote,
        add_comm,add_sub_assoc]
      exact (abs_add_le _ _).trans ((add_le_add (hext p hp z hz)
        (horacle p hp z hz)).trans_eq (add_halves ξ))
    exact ⟨fun F hF => hstep F (hfit.1 F hF),
      fun F hF hpin hmax => hstep F (hfit.2 F hF hpin hmax)⟩

#print axioms eventual_mixed_profile_uniform_oracle

end GW.LEANFULLA
