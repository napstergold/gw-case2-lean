import GW.LEANFULLA.ProfileLikelihoodEvent
import GW.LEANFULLA.FixedDistinct
import GW.LEANFULLA.GrowingCuts
import GW.LEANFULLA.ProfileRetainedFitting

/-! The finite likelihood formula on a common event for the two exteriors. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANJ4A
open LEANG2 (observations)
open LEANG3 (Except)
open private ofCell from GW.LEANG2.Model
open private occupiedEndpoint localized_endpoint from GW.LEANFULLA.FixedDistinct
open private endpoints_of_reduce_avoid from GW.LEANFULLA.FixedPrefix
open private true_quantile_mass_pos from GW.LEANFULLA.Experiment
open private pinned_truth_superlevel from GW.LEANFULLA.ProfileAnchor
open private scale_pos from GW.LEANJ2.SecondMoment

private theorem profile_informative_avoids_pin {n : ℕ} {s : LEANG1.Sample n} {y : ℝ}
    (hvisit : ∀ i j, (s i).1.val j ≠ y) (W : Set ℝ) :
    y ∉ ((observations s).filterMap (LEANSW.Observation.localize W id)).map Prod.fst := by
  intro hy
  obtain ⟨⟨v,m⟩,hm,hv⟩ := List.mem_map.mp hy
  change v = y at hv
  subst v
  obtain ⟨o,ho,hmo⟩ := List.mem_filterMap.mp hm
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ho
  have he : y ∈ ((ofCell (LEANG1.reduce (s i))).localize W id).map Prod.fst := by
    change (ofCell (LEANG1.reduce (s i))).localize W id = some (y,m) at hmo
    simp [hmo]
  obtain ⟨a,ha⟩ := localized_endpoint W he
  have hc := endpoints_of_reduce_avoid (hvisit i) y
  apply hc _ rfl
  generalize hec : LEANG1.reduce (s i) = c at ha ⊢
  rcases c with v | (⟨v,w⟩ | v)
  · exact Or.inl (congrArg Sum.inl ha.symm)
  · exact Or.inr (Or.inr ⟨v,w,rfl,by cases a <;> simp_all [occupiedEndpoint]⟩)
  · exact Or.inr (Or.inl (congrArg (fun t => Sum.inr (Sum.inr t)) ha.symm))

private theorem profile_positive_of_maximizing_pin {n : ℕ} {cells : CellSample n}
    {s : LEANG1.Sample n} (hs : LEANG1.reduce ∘ s = cells)
    (hlegal : ∀ i, cells i ∈ legalCells) {y : ℝ} (hy : y ∈ Ioo 0 1) {E : ℝ → ℝ} (hE : IsCDF E)
    (hmax : ∀ G, IsCDF G → G y = y → reducedLikelihood cells G ≤ reducedLikelihood cells E) :
    0 < reducedLikelihood cells E := by
  classical
  have hsuper := (pinned_truth_superlevel (Ioo_subset_Icc_self hy) hE hlegal hmax).2
  have hden (F : ℝ → ℝ) (i : Fin n) :
      density F (cells i) = cellMass F (cells i) :=
    piecewise_eq_of_mem _ _ _ (hlegal i)
  change (∏ i, density id (cells i)) ≤ ∏ i, density E (cells i) at hsuper
  simp_rw [hden] at hsuper
  apply lt_of_lt_of_le _ hsuper
  apply Finset.prod_pos
  intro i _
  rw [← congrFun hs i]
  exact true_quantile_mass_pos (s i).1 (s i).2

set_option maxHeartbeats 1000000 in
/-- On one event, both ordinary maximizing exteriors give the exact
finite gap whenever the common pin lies between their two cut values. -/
theorem eventual_mixed_profile_finite_gaps {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1) (hdiag : 0 < J (y,y))
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let l := y-r*R
      let u := y+r*R
      Except (cellSampleLaw (transformDesign η hH hI) n) (ENNReal.ofReal ε) (fun cells =>
        ∃ s : LEANG1.Sample n, LEANG1.reduce ∘ s = cells ∧
          let good (E : ℝ → ℝ) := E l ≤ y → y ≤ E u → MixedFrozenWindowIdentity s y r R E
          (∀ E ∈ maximizingFits reducedLikelihood cells, good E) ∧
          (∀ E, IsCDF E → E y = y →
            (∀ G, IsCDF G → G y = y → reducedLikelihood cells G ≤ reducedLikelihood cells E) →
            good E)) := by
  classical
  let μ := transformDesign η hH hI
  have hμ := mixed_smooth_for_halving hm hH hI hd
  obtain ⟨_,hprob⟩ := mixed_cellLaw_instances hm hH hI hd
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  let e := ε/3
  have he : 0 < e := by dsimp only [e]; positivity
  obtain ⟨D,hD,hD₀,hD₁,hfree⟩ := eventual_mixed_retained_fitting hm hH hI hd hy hdiag
  obtain ⟨D',hD',hD'₀,hD'₁,hpin⟩ := eventual_mixed_pinned_retained_fitting hm hH hI hd hy hdiag
  obtain ⟨_,_,B,hB,_,_,hfree⟩ := hfree e he
  obtain ⟨_,_,B',hB',_,_,hpin⟩ := hpin e he
  filter_upwards [hfree,hpin,eventual_mixed_retained_separation hμ hy hR.le he,
    eventual_mixed_cut_level_separation (y := y) hD (by linarith only [hD,hD₀])
      (by linarith only [hD,hD₁]) hR hB,
    eventual_mixed_cut_level_separation (y := y) hD' (by linarith only [hD',hD'₀])
      (by linarith only [hD',hD'₁]) hR hB',
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1]
    with n hfree hpin hsep ⟨hleft,_,_,hgeomFree⟩ ⟨_,_,_,hgeomPin⟩ hn
  let r := LEANI1.scale n
  let l := y-r*R
  let u := y+r*R
  let b := LEANI1.cutoff (5/12) n
  let cuts : Finset ℝ := {l,u,y}
  have hcuts := mixed_growing_cut_exception hμ n cuts
  have hdist : Except (cellSampleLaw μ n) 0 (fun cells => ∀ s : LEANG1.Sample n,
      LEANG1.reduce ∘ s = cells → ∀ W : Set ℝ,
        (((observations s).filterMap (LEANSW.Observation.localize W id)).map Prod.fst).Nodup) := by
    apply Except.of_outer
    rw [le_zero_iff,← ae_iff]
    exact ae_mixed_fixed_distinct hμ n
  have hb : r*R < b := by
    change y-b < y-r*R at hleft
    linarith only [hleft]
  refine ((((hfree.union hpin).union hsep).union hcuts).union hdist).mono ?_ ?_
  · simp only [add_zero]
    rw [← ENNReal.ofReal_add he.le he.le,← ENNReal.ofReal_add (add_nonneg he.le he.le) he.le]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [e]; linarith)
  · rintro cells ⟨⟨⟨⟨⟨hlegal,_,hfree⟩,⟨_,_,hpin⟩⟩,hsep⟩,hcuts⟩,hdist⟩
    obtain ⟨s,hs,hvisit,_⟩ := hcuts hlegal
    let W := Ioo l u
    have hne : y ∉ (((observations s).filterMap (LEANSW.Observation.localize W id)).map Prod.fst) :=
      profile_informative_avoids_pin (fun i j hj => hvisit i j (by simp [cuts,hj])) W
    have hobs : observations s = List.ofFn (fun i => ofCell (cells i)) := by
      unfold observations
      congr 1
      funext i
      exact congrArg ofCell (congrFun hs i)
    have hremote (v w : ℝ) (h : LEANSW.Observation.middle v w ∈ observations s) :
        (v ∈ W → b ≤ |w-y|) ∧ (w ∈ W → b ≤ |v-y|) := by
      rw [hobs] at h
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
      have hcell : cells i = .inr (.inl (v,w)) := by
        rcases hc : cells i with t | (⟨x,x'⟩ | t) <;> simp [hc,ofCell] at hi ⊢
        exact hi
      have htri : (v,w) ∈ LEANG1.orderedTriangle 0 1 := by
        have hh := hlegal i
        rw [hcell] at hh
        exact hh
      have hh := hsep i (v,w) hcell htri
      constructor
      · intro hv
        exact hh.1 (by simpa only [l,u,mul_comm r R] using Ioo_subset_Icc_self hv)
      · intro hw
        exact hh.2 (by simpa only [l,u,mul_comm r R] using Ioo_subset_Icc_self hw)
    have hidentity (E) (hE : IsCDF E) (hmax : ∀ G, IsCDF G → G y = y →
        reducedLikelihood cells G ≤ reducedLikelihood cells E)
        (hcut : E l ≤ y ∧ y ≤ E u) (hgeom : E (y-b) < E l ∧ E u < E (y+b)) :
        MixedFrozenWindowIdentity s y r R E := by
      have hpos := profile_positive_of_maximizing_pin hs hlegal hy hE hmax
      exact mixed_profile_finite_gap_of_separation s (scale_pos hn) hR hE
        (by simpa only [hs] using hpos) hb hcut hgeom.1 hgeom.2 (hdist s hs W) hne hremote
    refine ⟨s,hs,fun E hE h₁ h₂ => ?_,fun E hE hEy hmax h₁ h₂ => ?_⟩
    · exact hidentity E hE.1 (fun G hG _ => hE.2 G hG) ⟨h₁,h₂⟩
        (hgeomFree E (hfree E hE).2.1)
    · exact hidentity E hE hmax ⟨h₁,h₂⟩ (hgeomPin E (hpin E hE hEy hmax).2.1)

#print axioms eventual_mixed_profile_finite_gaps

end GW.LEANFULLA
