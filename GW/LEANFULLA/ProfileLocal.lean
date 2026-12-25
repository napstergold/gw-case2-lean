import GW.LEANFULLA.ProfileTwoSided
import GW.LEANFULLA.LocalFitting

/-! The common weighted event and the two-sided induction give the
preliminary interior cube-root ball of Proposition S8. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANJ4A LEANG3
open private ae_mixed_valid from GW.LEANFULLB.MixedFibre
open private eventual_halving_parameters lattice_bracket from GW.LEANJ4A.Halving
open private ordered_subset_closed from GW.LEANFULLA.Marginals
open private bounded_design from GW.LEANFULLA.Coarse
open private pinned_truth_superlevel from GW.LEANFULLA.ProfileAnchor

/-- The coarse fitting event controls all CDFs in the truth superlevel,
including the true-pinned maximum. This is the occupied-cell version. -/
theorem eventual_mixed_superlevel_coarse {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo 0 1)
    (hdiag : 0 < J (y₀,y₀)) :
    let μ := transformDesign η hH hI
    ∃ r > 0, ∃ E : ℝ≥0∞, E < ∞ ∧ ∀ ε > 0, ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      Except (cellSampleLaw μ n) (ENNReal.ofReal ε) (fun cells => ∀ F ∈ superlevel cells,
        (∫⁻ x, sqError F id x ∂rowMeasure μ) ≤ E * 16 * ENNReal.ofReal (preliminaryRadius B n ^ 2) ∧
        GW.LeanHalv.fitsOn F y₀ r (coarseRadius n)) := by
  let μ := transformDesign η hH hI
  obtain ⟨hfinite,hprob⟩ := mixed_cellLaw_instances hm hH hI hd
  letI : IsFiniteMeasure (cellBase μ) := hfinite
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  have hbase := occupied_base_of_mixed_design hm hH hI hd
  have hs₀ := hd.1.continuousOn.mono Ioo_subset_Icc_self
  have hs₁ := hd.2.1.continuousOn.mono Ioo_subset_Icc_self
  have hj := hd.2.2.1.continuousOn
  obtain ⟨M,hM,hm₀,hm₁,hmJ⟩ := bounded_design hd.1.continuousOn hd.2.1.continuousOn hj
  obtain ⟨C,A,hC,hA,hcover⟩ :=
    mixed_midpoint_root_cover μ hbase hs₀ hs₁ (hj.mono ordered_subset_closed) hM hm₀ hm₁ hmJ
  obtain ⟨_,_,hpair,hvis,_⟩ := intensities_transform η hm hH hI
  obtain ⟨E,hE,hweighted⟩ := weighted_error_of_mixed_design hm hH hI hd
  have hrow : rowMeasure μ = (2 : ℝ≥0∞) • visitIntensity η H := by
    rw [rowMeasure_eq, ← hvis]
  obtain ⟨r,c,hr,hc,hlocal⟩ :=
    mixed_row_lower_of_diagonal μ (hpair.trans hd.2.2.2.2.2.2.2.2.1) hy₀ hj hdiag
  refine ⟨r,hr,E,hE,fun ε hε => ?_⟩
  exact eventual_coarse_fitting_balls μ hE (by simpa only [hrow] using hweighted)
    hC hA hcover hr hc hlocal hε

set_option maxHeartbeats 900000 in
/-- For every confidence budget, the weighted preliminary ball and the
interior cube-root ball hold simultaneously for every true-pinned maximum. -/
theorem eventual_mixed_pinned_local_fitting_balls {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo 0 1)
    (hdiag : 0 < J (y₀,y₀)) :
    let μ := transformDesign η hH hI
    ∃ ρ > 0, ∀ ε > 0, ∃ B ≥ (0:ℝ), ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      Except (cellSampleLaw μ n) (ENNReal.ofReal ε) (fun cells =>
        ∀ F, IsCDF F → F y₀ = y₀ →
          (∀ G, IsCDF G → G y₀ = y₀ → reducedLikelihood cells G ≤ reducedLikelihood cells F) →
          weightedError μ F ≤ preliminaryRadius B n ∧
          GW.LeanHalv.fitsOn F y₀ ρ (C*LEANFULLB.cubeRate n)) := by
  let μ := transformDesign η hH hI
  have hμ := mixed_smooth_for_halving hm hH hI hd
  obtain ⟨_,hprob⟩ := mixed_cellLaw_instances hm hH hI hd
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  let η' := reflectedScheduleLaw μ
  letI : IsProbabilityMeasure η' := reflectedScheduleLaw_probability hμ.1
  have hH' := strictMono_id.strictMonoOn (Ioo (0:ℝ) 1)
  have hI' : MapsTo id (Ioo (0:ℝ) 1) (Ioo 0 1) := fun _ hx => hx
  have hy₀' : 1-y₀ ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hy₀.2],by linarith [hy₀.1]⟩
  have hdiag' : 0 < (J ∘ reflectPair) (1-y₀,1-y₀) := by
    simpa [Function.comp_def,reflectPair,reflectVisit] using hdiag
  obtain ⟨R,hR,E,hE,hfit⟩ := eventual_mixed_superlevel_coarse hm hH hI hd hy₀ hdiag
  obtain ⟨_,_,E',hE',hfit'⟩ := eventual_mixed_superlevel_coarse (η := η') measurable_id hH' hI'
    (smoothMixedDesign_reflected hμ) hy₀' hdiag'
  rw [show η' = reflectedScheduleLaw μ from rfl, transform_reflectedScheduleLaw] at hfit'
  obtain ⟨r,hr,hrR,hcmp⟩ := mixed_pinned_preliminary_two_sided hm hH hI hd hy₀ hdiag hR
  refine ⟨r/8,by positivity,fun ε hε => ?_⟩
  obtain ⟨B₀,hB₀,hball⟩ := hfit (ε/4) (by positivity)
  obtain ⟨B₀',hB₀',hball'⟩ := hfit' (ε/4) (by positivity)
  let B := Real.sqrt (E.toReal*16)*B₀
  let B' := Real.sqrt (E'.toReal*16)*B₀'
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  obtain ⟨K,hK,hcompare⟩ := hcmp B hB B' hB'
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨B,hB,2*K,by positivity,?_⟩
  filter_upwards [hball,hball',hcompare,preliminaryComparisonBudget_small (half_pos hε),
    eventual_halving_parameters hr hK₀,eventually_ge_atTop (1:ℕ)]
    with n hball hball' hcompare hbudget hparams hn
  rw [← cellSampleLaw_reflectMixedDesign μ n] at hball'
  have hmap : Measurable (fun row : CellSample n => reflectCell ∘ row) :=
    measurable_pi_lambda _ fun i => measurable_reflectCell.comp (measurable_pi_apply i)
  have hlegal : Except (cellSampleLaw μ n) 0 (fun cells => ∀ i, cells i ∈ legalCells) := by
    apply Except.of_outer
    apply le_of_eq
    apply ae_iff.mp
    rw [mixed_samples_eq]
    filter_upwards [ae_mixed_valid μ n hμ.1] with cells hc i
    have hi := hc i
    generalize cells i = c at hi ⊢
    rcases c with x | p | x <;> exact hi
  have hbudget' : ((ENNReal.ofReal (ε/4) + ENNReal.ofReal (ε/4)) + 0) +
      (preliminaryComparisonBudget n + preliminaryComparisonBudget n) ≤ ENNReal.ofReal ε := by
    have heq : ENNReal.ofReal (ε/4) + ENNReal.ofReal (ε/4) = ENNReal.ofReal (ε/2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [add_zero, heq]
    refine (add_le_add_left hbudget _).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine (((hball.union (LEANJ4B.except_map_pullback hmap hball')).union hlegal).union hcompare).mono
    hbudget' ?_
  rintro cells ⟨⟨⟨hfit,hfit'⟩,hlegal⟩,hstep⟩ F hF hpin hmax
  have ⟨hweight,hcoarse⟩ := hfit F (pinned_truth_superlevel (Ioo_subset_Icc_self hy₀) hF hlegal hmax)
  have hweight' : weightedError μ F ≤ preliminaryRadius B n :=
    mixed_weighted_error_of_halving_ball hn hE hB₀.le hweight
  have hlegal' (i : Fin n) : (reflectCell ∘ cells) i ∈ legalCells := by
    obtain ⟨row,hrow,-⟩ := LEANFULLB.exists_sample_reduce_eq cells hlegal
    rw [← hrow, ← reduce_reflectSample]
    exact occupied_legal _ _
  have hrefl G (hG : IsCDF G) (_ : G (1-y₀) = 1-y₀)
      (hGmax : ∀ V, IsCDF V → V (1-y₀) = 1-y₀ →
        reducedLikelihood (reflectCell ∘ cells) V ≤ reducedLikelihood (reflectCell ∘ cells) G) :
      weightedError (reflectMixedDesign μ) G ≤ preliminaryRadius B' n :=
    mixed_weighted_error_of_halving_ball hn hE' hB₀'.le
      (hfit' G (pinned_truth_superlevel (Ioo_subset_Icc_self hy₀') hG hlegal' hGmax)).1
  obtain ⟨hfloor,hfloorD,hmesh,hbuf,hmb,hmf,hbud,hsteps⟩ := hparams
  have hlocal := GW.LeanHalv.cube_root_halving hF.1 hfloor hfloorD hbuf hmb hmf hbud hsteps
    (fun t _ => lattice_bracket hmesh t)
    (fun k hk y hy hy' hloc => (hstep hlegal hrefl F hF hpin hmax hweight' hcoarse k hk y hy hy' hloc).le)
    (fun t ht => hcoarse t ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  exact ⟨hweight',by simpa only [fittingFloor, LEANFULLB.cubeRate, mul_assoc,
    show r/4/2 = r/8 by ring] using hlocal⟩

#print axioms eventual_mixed_superlevel_coarse
#print axioms eventual_mixed_pinned_local_fitting_balls

end GW.LEANFULLA
