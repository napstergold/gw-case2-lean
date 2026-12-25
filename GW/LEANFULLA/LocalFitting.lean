import GW.LEANFULLA.ReflectionComparison

/-! The common weighted event and the two-sided induction give the
preliminary interior cube-root ball of Proposition S8. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANJ4A LEANG3
open private ae_mixed_valid from GW.LEANFULLB.MixedFibre
open private eventual_halving_parameters lattice_bracket from GW.LEANJ4A.Halving

theorem preliminaryComparisonBudget_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      preliminaryComparisonBudget n + preliminaryComparisonBudget n ≤ ENNReal.ofReal ε := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hterm (m : ℕ) (hm : m ≠ 0) (c : ℝ) :
      Tendsto (fun n : ℕ => c/((n:ℝ)+1)^m) atTop (𝓝 0) :=
    ((tendsto_pow_atTop hm).comp hn).const_div_atTop c
  have h₁ := (hterm 11 (by decide) 4).eventually_le_const (show 0 < ε/4 by positivity)
  have h₂ := (hterm 4 (by decide) 12).eventually_le_const (show 0 < ε/4 by positivity)
  filter_upwards [h₁,h₂] with n h₁ h₂
  have hb : preliminaryComparisonBudget n ≤ ENNReal.ofReal (ε/4) + ENNReal.ofReal (ε/4) :=
    add_le_add (ENNReal.ofReal_le_ofReal h₁) (ENNReal.ofReal_le_ofReal h₂)
  refine (add_le_add hb hb).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

set_option maxHeartbeats 900000 in
/-- For every confidence budget, the weighted preliminary ball and the
interior cube-root ball hold simultaneously for every ordinary maximizer. -/
theorem eventual_mixed_local_fitting_balls {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo 0 1)
    (hdiag : 0 < J (y₀,y₀)) :
    let μ := transformDesign η hH hI
    ∃ ρ > 0, ∀ ε > 0, ∃ B ≥ (0:ℝ), ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      Except (cellSampleLaw μ n) (ENNReal.ofReal ε) (fun cells =>
        ∀ F ∈ maximizingFits reducedLikelihood cells,
          weightedError μ F ≤ preliminaryRadius B n ∧
          GW.LeanHalv.fitsOn F y₀ ρ (C*LEANFULLB.cubeRate n)) := by
  let μ := transformDesign η hH hI
  have hμ := mixed_smooth_for_halving hm hH hI hd
  obtain ⟨_,hprob⟩ := mixed_cellLaw_instances hm hH hI hd
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  let η' := reflectedScheduleLaw μ
  letI : IsProbabilityMeasure η' := reflectedScheduleLaw_probability hμ.1
  have hμ' := mixed_smooth_for_halving (η := η') measurable_id
    (strictMono_id.strictMonoOn (Ioo 0 1)) (fun _ hx => hx) (smoothMixedDesign_reflected hμ)
  rw [show η' = reflectedScheduleLaw μ from rfl, transform_reflectedScheduleLaw] at hμ'
  have hy₀' : 1-y₀ ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hy₀.2],by linarith [hy₀.1]⟩
  have hdiag' : 0 < (J ∘ reflectPair) (1-y₀,1-y₀) := by
    simpa [Function.comp_def,reflectPair,reflectVisit] using hdiag
  obtain ⟨R,hR,E,hE,hfit⟩ := LEANFULLB.eventual_mixed_preliminary_fit hμ hy₀ hdiag
  obtain ⟨_,_,E',hE',hfit'⟩ := LEANFULLB.eventual_mixed_preliminary_fit hμ' hy₀' hdiag'
  obtain ⟨r,hr,hrR,hcmp⟩ := mixed_preliminary_two_sided hm hH hI hd hy₀ hdiag hR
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
  rw [← mixed_samples_eq] at hball hball'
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
  rintro cells ⟨⟨⟨hfit,hfit'⟩,hlegal⟩,hstep⟩ F hF
  have hF' := mixed_maximizingCDFs_eq cells ▸ hF
  have ⟨hweight,hcoarse⟩ := hfit F hF'
  have hweight' : weightedError μ F ≤ preliminaryRadius B n :=
    mixed_weighted_error_of_halving_ball hn hE hB₀.le hweight
  have hrefl G (hG : G ∈ maximizingFits reducedLikelihood (reflectCell ∘ cells)) :
      weightedError (reflectMixedDesign μ) G ≤ preliminaryRadius B' n :=
    mixed_weighted_error_of_halving_ball hn hE' hB₀'.le
      (hfit' G (mixed_maximizingCDFs_eq _ ▸ hG)).1
  obtain ⟨hfloor,hfloorD,hmesh,hbuf,hmb,hmf,hbud,hsteps⟩ := hparams
  have hlocal := GW.LeanHalv.cube_root_halving hF.1.1 hfloor hfloorD hbuf hmb hmf hbud hsteps
    (fun t _ => lattice_bracket hmesh t)
    (fun k hk y hy hy' hloc => (hstep hlegal hrefl F hF hweight' hcoarse k hk y hy hy' hloc).le)
    (fun t ht => hcoarse t ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  exact ⟨hweight',by simpa only [fittingFloor, LEANFULLB.cubeRate, mul_assoc,
    show r/4/2 = r/8 by ring] using hlocal⟩

#print axioms preliminaryComparisonBudget_small
#print axioms eventual_mixed_local_fitting_balls

end GW.LEANFULLA
