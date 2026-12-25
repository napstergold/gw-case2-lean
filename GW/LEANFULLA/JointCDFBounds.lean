import GW.LEANFULLA.JointOracleGaps
import GW.LEANFULLA.MixedLimit

/-! The mixed-schedule switch for a whole vector of trial levels. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANINT (oracleGapSet)
open private bounds_of_two_gaps from GW.LEANFULLA.MixedCDFBounds
open private scale_pos from GW.LEANJ2.SecondMoment

set_option maxHeartbeats 850000 in
/-- The intersection of left gaps applies to every maximizing interpolation.
A right gap at any one target rules out every fit for the entire rectangle. -/
theorem eventual_mixed_joint_cdf_bounds {a b : ℝ} {d : ℕ} {t z : Fin d → ℝ}
    (ht : ∀ j, t j ∈ Ioo a b) (htinj : Injective t)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f s₀ s₁ : ℝ → ℝ}
    (hν : SmoothEventLaw a b ν f) {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {J : ℝ × ℝ → ℝ} (hd : SmoothMixedDesign η (cdf ν) s₀ s₁ J)
    (hJ : ∀ j, 0 < J (cdf ν (t j), cdf ν (t j))) {ε : ℝ} (hε : 0 < ε) :
    let y := fun j => cdf ν (t j)
    let σ := fun j => Real.sqrt (2*J (y j,y j)/3)
    ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      let x := fun j => y j + LEANI1.scale n * z j
      let p := jointPositiveWindowProbability R σ z
      p - ε ≤ (sampleLaw η ν n).real {w | ∀ F ∈ maximizingFits likelihood w, ∀ j, F (t j) ≤ x j} ∧
      (sampleLaw η ν n).real {w | ∃ F ∈ maximizingFits likelihood w, ∀ j, F (t j) ≤ x j} ≤ p + ε := by
  classical
  intro y σ
  obtain ⟨s, -⟩ := nonempty_of_measure_ne_zero (μ := η) (s := univ) (by simp)
  have hab := (s.2.property.2 0).1.trans (s.2.property.2 0).2
  obtain ⟨hH, hI⟩ := cdf_clock hab hν
  have hy (j : Fin d) : y j ∈ Ioo 0 1 := hI (ht j)
  have hyinj : Injective y := fun _ _ he => htinj (hH.injOn (ht _) (ht _) he)
  have hm : Measurable (cdf ν) := (monotone_cdf ν).measurable
  have hμ := mixed_smooth_for_halving hm hH hI hd
  let budget := (ε / 2) / ((d : ℝ) + 1)
  have hbpos : 0 < budget := by unfold budget; positivity
  have hsw (j : Fin d) := eventual_mixed_original_switch (ht j) hν hd (hJ j) (z j) hbpos
  choose hH' hI' hwin using hsw
  filter_upwards [eventually_all.mpr hwin, eventually_gt_atTop (0 : ℕ)] with R hwin hR
  obtain ⟨δ, hδ, hδR, hgap⟩ := eventual_mixed_joint_oracle_gaps hμ (z := z) hy hyinj hJ hR (half_pos hε)
  have hgeo (j : Fin d) := LEANI1.eventually_cutoff_geometry (z := z j) (R := (R : ℝ))
    (hy j).1 (hy j).2 (by norm_num : (0 : ℝ) < 5/12)
  filter_upwards [eventually_all.mpr (fun j => hwin j δ δ hδ hδR hδ), hgap,
    eventually_all.mpr hgeo, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1]
    with n hswitch hg hgeo hn
  let P := sampleLaw η ν n
  let row (w : Sample a b n) := quantileOccupied hH hI ∘ w
  have hrow : Measurable row :=
    measurable_pi_lambda _ fun i => (measurable_quantileOccupied hm hH hI).comp (measurable_pi_apply i)
  have hrowLaw : P.map row = cellSampleLaw (transformDesign η hH hI) n := by
    simpa only [P, row, cellSampleLaw, cellLaw, withDensity_eq_occupied] using
      occupied_quantile_sample_law η ν n hH hI
  have htransport (S : Set (CellSample n)) (hS : MeasurableSet S) :
      P.real (row ⁻¹' S) = (cellSampleLaw (transformDesign η hH hI) n).real S := by
    rw [Measure.real, Measure.real, ← hrowLaw, Measure.map_apply hrow hS]
  let pos (j : Fin d) := oracleGapSet (mixedOracleWindow (y j) (5/12) (z j) R n) R δ (Icc (-(R : ℝ)) δ)
  let neg (j : Fin d) := oracleGapSet (mixedOracleWindow (y j) (5/12) (z j) R n) R δ (Icc (-δ) (R : ℝ))
  have hrad : 0 < (R : ℝ) := by exact_mod_cast hR
  have hcut (j : Fin d) : y j + LEANI1.scale n * (R : ℝ) < y j + LEANI1.cutoff (5/12) n := by
    obtain ⟨_, _, _, _, hb⟩ := hgeo j
    rw [abs_of_nonneg hrad.le] at hb
    linarith
  have hmpos (j : Fin d) : MeasurableSet (pos j) :=
    measurableSet_mixed_oracle_gap (scale_pos hn) (hcut j) le_rfl (by linarith) hδR.le
  have hmneg (j : Fin d) : MeasurableSet (neg j) :=
    measurableSet_mixed_oracle_gap (scale_pos hn) (hcut j) (by linarith) (by linarith) le_rfl
  choose bad hmbad hgood hbad using hswitch
  have hbij (j : Fin d) : P.real (bad j) ≤ budget :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbad j)).trans_eq (ENNReal.toReal_ofReal hbpos.le)
  let B := ⋃ j, bad j
  have hB : P.real B ≤ ε / 2 := calc
    _ ≤ ∑ j, P.real (bad j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin d, budget := Finset.sum_le_sum fun j _ => hbij j
    _ ≤ ε / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [budget]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (d : ℝ) + 1)]
      nlinarith
  let x (j : Fin d) := y j + LEANI1.scale n * z j
  let A := {w : Sample a b n | ∀ F ∈ maximizingFits likelihood w, ∀ j, F (t j) ≤ x j}
  let S := {w : Sample a b n | ∃ F ∈ maximizingFits likelihood w, ∀ j, F (t j) ≤ x j}
  have hlo : row ⁻¹' (⋂ j, pos j) \ B ⊆ A := by
    intro w hw F hF j
    exact (hgood j w (fun hb => hw.2 (mem_iUnion.2 ⟨j,hb⟩))).1
      (mem_iInter.1 hw.1 j) F hF
  have hhi : S ⊆ (row ⁻¹' (⋃ j, neg j) \ B)ᶜ := by
    rintro w ⟨F,hF,hx⟩ ⟨hg,hb⟩
    obtain ⟨j,hj⟩ := mem_iUnion.1 hg
    exact (not_lt_of_ge (hx j)) ((hgood j w (fun hb' => hb (mem_iUnion.2 ⟨j,hb'⟩))).2 hj F hF)
  have hneg := MeasurableSet.iUnion hmneg
  have hbds := bounds_of_two_gaps P (hrow hneg) (MeasurableSet.iUnion hmbad) hlo hhi
  rw [htransport _ (MeasurableSet.iInter hmpos), htransport _ hneg] at hbds
  simp only [pos, neg, oracleGapSet, iInter_setOf, iUnion_setOf, mem_setOf_eq] at hg hbds
  change jointPositiveWindowProbability R σ z - ε ≤ P.real A ∧
    P.real S ≤ jointPositiveWindowProbability R σ z + ε
  exact ⟨by linarith [hbds.1, hg.1], by linarith [hbds.2, hg.2]⟩

#print axioms eventual_mixed_joint_cdf_bounds

end GW.LEANFULLA
