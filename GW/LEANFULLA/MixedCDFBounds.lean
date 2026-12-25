import GW.LEANFULLA.OracleGapMeasurable
import GW.LEANFULLA.FixedOracleGaps
import GW.LEANFULLA.OriginalSwitch

/-! Probability bounds for the entire maximizing fiber of the original sample. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANH3 LEANG5
open LEANINT (oracleGapSet windowMin)
open private scale_pos from GW.LEANJ2.SecondMoment

private theorem bounds_of_two_gaps {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {pos neg bad all some : Set Ω}
    (hneg : MeasurableSet neg) (hbad : MeasurableSet bad)
    (hlo : pos \ bad ⊆ all) (hhi : some ⊆ (neg \ bad)ᶜ) :
    P.real pos - P.real bad ≤ P.real all ∧
      P.real some ≤ 1 - P.real neg + P.real bad := by
  refine ⟨(le_measureReal_diff (μ := P) (s₁ := pos) (s₂ := bad)).trans
    (measureReal_mono hlo), ?_⟩
  calc
    _ ≤ P.real (neg \ bad)ᶜ := measureReal_mono hhi
    _ = 1 - P.real (neg \ bad) := by rw [measureReal_compl (hneg.diff hbad), measureReal_univ_eq_one]
    _ ≤ _ := by linarith [le_measureReal_diff (μ := P) (s₁ := neg) (s₂ := bad)]

/-- On the original schedules the two Brownian window sign bounds sandwich
the events that all or some maximizing interpolations lie below the level.
These bounds also apply to the outer probabilities of the fitting events. -/
theorem eventual_mixed_original_cdf_bounds {a b t : ℝ} (ht : t ∈ Ioo a b)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f s₀ s₁ : ℝ → ℝ}
    (hν : SmoothEventLaw a b ν f) {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {J : ℝ × ℝ → ℝ} (hd : SmoothMixedDesign η (cdf ν) s₀ s₁ J)
    (hJ : 0 < J (cdf ν t, cdf ν t)) (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let y := cdf ν t
    let σ := Real.sqrt (2*J (y,y)/3)
    let Q := LEANI1.brownianProbability.toMeasure
    ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      let x := y + LEANI1.scale n * z
      let p := Q.real {ω | 0 < windowMin R (oracleScore (B := continuousDyadic) σ z ω)}
      p - ε ≤ (sampleLaw η ν n).real {w | ∀ F ∈ maximizingFits likelihood w, F t ≤ x} ∧
      (sampleLaw η ν n).real {w | ∃ F ∈ maximizingFits likelihood w, F t ≤ x} ≤ p + ε := by
  intro y σ Q
  have he := half_pos hε
  obtain ⟨hH, hI, hswitch⟩ := eventual_mixed_original_switch ht hν hd hJ z he
  have hy : y ∈ Ioo 0 1 := hI ht
  have hm : Measurable (cdf ν) := (monotone_cdf ν).measurable
  have hμ := mixed_smooth_for_halving hm hH hI hd
  filter_upwards [hswitch, eventually_gt_atTop (0 : ℕ)] with R hR hR₀
  obtain ⟨δ, ξ, hδ, hδR, hξ, hgap⟩ := eventual_mixed_fixed_oracle_gaps hμ hy hJ z hR₀ he
  filter_upwards [hR δ ξ hδ hδR hξ, hgap,
    LEANI1.eventually_cutoff_geometry (z := z) (R := (R : ℝ)) hy.1 hy.2
      (by norm_num : (0 : ℝ) < 5/12),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1]
    with n hswitch hgap ⟨hb, _, _, _, hRb⟩ hn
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
  let pos := oracleGapSet (mixedOracleWindow y (5/12) z R n) R ξ (Icc (-(R : ℝ)) δ)
  let neg := oracleGapSet (mixedOracleWindow y (5/12) z R n) R ξ (Icc (-δ) (R : ℝ))
  have hrad : 0 < (R : ℝ) := by exact_mod_cast hR₀
  have hr := scale_pos hn
  have hcut : y + LEANI1.scale n * (R : ℝ) < y + LEANI1.cutoff (5/12) n := by
    rw [abs_of_nonneg hrad.le] at hRb
    linarith
  have hmpos : MeasurableSet pos :=
    measurableSet_mixed_oracle_gap hr hcut le_rfl (by linarith) hδR.le
  have hmneg : MeasurableSet neg :=
    measurableSet_mixed_oracle_gap hr hcut (by linarith) (by linarith) le_rfl
  obtain ⟨bad, hmbad, hgood, hbad⟩ := hswitch
  have hbad' : P.real bad ≤ ε / 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad).trans_eq (ENNReal.toReal_ofReal he.le)
  let x := y + LEANI1.scale n * z
  let all := {w : Sample a b n | ∀ F ∈ maximizingFits likelihood w, F t ≤ x}
  let some := {w : Sample a b n | ∃ F ∈ maximizingFits likelihood w, F t ≤ x}
  have hlo : row ⁻¹' pos \ bad ⊆ all := fun _ hw => (hgood _ hw.2).1 hw.1
  have hhi : some ⊆ (row ⁻¹' neg \ bad)ᶜ := by
    rintro w ⟨F, hF, hle⟩ ⟨hgap, hbad⟩
    exact (not_lt_of_ge hle) ((hgood w hbad).2 hgap F hF)
  have hbds := bounds_of_two_gaps P (hrow hmneg) hmbad hlo hhi
  rw [htransport pos hmpos, htransport neg hmneg] at hbds
  change _ ≤ P.real all ∧ P.real some ≤ _
  exact ⟨by linarith [hbds.1, hgap.1], by linarith [hbds.2, hgap.2]⟩

#print axioms eventual_mixed_original_cdf_bounds

end GW.LEANFULLA
