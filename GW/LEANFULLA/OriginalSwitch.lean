import GW.LEANFULLA.FixedSwitchEvent
import GW.LEANFULLA.Experiment

/-! The same oracle gaps control all maximizing interpolations on the time scale. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANG3 (Except)

/-- Apply the mixed-cell switch after the quantile clock. The oracle is
evaluated on the actual occupied cells of the original schedules. -/
theorem eventual_mixed_original_switch {t₀ t₁ t : ℝ} (ht : t ∈ Ioo t₀ t₁)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f s₀ s₁ : ℝ → ℝ}
    (hν : SmoothEventLaw t₀ t₁ ν f) {η : Measure (ScheduleDraw t₀ t₁)}
    [IsProbabilityMeasure η] {J : ℝ × ℝ → ℝ} (hd : SmoothMixedDesign η (cdf ν) s₀ s₁ J)
    (hdiag : 0 < J (cdf ν t,cdf ν t)) (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hH : StrictMonoOn (cdf ν) (Ioo t₀ t₁)) (hI : MapsTo (cdf ν) (Ioo t₀ t₁) (Ioo 0 1)),
      ∀ᶠ R : ℕ in atTop, ∀ δ ξ : ℝ, 0 < δ → δ < (R:ℝ) → 0 < ξ → ∀ᶠ n : ℕ in atTop,
        let y := cdf ν t
        let x := y+LEANI1.scale n*z
        Except (sampleLaw η ν n) (ENNReal.ofReal ε) (fun w =>
          let oracle := mixedOracleWindow y (5/12) z R n (quantileOccupied hH hI ∘ w)
          (2*ξ < sInf (oracle '' Icc (-(R:ℝ)) δ) - sInf (oracle '' Icc (-(R:ℝ)) R) →
            ∀ F ∈ maximizingFits likelihood w, F t ≤ x) ∧
          (2*ξ < sInf (oracle '' Icc (-δ) (R:ℝ)) - sInf (oracle '' Icc (-(R:ℝ)) R) →
            ∀ F ∈ maximizingFits likelihood w, x < F t)) := by
  have hab := ht.1.trans ht.2
  obtain ⟨hH,hI⟩ := cdf_clock hab hν
  obtain ⟨e,he⟩ := orderIso_clock hab hν
  refine ⟨hH,hI,?_⟩
  have hm : Measurable (cdf ν) := (monotone_cdf ν).measurable
  have hwin := eventual_mixed_fixed_switch hm hH hI hd (hI ht) hdiag z hε
  filter_upwards [hwin] with R hR
  intro δ ξ hδ hδR hξ
  filter_upwards [hR δ ξ hδ hδR hξ] with n hn
  have hmap : Measurable (fun w : Sample t₀ t₁ n => quantileOccupied hH hI ∘ w) :=
    measurable_pi_lambda _ fun i => (measurable_quantileOccupied hm hH hI).comp (measurable_pi_apply i)
  have hrowLaw : (sampleLaw η ν n).map (fun w : Sample t₀ t₁ n => quantileOccupied hH hI ∘ w) =
      cellSampleLaw (transformDesign η hH hI) n := by
    simpa only [cellSampleLaw, cellLaw, withDensity_eq_occupied] using
      occupied_quantile_sample_law η ν n hH hI
  rw [← hrowLaw] at hn
  refine (LEANJ4B.except_map_pullback hmap hn).mono le_rfl ?_
  intro w hg
  have hfit F (hF : F ∈ maximizingFits likelihood w) :=
    ((maximizingFits_quantile_iff hH hI e (he.mono Ioo_subset_Icc_self) w F).mp hF)
  have hy : e.symm (cdf ν t) = t := by
    rw [← he (Ioo_subset_Icc_self ht),e.symm_apply_apply]
  refine ⟨fun hp F hF => ?_,fun hp F hF => ?_⟩
  · simpa only [Function.comp_apply,hy] using hg.1 hp (F ∘ e.symm) (hfit F hF)
  · simpa only [Function.comp_apply,hy] using hg.2 hp (F ∘ e.symm) (hfit F hF)

#print axioms eventual_mixed_original_switch

end GW.LEANFULLA
