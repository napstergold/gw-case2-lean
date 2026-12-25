import GW.LEANFULLA.ProfileReconstruction
import GW.LEANFULLA.ProfileBrownianWindow

/-! The fixed-window approximation with its explicit probability of failure. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANG3 (Except)

/-- At large fixed windows, the original likelihood ratio is close to the
reconstructed integral except on the model, reconstruction and sign events. -/
theorem eventual_mixed_profile_original_approximation {a b t : ℝ} (ht : t ∈ Ioo a b)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f s₀ s₁ : ℝ → ℝ}
    (hν : SmoothEventLaw a b ν f) {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {J : ℝ × ℝ → ℝ} (hd : SmoothMixedDesign η (cdf ν) s₀ s₁ J)
    (hJ : 0 < J (cdf ν t,cdf ν t))
    {K ξ ε : ℝ} (hK : 0 < K) (hξ : 0 < ξ) (hε : 0 < ε) :
    let y := cdf ν t
    let c := 2*J (y,y)/3
    let Q := LEANI1.brownianProbability
    ∀ᶠ R : ℕ in atTop,
      let X := profileBrownianCompactStatistics R K c
      let hX := measurable_profileBrownianCompactStatistics R hK.le c
      ∃ (G : ∀ n, Sample a b n → ℝ × ℝ × ℝ) (hG : ∀ n, Measurable (G n)),
        Tendsto (fun n => ProbabilityMeasure.map
          (⟨sampleLaw η ν n,inferInstance⟩ : ProbabilityMeasure (Sample a b n)) (hG n).aemeasurable) atTop (𝓝 (Q.map hX.aemeasurable)) ∧
        ∀ e : ℝ≥0∞, (Q : Measure LEANI1.BrownianPair) (X ⁻¹' profileBadSigns (4*ξ)) < e →
          ∀ᶠ n in atTop, Except (sampleLaw η ν n) (ENNReal.ofReal ε + ENNReal.ofReal ε + e)
            (fun w =>
              (↑((G n w).1 - 8*K*(2*ξ)) : EReal) ≤ likelihoodRatio w t y ∧
              likelihoodRatio w t y ≤ (↑((G n w).1 + 8*K*(2*ξ)) : EReal)) := by
  intro y c Q
  obtain ⟨hH,hI⟩ := cdf_clock (ht.1.trans ht.2) hν
  filter_upwards [eventual_mixed_profile_original_window ht hν hd hJ hH hI hK hξ hε,
    eventually_gt_atTop (0 : ℕ)] with R hwin hR
  intro X hX
  let Φ := profileCompactStatistics (R := (R : ℝ)) K c
  obtain ⟨F,hF,G,hFX,hG,hw,herr⟩ :=
    mixed_profile_original_reconstruction hd hH hI (hI ht) hR hK.le
  have hEq : Φ ∘ F =ᵐ[(Q : Measure LEANI1.BrownianPair)] X := by
    filter_upwards [hF] with ω hω
    change Φ (F ω) = Φ (profileBrownianWindow R c ω)
    congr 1
    exact ContinuousMap.ext fun p => (hω p).trans (profileBrownianWindow_apply R c ω p).symm
  have hMap : Q.map hFX.aemeasurable = Q.map hX.aemeasurable := by
    apply Subtype.ext
    exact Measure.map_congr hEq
  rw [hMap] at hw
  refine ⟨fun n => Φ ∘ G n,hG,hw,fun e he => ?_⟩
  filter_upwards [hwin,herr ξ hξ (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε),
    eventual_profile_sign_budget hX hG hw he] with n hwindow hscore hsign
  exact ((hwindow.union hscore).union hsign).mono le_rfl
    fun w h => h.1.1 (G n w) h.1.2 h.2.1 h.2.2

#print axioms eventual_mixed_profile_original_approximation

end GW.LEANFULLA
