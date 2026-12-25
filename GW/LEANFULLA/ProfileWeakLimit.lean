import GW.LEANFULLA.ProfileOriginalApproximation
import GW.LEANFULLA.ProfileBrownianSigns
import GW.LEANFULLA.ProfileWeakTest

/-! The original likelihood ratio converges to the unscaled Brownian minimum gap. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

private theorem tendsto_profile_test_integrals {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] (g : BoundedContinuousFunction EReal ℝ)
    {F : ℕ → Ω → ℝ} {L : Ω → ℝ} (hF : ∀ n, AEMeasurable (F n) Q)
    (h : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, F n ω = L ω) :
    Tendsto (fun n => ∫ ω, g (F n ω : EReal) ∂Q) atTop (𝓝 (∫ ω, g (L ω : EReal) ∂Q)) := by
  apply tendsto_integral_of_dominated_convergence (bound := fun _ => ‖g‖)
  · intro n
    exact (g.continuous.measurable.comp_aemeasurable (hF n).coe_real_ereal).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun _ => g.norm_coe_le_norm _
  · filter_upwards [h] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun n hn => by
      change g (L ω : EReal) = g (F n ω : EReal)
      rw [hn])

set_option maxHeartbeats 900000 in
/-- The quantile information coefficient appears in this intermediate
law. The theorem stated in the paper then uses Brownian rescaling and
the squared-slope identity. -/
theorem mixed_likelihood_ratio_weakly_whole_gap {a b t : ℝ} (ht : t ∈ Ioo a b)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f s₀ s₁ : ℝ → ℝ}
    (hν : SmoothEventLaw a b ν f) {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {J : ℝ × ℝ → ℝ} (hdesign : SmoothMixedDesign η (cdf ν) s₀ s₁ J)
    (hJ : 0 < J (cdf ν t,cdf ν t)) :
    let y := cdf ν t
    let c := 2*J (y,y)/3
    Weakly (sampleLaw η ν) (LEANI1.brownianProbability : Measure LEANI1.BrownianPair)
      (fun _ w => likelihoodRatio w t y) (fun ω => (profileBrownianWholeGapIntegral c ω : EReal)) := by
  intro y c g
  let Q : Measure LEANI1.BrownianPair := LEANI1.brownianProbability
  have hc : 0 < c := by dsimp only [c,y]; positivity
  let Band (K : ℕ) (ω : LEANI1.BrownianPair) := (profileWholeStatistics (profileBrownianScore c ω) K c).1
  let Window (K R : ℕ) (ω : LEANI1.BrownianPair) := (profileBrownianCompactStatistics R K c ω).1
  have hb : Tendsto (fun K => ∫ ω, g (Band K ω : EReal) ∂Q)
      atTop (𝓝 (∫ ω, g (profileBrownianWholeGapIntegral c ω : EReal) ∂Q)) :=
    tendsto_profile_test_integrals g
      (fun K => measurable_fst.comp_aemeasurable (aemeasurable_profile_brownian_band hc (Nat.cast_nonneg K)))
      ((ae_eventually_profile_brownian_band_complete hc).mono fun _ h => h.mono fun _ hk => hk.1)
  have hwin (K : ℕ) : Tendsto (fun R => ∫ ω, g (Window K R ω : EReal) ∂Q)
      atTop (𝓝 (∫ ω, g (Band K ω : EReal) ∂Q)) :=
    tendsto_profile_test_integrals g (fun R => (measurable_fst.comp
      (measurable_profileBrownianCompactStatistics R (Nat.cast_nonneg K) c)).aemeasurable)
      ((ae_eventual_profile_brownian_spatial hc (Nat.cast_nonneg K)).mono fun _ h =>
        h.mono fun _ hk => congrArg Prod.fst hk)
  rw [Metric.tendsto_atTop]
  intro d hd
  let τ := d/8
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  let B := max 1 ‖g‖
  have hB : 0 < B := one_pos.trans_le (le_max_left _ _)
  let ε := d/(48*B)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let e := ENNReal.ofReal ε
  have he : 0 < e := ENNReal.ofReal_pos.2 hε
  obtain ⟨ρ,hρ,hmod⟩ := Metric.uniformContinuous_iff.1 (uniformContinuous_profile_test g) τ hτ
  obtain ⟨K,hK,hband,ξ₀,hξ₀,hsign⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((Metric.tendsto_nhds.1 hb τ hτ)).and
      (eventual_profile_brownian_sign_margin hc he))).exists
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  let ξ := min ξ₀ (ρ/(32*(K:ℝ)))
  have hξ : 0 < ξ := lt_min hξ₀ (by positivity)
  have hρ' : 8*(K:ℝ)*(2*ξ) < ρ := by
    have hh := (le_div_iff₀ (by positivity : 0 < 32*(K:ℝ))).mp (min_le_right ξ₀ (ρ/(32*(K:ℝ))))
    change ξ * (32*(K:ℝ)) ≤ ρ at hh
    nlinarith only [hh,hρ]
  have hsign' : ∀ᶠ R : ℕ in atTop,
      Q (profileBrownianCompactStatistics R K c ⁻¹' profileBadSigns (4*ξ)) < e := by
    filter_upwards [hsign] with R hR
    apply lt_of_le_of_lt (measure_mono ?_) hR
    intro ω hω
    have hm : 4*ξ ≤ 4*ξ₀ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    exact hω.imp (fun h => h.trans hm) (fun h => h.trans hm)
  obtain ⟨R,hsp,hsR,G,hG,hweak,happrox⟩ := (((Metric.tendsto_nhds.1 (hwin K) τ hτ)).and
    (hsign'.and (eventual_mixed_profile_original_approximation ht hν hdesign hJ hK' hξ hε))).exists
  let φ := g.compContinuous ⟨fun v : ℝ × ℝ × ℝ => (v.1 : EReal),
    continuous_coe_real_ereal.comp continuous_fst⟩
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak φ
  have hg' : Tendsto (fun n => ∫ w, g ((G n w).1 : EReal) ∂sampleLaw η ν n)
      atTop (𝓝 (∫ ω, g (Window K R ω : EReal) ∂Q)) := by
    have hleft (n : ℕ) :
        (∫ v, φ v ∂(sampleLaw η ν n).map (G n)) =
          ∫ w, φ (G n w) ∂sampleLaw η ν n :=
      integral_map (hG n).aemeasurable φ.continuous.measurable.aestronglyMeasurable
    have hright :
        (∫ v, φ v ∂Q.map (profileBrownianCompactStatistics R K c)) =
          ∫ ω, φ (profileBrownianCompactStatistics R K c ω) ∂Q :=
      integral_map (measurable_profileBrownianCompactStatistics R (Nat.cast_nonneg K) c).aemeasurable
        φ.continuous.measurable.aestronglyMeasurable
    change Tendsto (fun n => ∫ v, φ v ∂(sampleLaw η ν n).map (G n)) atTop
      (𝓝 (∫ v, φ v ∂Q.map (profileBrownianCompactStatistics R K c))) at hg
    simpa only [hleft,hright] using hg
  have h3 : e+e+e = ENNReal.ofReal (3*ε) := by
    dsimp only [e]
    rw [← ENNReal.ofReal_add hε.le hε.le,← ENNReal.ofReal_add (add_nonneg hε.le hε.le) hε.le]
    congr 1
    ring
  have herr := happrox e hsR
  change ∀ᶠ n in atTop, LEANG3.Except (sampleLaw η ν n) (e+e+e) _ at herr
  rw [h3] at herr
  rw [← eventually_atTop]
  filter_upwards [herr,Metric.tendsto_nhds.1 hg' τ hτ] with n hn hgₙ
  have hdiff := profile_test_integral_bound (sampleLaw η ν n) g (measurable_fixed_likelihoodRatio ht y)
    (measurable_fst.comp (hG n)) hτ.le hρ' hmod (by positivity : 0 ≤ 3*ε) hn
  have hbnd : ‖g‖*ε ≤ d/48 := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 ‖g‖) hε.le
    have heq : B*ε = d/48 := by dsimp only [ε]; field_simp; ring
    exact h.trans_eq heq
  change dist (∫ w, g (likelihoodRatio w t y) ∂sampleLaw η ν n)
    (∫ ω, g (profileBrownianWholeGapIntegral c ω : EReal) ∂Q) < d
  simp only [Function.comp_apply] at hdiff
  rw [Real.dist_eq] at hband hsp hgₙ ⊢
  rw [abs_lt] at hband hsp hgₙ ⊢
  have hdif := abs_le.mp hdiff
  dsimp only [τ] at *
  constructor <;> nlinarith only [hdif.1,hdif.2,hgₙ.1,hgₙ.2,hband.1,hband.2,hsp.1,hsp.2,hbnd,hd]

#print axioms mixed_likelihood_ratio_weakly_whole_gap

end GW.LEANFULLA
