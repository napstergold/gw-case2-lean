import GW.LEANFULLA.ProfileOriginalWindow

/-! Joint oracle reconstruction and transfer of the two strict signs. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANJ4A
open LEANG3 (Except)
open private measurableEmbedding_mixed_row from GW.LEANFULLA.FixedOracleWindow

/-- Put the occupied cells of the original experiment on the common oracle
sample space. The reconstructed statistics and score error use the same map. -/
theorem mixed_profile_original_reconstruction {a b : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {s₀ s₁ : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {J : ℝ × ℝ → ℝ}
    (hd : SmoothMixedDesign η (cdf ν) s₀ s₁ J)
    (hH : StrictMonoOn (cdf ν) (Ioo a b)) (hI : MapsTo (cdf ν) (Ioo a b) (Ioo 0 1))
    {y : ℝ} (hy : y ∈ Ioo 0 1) {R : ℕ} (hR : 0 < R) {K : ℝ} (hK : 0 ≤ K) :
    let c := 2*J (y,y)/3
    let score := LEANG5.oracleScore (B := LEANH3.continuousDyadic) (Real.sqrt c) 0
    let Φ := profileCompactStatistics (R := (R : ℝ)) K c
    let Q := LEANI1.brownianProbability
    ∃ (X : LEANI1.BrownianPair → C(LEANG4.Window (R : ℝ), ℝ)),
      (∀ᵐ ω ∂(Q : Measure LEANI1.BrownianPair), ∀ p : LEANG4.Window (R : ℝ),
        X ω p = score ω p - score ω (-(R : ℝ))) ∧
      ∃ (G : ∀ n, Sample a b n → C(LEANG4.Window (R : ℝ), ℝ))
        (hX : Measurable (Φ ∘ X)) (hG : ∀ n, Measurable (Φ ∘ G n)),
        Tendsto (fun n => ProbabilityMeasure.map
          (⟨sampleLaw η ν n,inferInstance⟩ : ProbabilityMeasure (Sample a b n)) (hG n).aemeasurable) atTop (𝓝 (Q.map hX.aemeasurable)) ∧
        ∀ ξ > 0, ∀ e : ℝ≥0∞, 0 < e → ∀ᶠ n in atTop,
          Except (sampleLaw η ν n) e (fun w => ∀ p : LEANG4.Window (R : ℝ),
            dist (G n w p) (mixedOracleWindow y (5/12) 0 R n (quantileOccupied hH hI ∘ w) p) ≤ ξ) := by
  intro c score Φ Q
  have hm : Measurable (cdf ν) := (monotone_cdf ν).measurable
  let μ := transformDesign η hH hI
  have hμ := mixed_smooth_for_halving hm hH hI hd
  have hlim := mixed_oracle_window_limit hμ hy
    (by norm_num : (1:ℝ)/3 < 5/12) (by norm_num : (5:ℝ)/12 < 1) hR 0
  obtain ⟨X,hmatch,G,hX,hG,hweak,herr⟩ :=
    profile_compact_integral_reconstruction hlim hK c
  let row (n : ℕ) (w : Sample a b n) : CellSample n := quantileOccupied hH hI ∘ w
  have hrow (n : ℕ) : Measurable (row n) := measurable_pi_lambda _ fun i =>
    (measurable_quantileOccupied hm hH hI).comp (measurable_pi_apply i)
  have hrowLaw (n : ℕ) : (sampleLaw η ν n).map (row n) = cellSampleLaw μ n := by
    simpa only [μ,row,cellSampleLaw,cellLaw,withDensity_eq_occupied] using
      occupied_quantile_sample_law η ν n hH hI
  let pack (n : ℕ) (w : Sample a b n) : MixedOracleRows := Sigma.mk n (row n w)
  have hpack (n : ℕ) : Measurable (pack n) :=
    (measurableEmbedding_mixed_row n).measurable.comp (hrow n)
  have hpLaw (n : ℕ) : (sampleLaw η ν n).map (pack n) =
      (mixedOracleRowsProbability hμ n : Measure MixedOracleRows) := by
    rw [show pack n = Sigma.mk n ∘ row n from rfl,
      ← Measure.map_map (measurableEmbedding_mixed_row n).measurable (hrow n),hrowLaw]
    rfl
  refine ⟨X,hmatch,fun n => G n ∘ pack n,hX,fun n => (hG n).comp (hpack n),?_,?_⟩
  · convert hweak using 1
    funext n
    apply Subtype.ext
    change (sampleLaw η ν n).map ((Φ ∘ G n) ∘ pack n) =
      (mixedOracleRowsProbability hμ n : Measure MixedOracleRows).map (Φ ∘ G n)
    rw [← hpLaw,Measure.map_map (hG n) (hpack n)]
  · intro ξ hξ e he
    filter_upwards [herr ξ hξ e he] with n hn
    have hbad : Except (mixedOracleRowsProbability hμ n : Measure MixedOracleRows) e
        (fun w => ¬ ∃ p, ξ < dist (G n w p)
          (mixedOracleWindow y (5/12) 0 R w.1 w.2 p)) :=
      Except.of_outer (by simpa only [not_not] using hn)
    rw [← hpLaw] at hbad
    refine (LEANJ4B.except_map_pullback (hpack n) hbad).mono le_rfl ?_
    intro w hw p
    exact le_of_not_gt fun hp => hw ⟨p,hp⟩

/-- The bad-sign event with margin δ is a closed set of the joint statistics. -/
def profileBadSigns (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {v | v.2.1 ≤ δ ∨ v.2.2 ≤ δ}

theorem profile_bad_signs_closed (δ : ℝ) : IsClosed (profileBadSigns δ) :=
  (isClosed_le (continuous_fst.comp continuous_snd) continuous_const).union
    (isClosed_le (continuous_snd.comp continuous_snd) continuous_const)

/-- Portmanteau bounds the combined chance that either strict comparison fails. -/
theorem eventual_profile_sign_budget {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
    {P : ∀ n, ProbabilityMeasure (S n)} {Q : ProbabilityMeasure Ω}
    {X : Ω → ℝ × ℝ × ℝ} {G : ∀ n, S n → ℝ × ℝ × ℝ}
    (hX : Measurable X) (hG : ∀ n, Measurable (G n))
    (hw : Tendsto (fun n => (P n).map (hG n).aemeasurable) atTop
      (𝓝 (Q.map hX.aemeasurable))) {δ : ℝ} {e : ℝ≥0∞}
    (he : (Q : Measure Ω) (X ⁻¹' profileBadSigns δ) < e) :
    ∀ᶠ n in atTop, Except (P n : Measure (S n)) e (fun w =>
      δ < (G n w).2.1 ∧ δ < (G n w).2.2) := by
  have hC := profile_bad_signs_closed δ
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw hC
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hX hC.measurableSet] at hlim
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt he)] with n hn
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (hG n) hC.measurableSet] at hn
  refine ⟨_,hC.measurableSet.preimage (hG n),?_,hn.le⟩
  intro w hw
  exact ⟨lt_of_not_ge (fun h => hw (Or.inl h)),lt_of_not_ge (fun h => hw (Or.inr h))⟩

#print axioms mixed_profile_original_reconstruction
#print axioms eventual_profile_sign_budget

end GW.LEANFULLA
