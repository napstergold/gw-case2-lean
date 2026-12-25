import GW.LEANFULLA.ProfileBrownianBands
import GW.LEANFULLA.ProfileReconstruction

/-! Select positive margins after choosing a level band and before growing the window. -/

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

namespace GW.LEANFULLA

private theorem profile_measure_of_ae_eventual_mem {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {A : ℕ → Set Ω} {B : Set Ω}
    (hA : ∀ n, NullMeasurableSet (A n) Q) (hB : NullMeasurableSet B Q)
    (heq : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, ω ∈ A n ↔ ω ∈ B) :
    Tendsto (fun n => Q (A n)) atTop (𝓝 (Q B)) := by
  have hA' (n : ℕ) : ∃ C, MeasurableSet C ∧ A n =ᵐ[Q] C := hA n
  choose C hmC hC using hA'
  obtain ⟨D,hmD,hD⟩ := (show ∃ D, MeasurableSet D ∧ B =ᵐ[Q] D from hB)
  have hAll : ∀ᵐ ω ∂Q, ∀ n, ω ∈ A n ↔ ω ∈ C n :=
    ae_all_iff.mpr fun n => (hC n).mono fun _ h => iff_of_eq h
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (μ := Q) atTop hmD hmC (by
      filter_upwards [heq,hAll,hD] with ω hω hωC hωD
      exact hω.mono fun n hn => (hωC n).symm.trans (hn.trans (iff_of_eq hωD)))
  have hEq : (fun n => Q (A n)) = fun n => Q (C n) := funext fun n => (hC n).measure_eq
  rwa [hEq,hD.measure_eq]

private theorem profile_bad_signs_ae_measurable {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {X : Ω → ℝ × ℝ × ℝ} (hX : AEMeasurable X Q) (δ : ℝ) :
    NullMeasurableSet (X ⁻¹' profileBadSigns δ) Q := by
  refine ⟨(hX.mk X) ⁻¹' profileBadSigns δ,
    (profile_bad_signs_closed δ).measurableSet.preimage hX.measurable_mk,?_⟩
  filter_upwards [hX.ae_eq_mk] with ω hω
  change (X ω ∈ profileBadSigns δ) = ((hX.mk X) ω ∈ profileBadSigns δ)
  rw [hω]

/-- With a sufficiently wide level band, enlarge the spatial window after
choosing one positive margin. The Brownian failure probability is then small. -/
theorem eventual_profile_brownian_sign_margin {c : ℝ} (hc : 0 < c)
    {e : ℝ≥0∞} (he : 0 < e) :
    ∀ᶠ K : ℕ in atTop, ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ R : ℕ in atTop,
      (LEANI1.brownianProbability : Measure LEANI1.BrownianPair)
        (profileBrownianCompactStatistics R K c ⁻¹' profileBadSigns (4*ξ)) < e := by
  let Q : Measure LEANI1.BrownianPair := LEANI1.brownianProbability
  let X (K : ℕ) (ω : LEANI1.BrownianPair) := profileWholeStatistics (profileBrownianScore c ω) K c
  have hm (K : ℕ) : AEMeasurable (X K) Q := aemeasurable_profile_brownian_band hc (Nat.cast_nonneg K)
  let Bad (K : ℕ) := X K ⁻¹' profileBadSigns 0
  have hBad : Tendsto (fun K => Q (Bad K)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := Q)]
    apply profile_measure_of_ae_eventual_mem (fun K => profile_bad_signs_ae_measurable (hm K) 0)
      MeasurableSet.empty.nullMeasurableSet
    filter_upwards [ae_eventually_profile_brownian_band_complete hc] with ω hω
    filter_upwards [hω] with K hK
    change ((X K ω).2.1 ≤ 0 ∨ (X K ω).2.2 ≤ 0) ↔ ω ∈ (∅ : Set LEANI1.BrownianPair)
    exact ⟨fun h => (h.elim (not_le_of_gt hK.2.1) (not_le_of_gt hK.2.2)).elim,
      fun h => False.elim h⟩
  filter_upwards [hBad.eventually_lt_const he] with K hK
  let d (m : ℕ) := ((m : ℝ)+1)⁻¹
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hd₄ : Tendsto (fun m => 4*d m) atTop (𝓝 0) := by simpa using hd.const_mul 4
  have hmargin : Tendsto (fun m => Q (X K ⁻¹' profileBadSigns (4*d m))) atTop
      (𝓝 (Q (Bad K))) := by
    apply profile_measure_of_ae_eventual_mem
      (fun m => profile_bad_signs_ae_measurable (hm K) (4*d m))
      (profile_bad_signs_ae_measurable (hm K) 0)
    apply ae_of_all
    intro ω
    by_cases hω : ω ∈ Bad K
    · apply Eventually.of_forall
      intro m
      have hd₀ : 0 ≤ 4*d m := by dsimp only [d]; positivity
      change (X K ω).2.1 ≤ 0 ∨ (X K ω).2.2 ≤ 0 at hω
      exact ⟨fun _ => hω,fun h => h.imp (fun h' => h'.trans hd₀) (fun h' => h'.trans hd₀)⟩
    · have hx : 0 < (X K ω).2.1 ∧ 0 < (X K ω).2.2 :=
        ⟨lt_of_not_ge fun h => hω (Or.inl h),lt_of_not_ge fun h => hω (Or.inr h)⟩
      filter_upwards [hd₄.eventually_lt_const hx.1,hd₄.eventually_lt_const hx.2] with m h₁ h₂
      exact ⟨fun h => (h.elim (not_le_of_gt h₁) (not_le_of_gt h₂)).elim,fun h => (hω h).elim⟩
  obtain ⟨m,hmarg⟩ := (hmargin.eventually_lt_const hK).exists
  let ξ := d m
  have hξ : 0 < ξ := by dsimp only [ξ,d]; positivity
  refine ⟨ξ,hξ,?_⟩
  have hlimit : Tendsto (fun R => Q (profileBrownianCompactStatistics R K c ⁻¹'
      profileBadSigns (4*ξ))) atTop (𝓝 (Q (X K ⁻¹' profileBadSigns (4*ξ)))) := by
    apply profile_measure_of_ae_eventual_mem
      (fun R => profile_bad_signs_ae_measurable
        (measurable_profileBrownianCompactStatistics R (Nat.cast_nonneg K) c).aemeasurable (4*ξ))
      (profile_bad_signs_ae_measurable (hm K) (4*ξ))
    filter_upwards [ae_eventual_profile_brownian_spatial hc (Nat.cast_nonneg K)] with ω hω
    filter_upwards [hω] with R hR
    change profileBrownianCompactStatistics R K c ω ∈ profileBadSigns (4*ξ) ↔
      X K ω ∈ profileBadSigns (4*ξ)
    rw [hR]
  exact hlimit.eventually_lt_const hmarg

#print axioms eventual_profile_brownian_sign_margin

end GW.LEANFULLA
