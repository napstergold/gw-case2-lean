import GW.LEANFULLC.DistantWindow
import GW.LEANANN3.Outer

/-! The two far boxes in the complementary population score (ESM R4). -/

open MeasureTheory Set

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANANN2 LEANANN3

private abbrev I := Icc (0 : ℝ) 1
private noncomputable abbrev V := (volume : Measure ℝ).restrict I

private theorem separated_score_bound {φ ψ : ℝ → ℝ} {a b g M : ℝ}
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hc : Continuous ψ)
    (hg : 0 < g) (hgap : g ≤ |b - a|) (hφ : |φ b - φ a| ≤ M) (hM : 0 ≤ M) :
    |LEANTILT2.score ψ a b| ≤ M / g := by
  rw [score_quotient hder hc (abs_pos.mp (hg.trans_le hgap)), abs_div]
  exact (div_le_div_of_nonneg_right hφ (abs_nonneg _)).trans
    (div_le_div_of_nonneg_left hM hg hgap)

/-- The far boxes use the bump height and a fixed separation at the two
outer cuts. A far fitted endpoint may have a large pointwise error. -/
theorem far_fitted_score_bounds {y s D Δ δ M : ℝ} {F φ ψ : ℝ → ℝ}
    (w : AnnularWindow y s D) (hF : Monotone F) (hΔs : Δ ≤ s / 2) (hδ : δ ≤ D / 8)
    (hlocal : ∀ x ∈ Icc (y - 3 * s) (y + 3 * s), |F x - x| ≤ Δ)
    (hFl : |F (y - D) - (y - D)| ≤ δ) (hFu : |F (y + D) - (y + D)| ≤ δ)
    (hφ : ∀ u, 2 * s < |u - y| → φ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hc : Continuous ψ)
    (hM : 0 ≤ M) (hheight : ∀ u, |φ u| ≤ M) :
    ∀ x ∈ Icc (y - 3 * s) (y + 3 * s),
      (∀ u ≤ y - D, |LEANTILT2.score ψ (F u) (F x)| ≤ M / (D / 4)) ∧
      (∀ u ≥ y + D, |LEANTILT2.score ψ (F x) (F u)| ≤ M / (D / 4)) := by
  have hs := w.scale_pos
  have hD := w.near_le_outer
  have hgap : 0 < D / 4 := by linarith
  obtain ⟨_, hl, hr, _, _, hzl, hzr⟩ := outer_fitted_geometry w hΔs hδ
    (hlocal _ ⟨le_rfl, by linarith⟩) (hlocal _ ⟨by linarith, le_rfl⟩) hFl hFu hφ
  intro x hx
  constructor
  · intro u hu
    refine separated_score_bound hder hc hgap ?_ ?_ hM
    · exact (show D / 4 ≤ F x - F u by linarith only [hl, hF hx.1, hF hu]).trans
        (le_abs_self _)
    · simpa only [hzl _ (hF hu), sub_zero] using hheight (F x)
  · intro u hu
    refine separated_score_bound hder hc hgap ?_ ?_ hM
    · exact (show D / 4 ≤ F u - F x by linarith only [hr, hF hx.2, hF hu]).trans
        (le_abs_self _)
    · simpa only [hzr _ (hF hu), zero_sub, abs_neg] using hheight (F x)

/-- Restrict to one far band, with the local coordinate first. The same
bound therefore applies to either orientation after swapping coordinates. -/
theorem far_middle_on_band (μ : Measure (Schedule 1))
    {J q : ℝ × ℝ → ℝ} (hJ : Measurable J) (hq : Measurable q)
    (hsym : ∀ x u, J (x,u) = J (u,x)) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K C B Δ E s : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hΔ : 0 ≤ Δ)
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K)
    {W A : Set ℝ} (hWm : MeasurableSet W) (hWI : W ⊆ I)
    (hAm : MeasurableSet A) (hAI : A ⊆ I) (hs : 0 < s) (hW : volume.real W ≤ 6 * s)
    (hR2 : ∀ᵐ x ∂V, x ∈ W → RowIntegralBound J x C)
    {F : ℝ → ℝ} (hF : ValidCDF F) (hE : weightedError (twoVisitDesign μ) F ≤ E)
    (hlocal : ∀ x ∈ W, |F x - x| ≤ Δ) (hscore : ∀ p ∈ W ×ˢ A, |q p| ≤ B) :
    let e : ℝ → ℝ := fun x => F x - x
    |(∫ p in W ×ˢ A, J p * (e p.1 - e p.2) * q p) / s| ≤
      6 * B * (K * Δ + Real.sqrt C * (Real.sqrt 2 * E)) := by
  intro e
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' A
  have hSm : MeasurableSet S := measurable_snd hAm
  have hqB : ∀ p ∈ W ×ˢ I, |S.indicator q p| ≤ B := by
    intro p hp
    by_cases h : p ∈ S
    · rw [indicator_of_mem h]
      exact hscore p ⟨hp.1, h⟩
    · simpa only [indicator_of_not_mem h, abs_zero] using hB
  have h := far_middle_of_weighted_ball μ hJ (hq.indicator hSm) hsym hμ hK hB hΔ
    hcap hWm hWI hs hW hR2 hF hE hlocal hqB
  dsimp only at h
  have heq : (fun p : ℝ × ℝ => J p * (e p.1 - e p.2) * S.indicator q p) =
      S.indicator (fun p => J p * (e p.1 - e p.2) * q p) := by
    funext p
    by_cases hp : p ∈ S <;> simp [hp]
  change |(∫ p, J p * (e p.1 - e p.2) * S.indicator q p ∂(volume.restrict W).prod V) / s|
    ≤ _ at h
  rw [heq, integral_indicator hSm, V, Measure.prod_restrict,
    Measure.restrict_restrict hSm] at h
  have hset : S ∩ (W ×ˢ I) = W ×ˢ A := by
    ext p
    exact ⟨fun hp => ⟨hp.2.1, hp.1⟩, fun hp => ⟨hp.2, hp.1, hAI hp.2⟩⟩
  rwa [hset, ← Measure.volume_eq_prod] at h

/-- Both far middle terms of the actual ordered population score are
controlled by the weighted fitting ball and (R2) on local rows. -/
theorem far_middle_population_bounds (μ : Measure (Schedule 1))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hsym : ∀ x u, J (x,u) = J (u,x))
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y s D Δ δ K C M E : ℝ} {F φ ψ : ℝ → ℝ}
    (w : AnnularWindow y s D) (hF : ValidCDF F) (hΔ : 0 ≤ Δ)
    (hΔs : Δ ≤ s / 2) (hδ : δ ≤ D / 8) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K)
    (hlocal : ∀ x ∈ Icc (y - 3 * s) (y + 3 * s), |F x - x| ≤ Δ)
    (hFl : |F (y - D) - (y - D)| ≤ δ) (hFu : |F (y + D) - (y + D)| ≤ δ)
    (hφ : ∀ u, 2 * s < |u - y| → φ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hc : Continuous ψ) (hheight : ∀ u, |φ u| ≤ M)
    (hR2 : ∀ᵐ x ∂V, x ∈ Icc (y - 3 * s) (y + 3 * s) → RowIntegralBound J x C)
    (hE : weightedError (twoVisitDesign μ) F ≤ E) :
    let W := Icc (y - 3 * s) (y + 3 * s)
    let e (x : ℝ) := F x - x
    let mid (p : ℝ × ℝ) := J p * (e p.2 - e p.1) * LEANTILT2.score ψ (F p.1) (F p.2)
    let B := 6 * (M / (D / 4)) * (K * Δ + Real.sqrt C * (Real.sqrt 2 * E))
    |(∫ p in W ×ˢ Ioo (y + D) 1, mid p) / s| ≤ B ∧
      |(∫ p in Ioo 0 (y - D) ×ˢ W, mid p) / s| ≤ B := by
  intro W e mid B
  have hs := w.scale_pos
  have hD := w.near_le_outer
  have hD₀ : 0 < D := by linarith
  have hy₀ := w.left_nonneg
  have hy₁ := w.right_le_one
  have hWI : W ⊆ I := fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hW : volume.real W ≤ 6 * s := by
    have hlen : y + 3 * s - (y - 3 * s) = 6 * s := by ring
    simp [W, measureReal_def, Real.volume_Icc, hlen, ENNReal.toReal_ofReal (by positivity : 0 ≤ 6 * s)]
  have hS : Measurable (fun p : ℝ × ℝ => LEANTILT2.score ψ (F p.1) (F p.2)) := by
    have hscore : Continuous (fun p : ℝ × ℝ => LEANTILT2.score ψ p.1 p.2) := by
      simpa only [LEANTILT2.score, one_mul] using
        (continuous_affine_average (c := fun _ => 1) hc continuous_const)
    exact hscore.measurable.comp
      ((hF.1.measurable.comp measurable_fst).prodMk (hF.1.measurable.comp measurable_snd))
  have hb := far_fitted_score_bounds w hF.1 hΔs hδ hlocal hFl hFu hφ hder hc hM hheight
  constructor
  · have hAI : Ioo (y + D) 1 ⊆ I := fun _ hu => ⟨by linarith [hu.1], hu.2.le⟩
    have h := far_middle_on_band μ hJ hS.neg hsym hμ hK (by positivity : 0 ≤ M / (D / 4)) hΔ
      hcap measurableSet_Icc hWI measurableSet_Ioo hAI hs hW hR2 hF hE hlocal
      (fun p hp => by rw [abs_neg]; exact (hb _ hp.1).2 _ hp.2.1.le)
    dsimp only at h
    have hqEq : (fun p : ℝ × ℝ => J p * (e p.1 - e p.2) * -LEANTILT2.score ψ (F p.1) (F p.2)) = mid := by
      funext p
      dsimp only [mid]
      ring
    change |(∫ p in W ×ˢ Ioo (y + D) 1,
      J p * (e p.1 - e p.2) * -LEANTILT2.score ψ (F p.1) (F p.2)) / s| ≤ B at h
    rwa [show (∫ p in W ×ˢ Ioo (y + D) 1,
      J p * (e p.1 - e p.2) * -LEANTILT2.score ψ (F p.1) (F p.2)) =
      ∫ p in W ×ˢ Ioo (y + D) 1, mid p from congrArg _ hqEq] at h
  · have hAI : Ioo 0 (y - D) ⊆ I := fun _ hu => ⟨hu.1.le, by linarith [hu.2]⟩
    have h := far_middle_on_band μ hJ (hS.comp measurable_swap) hsym hμ hK
      (by positivity : 0 ≤ M / (D / 4)) hΔ hcap measurableSet_Icc hWI
      measurableSet_Ioo hAI hs hW hR2 hF hE hlocal (fun p hp => (hb _ hp.1).1 _ hp.2.2.le)
    dsimp only at h
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← integral_prod_swap mid,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    have heq : (fun p : ℝ × ℝ => mid p.swap) =
        (fun p => J p * (e p.1 - e p.2) * LEANTILT2.score ψ (F p.2) (F p.1)) := by
      funext p
      change J (p.2,p.1) * (e p.1 - e p.2) * LEANTILT2.score ψ (F p.2) (F p.1) = _
      rw [hsym p.2 p.1]
    rw [show (∫ p in W ×ˢ Ioo 0 (y - D), mid p.swap) =
      ∫ p in W ×ˢ Ioo 0 (y - D),
        J p * (e p.1 - e p.2) * LEANTILT2.score ψ (F p.2) (F p.1) from congrArg _ heq]
    exact h

#print axioms far_fitted_score_bounds
#print axioms far_middle_on_band
#print axioms far_middle_population_bounds

end GW.LEANFULLC
