import GW.LEANFULLC.ComplementSplit
import GW.LEANFULLC.FarPopulation

/-! The complementary population score under the integrated row condition. -/

open MeasureTheory Set

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANANN2 LEANANN3
open private separated_score_bound from GW.LEANFULLC.FarPopulation

/-- Replace the pointwise remote-density envelope in the smooth proof
by (R2). This bounds the full signed complementary population score
on the ordinary fitting ball. -/
theorem rough_fitted_complementary_population (μ : Measure (Schedule 1))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hsym : ∀ x u, J (x,u) = J (u,x))
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y s D Δ δ K C M E : ℝ} {F φ ψ : ℝ → ℝ}
    (w : AnnularWindow y s D) (hF : ValidCDF F) (hΔ : 0 ≤ Δ)
    (hΔs : Δ ≤ s / 2) (hδ : δ ≤ D / 8) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, J p ∈ Icc 0 K)
    (hnear : ∀ x ∈ Icc (y - 8 * s) (y + 8 * s), |F x - x| ≤ Δ)
    (hFl : |F (y - D) - (y - D)| ≤ δ) (hFu : |F (y + D) - (y + D)| ≤ δ)
    (hφ : ∀ u, 2 * s < |u - y| → φ u = 0) (hψ : ∀ u, 2 * s < |u - y| → ψ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hc : Continuous ψ)
    (hheight : ∀ u, |φ u| ≤ M) (hslope : ∀ u, |ψ u| ≤ M / s)
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
      x ∈ Icc (y - 3 * s) (y + 3 * s) → RowIntegralBound J x C)
    (hE : weightedError (twoVisitDesign μ) F ≤ E) :
    let W := Icc (y - 3 * s) (y + 3 * s)
    let R := (W ×ˢ Ioc (y + 8 * s) (y + D)) ∪ (Ico (y - D) (y - 8 * s) ×ˢ W)
    let T := orderedTriangle 0 1
    let e := fun t => F t - t
    let left := fun p : ℝ × ℝ => J p * (e p.1 * LEANTILT2.score ψ 0 (F p.1))
    let right := fun p : ℝ × ℝ => J p * (e p.2 * LEANTILT2.score ψ (F p.2) 1)
    let mid := fun p : ℝ × ℝ => J p * (e p.2 - e p.1) * LEANTILT2.score ψ (F p.1) (F p.2)
    IntegrableOn left T → IntegrableOn right T → IntegrableOn mid T →
    let B := M / (D / 4)
    |((∫ p in T, left p) - (∫ p in T, right p) + (∫ p in T \ R, mid p)) / s| ≤
      512 * K * M * Δ + 24 * B * K * Δ + 12 * B * Real.sqrt C * (Real.sqrt 2 * E) := by
  intro W R T e left right mid hiL hiR hiM B
  have hs := w.scale_pos
  have hD := w.near_le_outer
  have hg : 0 < D / 4 := by linarith
  have hB : 0 ≤ B := div_nonneg hM hg.le
  have hlocal (x : ℝ) (hx : x ∈ W) : |F x - x| ≤ Δ :=
    hnear x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hLl := hlocal (y - 3 * s) ⟨le_rfl, by linarith⟩
  have hLu := hlocal (y + 3 * s) ⟨by linarith, le_rfl⟩
  have h0 : φ 0 = 0 := hφ _ ((show 2 * s < -(0 - y) by linarith [w.left_nonneg]).trans_le (neg_le_abs _))
  have h1 : φ 1 = 0 := hφ _ ((show 2 * s < 1 - y by linarith [w.right_le_one]).trans_le (le_abs_self _))
  obtain ⟨_, _, _, htL, htR, _, _⟩ := outer_fitted_geometry w hΔs hδ hLl hLu hFl hFu hφ
  obtain ⟨hl0, hr0, hm0⟩ := annular_bump_support w hF.1 (by linarith) hLl hLu hder hc hφ hψ
  have hl (t : ℝ) (ht : t ∈ W) : |LEANTILT2.score ψ 0 (F t)| ≤ B := by
    refine separated_score_bound hder hc hg ?_ ?_ hM
    · exact (htL.trans (by linarith [hF.1 ht.1])).trans (le_abs_self _)
    · simpa only [h0, sub_zero] using hheight (F t)
  have hr (t : ℝ) (ht : t ∈ W) : |LEANTILT2.score ψ (F t) 1| ≤ B := by
    refine separated_score_bound hder hc hg ?_ ?_ hM
    · exact (htR.trans (by linarith [hF.1 ht.2])).trans (le_abs_self _)
    · simpa only [h1, zero_sub, abs_neg] using hheight (F t)
  have hlarge (x u : ℝ) : |LEANTILT2.score ψ (F x) (F u)| ≤ M / s :=
    (LEANL6.near_weight_envelopes (x := F x) (y := F u)
      (D := fun _ => 0) (DD := fun _ => 0) hslope (fun _ => abs_zero.le) (fun _ => abs_zero.le)).1
  have hJcap (p : ℝ × ℝ) (hp : p ∈ T) : |J p| ≤ K := by
    have h := hcap p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1⟩
    simpa only [abs_of_nonneg h.1] using h.2
  obtain ⟨hl', hr', hclose⟩ := local_complement_population_bounds hs hΔ hK hM hB
    hJcap hnear hlarge hl0 hr0 hl hr hiL hiR
  obtain ⟨hfarR, hfarL⟩ := far_middle_population_bounds μ hJ hsym hμ w hF hΔ hΔs hδ hK hM
    hcap hlocal hFl hFu hφ hder hc hheight hR2 hE
  have hsplit := split_middle_complement w hiM (fun x u hx hu => by simp [mid, hm0 x u hx hu])
  change |((∫ p in T, left p) - (∫ p in T, right p) + (∫ p in T \ R, mid p)) / s| ≤ _
  rw [hsplit, add_div, sub_div, add_div, add_div]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _)
    ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _)))).trans ?_)
  have hfarR' : |(∫ p in W ×ˢ Ioo (y + D) 1, mid p) / s| ≤
      6 * B * (K * Δ + Real.sqrt C * (Real.sqrt 2 * E)) := hfarR
  have hfarL' : |(∫ p in Ioo 0 (y - D) ×ˢ W, mid p) / s| ≤
      6 * B * (K * Δ + Real.sqrt C * (Real.sqrt 2 * E)) := hfarL
  exact (add_le_add (add_le_add hl' hr') (add_le_add hclose (add_le_add hfarR' hfarL'))).trans_eq (by ring)

#print axioms rough_fitted_complementary_population

end GW.LEANFULLC
