import GW.LEANFULLB.SelectedWindow
import GW.LEANFULLB.CommonOuter
import GW.LEANFULLB.WindowRectangle

/-! The retained score at a successful window in the ordinary fixed
sample. The score is centered at the true retained mean. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open GW.KMONL_5B (intensityPoisson intensityPoisson_eq_marked measurable_configuration_mk)
open private measurable_common_fun from GW.LEANFULLB.CountCoupling

noncomputable section

private def mixedCommonFailure (P : Measure Cell) (l u ε κ : ℝ) (n : ℕ) :
    Set (CommonRows Cell (n+countBandRadius n)) :=
  let ρ := (n : ℝ≥0∞) • P
  let h := ε * cubeRate n
  let L := Real.log n
  let b := h * L ^ (1/4 : ℝ)
  let D := (n : ℝ) ^ (-(1/12) : ℝ)
  let k := countBandRadius n
  let A := κ*n*h^2*L
  let a := fun j : Fin (windowCount l u n) => windowCenter l n j
  (commonPoissonRow ⁻¹' mixedSelectedFailure ρ a h b D A A) ∪
    {w | w.1 ∉ Icc (n-k) (n+k)} ∪
      ⋃ j, {w | A ≤ ∑ i : Fin ((n+k)-(n-k)),
        |fullRetainedWeight (a j) h b (commonBand (lo := n-k) w i)|}

set_option maxHeartbeats 1000000 in
private theorem tendsto_mixed_common_window_failure
    {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {l u κ : ℝ} (hl : 0 < l) (hlu : l < u)
    (hu : u < 1) (hκ : 0 < κ) :
    ∃ ε > 0, Tendsto (fun n : ℕ =>
      let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
      commonCountLaw P (n : ℝ≥0) (n+countBandRadius n) (mixedCommonFailure P l u ε κ n))
      atTop (𝓝 0) := by
  obtain ⟨ε, hε, hocc⟩ := mixed_selected_window_occurrence hμ hl hlu hu hκ
  obtain ⟨d, hd, hgeom⟩ := eventually_interior_window_cutoffs hl hlu hu hε
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  let ρ (n : ℕ) := (n : ℝ≥0∞) • P
  letI (n : ℕ) : IsFiniteMeasure (ρ n) := P.smul_finite (by simp [ρ])
  let hi n := n + countBandRadius n
  let h n := ε * cubeRate n
  let b n := h n * Real.log n ^ (1/4 : ℝ)
  let D (n : ℕ) := (n : ℝ) ^ (-(1/12) : ℝ)
  let A (n : ℕ) := κ*n*(h n)^2*Real.log n
  let a (n : ℕ) := fun j : Fin (windowCount l u n) => windowCenter l n j
  let W n := mixedSelectedFailure (ρ n) (a n) (h n) (b n) (D n) (A n) (A n)
  let Q (n : ℕ) := commonCountLaw P (n : ℝ≥0) (hi n)
  have hlim₁ : Tendsto (fun n => Q n (commonPoissonRow ⁻¹' W n)) atTop (𝓝 0) := by
    have hocc' : Tendsto (fun n => intensityPoisson (ρ n) (W n)) atTop (𝓝 0) := hocc
    apply hocc'.congr'
    filter_upwards [hgeom] with n hg
    rcases hg with ⟨hh, h4, hbD, _, hlo, hhi, hsep⟩
    change 0 < h n at hh
    change 4*h n < b n at h4
    have hb : 0 < b n := by linarith
    have hhb : 2*h n ≤ b n := by linarith
    have hD : 0 < D n := hb.trans_le hbD
    have hm : MeasurableSet (W n) := measurableSet_mixedSelectedFailure (ρ n) (a n) hh.le
      hb hhb hD hd hlo hhi hsep
    have hproj : Measurable (@commonPoissonRow Cell (hi n)) :=
      measurable_common_fun fun m => (measurable_configuration_mk m).comp
        (measurable_pi_lambda _ fun i => measurable_pi_apply (Fin.castLE (le_max_right (hi n) m) i))
    have hlaw : intensityPoisson (ρ n) = GW.KMONL_5B.markedPoisson (n : ℝ≥0) P := by
      simpa only [ρ] using intensityPoisson_eq_marked (n : ℝ≥0) P
    change intensityPoisson (ρ n) (W n) = commonCountLaw P (n : ℝ≥0) (hi n) (commonPoissonRow ⁻¹' W n)
    rw [← Measure.map_apply hproj hm, (commonCountLaw_marginals P (n : ℝ≥0) (hi n)).2, hlaw]
  let B (n : ℕ) : Set (CommonRows Cell (hi n)) :=
    {w | w.1 ∉ Icc (n-countBandRadius n) (hi n)}
  let E (n : ℕ) : Set (CommonRows Cell (hi n)) :=
    ⋃ j : Fin (windowCount l u n), {w | A n ≤ ∑ i : Fin (hi n-(n-countBandRadius n)),
      |fullRetainedWeight (a n j) (h n) (b n) (commonBand (lo := n-countBandRadius n) w i)|}
  have hlim₂ : Tendsto (fun n => Q n (B n)) atTop (𝓝 0) := tendsto_common_count_outside_band P
  have hlim₃ : Tendsto (fun n => Q n (E n)) atTop (𝓝 0) := mixed_window_count_band hμ hl hlu hu hε hκ
  have hlim := (hlim₁.add hlim₂).add hlim₃
  rw [zero_add, zero_add] at hlim
  refine ⟨ε, hε, ?_⟩
  have ht : Tendsto (fun n => Q n (mixedCommonFailure P l u ε κ n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le _) (Eventually.of_forall fun n => ?_)
    change Q n (((commonPoissonRow ⁻¹' W n) ∪ B n) ∪ E n) ≤
      Q n (commonPoissonRow ⁻¹' W n) + Q n (B n) + Q n (E n)
    exact (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
  exact ht

/-- For a smooth mixed design with a positive diagonal at an interior
point of the target interval, a common window gives the fixed sample a
positive centered retained score for every sufficiently close CDF. -/
theorem mixed_fixed_window_centered_score {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {v₀ y v₁ : ℝ}
    (hv₀ : 0 < v₀) (hvy : y ∈ Ioo v₀ v₁) (hv₁ : v₁ < 1) (hdiag : 0 < J (y,y)) :
    ∃ l u ε c : ℝ, v₀ < l ∧ l < u ∧ u < v₁ ∧ 0 < ε ∧ 0 < c ∧
      Tendsto (fun n : ℕ =>
        let h := ε * cubeRate n
        let L := Real.log n
        let b := h * L ^ (1/4 : ℝ)
        let ρ := (n : ℝ≥0∞) • (cellBase μ).withDensity (fun x => ENNReal.ofReal (cellMass id x))
        mixedSamples μ n {row | ¬ ∃ j : Fin (windowCount l u n), ∀ F : ℝ → ℝ,
          Monotone F → (∀ t ∈ Icc v₀ v₁, |F t - t| ≤ h/8) →
            let a := windowCenter l n j
            let f := fun x => fullRetainedWeight a h b x *
              windowBump a h (F (retainedCellEndpoint a h x))
            c * ((n : ℝ)*h^3*L) ≤ (∑ i : Fin n, f (row i)) - ∫ x, f x ∂ρ}) atTop (𝓝 0) := by
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨hv₀.trans hvy.1, hvy.2.trans hv₁⟩
  obtain ⟨δ, hδ, k, hk, hrect⟩ := mixed_positive_window_rectangle hμ hy hdiag
  let w := min (δ/2) (min ((y-v₀)/2) ((v₁-y)/2))
  let l := y-w
  let u := y+w
  have hw : 0 < w := lt_min (half_pos hδ)
    (lt_min (half_pos (sub_pos.mpr hvy.1)) (half_pos (sub_pos.mpr hvy.2)))
  have hwδ : w ≤ δ/2 := min_le_left _ _
  have hw₀ : w ≤ (y-v₀)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hw₁ : w ≤ (v₁-y)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hl : v₀ < l := by dsimp only [l]; linarith [hvy.1]
  have hlu : l < u := by dsimp only [l, u]; linarith
  have hu : u < v₁ := by dsimp only [u]; linarith [hvy.2]
  let κ := k/8192
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  obtain ⟨ε, hε, hprob⟩ := tendsto_mixed_common_window_failure hμ (hv₀.trans hl)
    hlu (hu.trans hv₁) hκ
  obtain ⟨d, hd, hcut⟩ := eventually_interior_window_cutoffs (hv₀.trans hl) hlu (hu.trans hv₁) hε
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  refine ⟨l, u, ε, κ/2, hl, hlu, hu, hε, half_pos hκ, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
    (Eventually.of_forall fun _ => zero_le _) ?_
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hh₀ : Tendsto (fun n : ℕ => ε * cubeRate n) atTop (𝓝 0) := by
    have H := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/3 : ℝ))).comp hNat).const_mul ε
    simpa only [cubeRate, Function.comp_apply, mul_zero] using H
  have hD₀ := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/12 : ℝ))).comp hNat
  let margin := min (δ/2) (min (l-v₀) (v₁-u))
  have hm : 0 < margin := lt_min (half_pos hδ)
    (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu))
  filter_upwards [hcut, eventually_window_geometry (ε := ε) hlu, hh₀.eventually_lt_const hm,
    hD₀.eventually_lt_const hδ, eventually_retained_drift_budget hε hk,
    hNat.eventually_gt_atTop 1] with n hcut hgeom hhsmall hDδ hdrift hn
  rcases hcut with ⟨hh, h4, hbD, hD₁, hlo, hhi, _⟩
  let h := ε * cubeRate n
  let L := Real.log n
  let b := h * L ^ (1/4 : ℝ)
  let D := (n : ℝ) ^ (-(1/12) : ℝ)
  let A := κ*n*h^2*L
  let H := (n : ℝ)*h^3*L
  let ρ := (n : ℝ≥0∞) • P
  let a := fun j : Fin (windowCount l u n) => windowCenter l n j
  let m := countBandRadius n
  have hnhi : n ≤ n+m := Nat.le_add_right _ _
  change h < margin at hhsmall
  change 0 < h at hh
  change 4*h < b at h4
  change D < δ at hDδ
  have hhb : 2*h ≤ b := by linarith
  have hb : 0 < b := by linarith
  have hL : 0 < L := Real.log_pos hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hH : 0 < H := by dsimp only [H]; positivity
  have hAH : h*A = κ*H := by dsimp only [A, H]; ring
  refine (common_fixed_prefix_outer P (n : ℝ≥0) hnhi _).trans (measure_mono ?_)
  intro z hz
  by_contra hzgood
  apply hz
  have hzgood' : z ∉ (commonPoissonRow ⁻¹' mixedSelectedFailure ρ a h b D A A) ∪
      {z | z.1 ∉ Icc (n-m) (n+m)} ∪ ⋃ j, {z | A ≤ ∑ i : Fin ((n+m)-(n-m)),
        |fullRetainedWeight (a j) h b (commonBand (lo := n-m) z i)|} := hzgood
  have hprefix : commonPoissonRow z ∉ mixedSelectedFailure ρ a h b D A A :=
    fun hbad => hzgood' (Or.inl (Or.inl hbad))
  obtain ⟨j, hj⟩ := not_forall.mp (fun hall => hprefix (mem_iInter.mpr hall))
  have hj₁ : commonPoissonRow z ∉ mixedWindowFailure ρ (a j) h b D A :=
    fun hbad => hj (Or.inl hbad)
  have hj₂ : ∀ t ∈ Icc (a j-2*h) (a j+2*h), |weightedPrefix ρ (retainedCellEndpoint (a j) h)
      (remainingCellWeight (a j) h D) (a j-2*h) t (commonPoissonRow z)| ≤ A :=
    fun t ht => le_of_not_gt (fun hbad => hj (Or.inr ⟨t, ht, hbad⟩))
  have hzband : z.1 ∈ Icc (n-m) (n+m) := not_not.mp (fun hbad => hzgood' (Or.inl (Or.inr hbad)))
  have hband : (∑ i : Fin ((n+m)-(n-m)),
      |fullRetainedWeight (a j) h b (commonBand (lo := n-m) z i)|) ≤ A :=
    le_of_not_ge (fun hbad => hzgood' (Or.inr (mem_iUnion.mpr ⟨j, hbad⟩)))
  have ha : a j ∈ Icc l u := hgeom.2.1 j
  have hK : Ioc (a j-h/8) (a j+h/8) ⊆ Icc v₀ v₁ := by
    intro x hx
    have hm₀ : margin ≤ l-v₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hm₁ : margin ≤ v₁-u := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ha.1, hx.1], by linarith [ha.2, hx.2]⟩
  have hlocal : ∀ p : ℝ × ℝ, p.1 ∈ Ioc (a j-h/8) (a j+h/8) → p.2-p.1 ∈ Icc b D →
      p ∈ orderedTriangle 0 1 ∧ k ≤ J p := by
    intro p hp hg
    have hmδ : margin ≤ δ/2 := min_le_left _ _
    apply hrect p
    · constructor
      · have hal : y-w ≤ a j := ha.1
        linarith [hp.1]
      · have hau : a j ≤ y+w := ha.2
        linarith [hp.2]
    · exact ⟨hb.trans_le hg.1, hg.2.trans hDδ.le⟩
  refine ⟨j, fun F hF hclose => ?_⟩
  let f := fun x => fullRetainedWeight (a j) h b x *
    windowBump (a j) h (F (retainedCellEndpoint (a j) h x))
  have hscore := mixed_full_retained_score hμ n (commonPoissonRow z) hh hhb hbD hD₁ hk.le
    hd (hlo j) (hhi j) hF hlocal (fun t ht => hclose t (hK ht)) hj₁ hj₂
  have htransfer := mixed_fitted_score_transfer (Nat.sub_le n m) hnhi z hzband.1 hzband.2
    (a := a j) (b := b) hh.le F (∫ x, f x ∂ρ)
  have hband' := mul_le_mul_of_nonneg_left hband (show 0 ≤ h/2 by positivity)
  change (k/2048)*H ≤ (n : ℝ)*(h/4)*((k*h^2/32)*Real.log (D/b)) - h*((k/2048)*n*h^2*L) at hdrift
  have hsum : h*((k/2048)*n*h^2*L) = 4*(h*A) := by dsimp only [A, κ]; ring
  rw [hsum, show k/2048 = 4*κ by dsimp only [κ]; ring] at hdrift
  change (n : ℝ)*(h/4)*((k*h^2/32)*Real.log (D/b)) - h*A - h*A ≤
    GW.KMONL_5B.markSum f (commonPoissonRow z) - ∫ x, f x ∂ρ at hscore
  have hband'' : (h/2) * (∑ i : Fin ((n+m)-(n-m)),
      |fullRetainedWeight (a j) h b (commonBand (lo := n-m) z i)|) ≤ (κ/2)*H := by
    rw [show (κ/2)*H = (h/2)*A by linarith only [hAH]]
    exact hband'
  change (κ/2)*H ≤ (∑ i : Fin n, f (commonFixedRow z (Fin.castLE hnhi i))) - ∫ x, f x ∂ρ
  have hcost := neg_le_of_abs_le (htransfer.trans hband'')
  change -((κ/2)*H) ≤ ((∑ i : Fin n, f (commonFixedRow z (Fin.castLE hnhi i))) - ∫ x, f x ∂ρ) -
    (GW.KMONL_5B.markSum f (commonPoissonRow z) - ∫ x, f x ∂ρ) at hcost
  linarith only [hdrift, hscore, hcost, hAH, mul_nonneg hκ.le hH.le]

#print axioms mixed_fixed_window_centered_score

end
end GW.LEANFULLB
