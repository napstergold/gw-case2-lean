import GW.LEANFULLB.BandEnvelope

/-! The band estimate for the actual retained weights of the mixed
occupied-cell law on the interior grid of S8. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open GW.KMONL_5B (markSum)
open private windowBump_bounds from GW.LEANFULLB.MixedTrial

private theorem mixed_density_caps {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ Ioo (0 : ℝ) 1, s₀ x ≤ C) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, s₁ x ≤ C) ∧ (∀ p ∈ orderedTriangle 0 1, J p ≤ C) := by
  obtain ⟨M₀, h₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ.2.1.continuousOn
  obtain ⟨M₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ.2.2.1.continuousOn
  obtain ⟨M₂, hM₂, h₂⟩ := mixed_adjacent_density_cap hμ
  let C := max M₀ (max M₁ M₂)
  have hMC : max M₁ M₂ ≤ C := le_max_right _ _
  refine ⟨C, hM₂.trans ((le_max_right _ _).trans hMC), ?_, ?_, ?_⟩
  · intro x hx
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h₀ x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _))
  · intro x hx
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h₁ x (Ioo_subset_Icc_self hx)).trans
      ((le_max_left _ _).trans hMC))
  · intro p hp
    exact (h₂ p hp).trans ((le_max_right _ _).trans hMC)

/-- The probability that any window's total retained weight in the
deterministic count band exceeds its transfer budget tends to zero. -/
theorem mixed_window_count_band {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {l u ε κ : ℝ}
    (hl : 0 < l) (hlu : l < u) (hu : u < 1) (hε : 0 < ε) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ =>
      let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
      let h := ε * cubeRate n
      let b := h * Real.log n ^ (1/4 : ℝ)
      let t := κ * n * h^2 * Real.log n
      let k := countBandRadius n
      commonCountLaw P (n : ℝ≥0) (n+k)
        (⋃ j : Fin (windowCount l u n),
          {w | t ≤ ∑ i : Fin ((n+k)-(n-k)),
            |fullRetainedWeight (windowCenter l n j) h b (commonBand (lo := n-k) w i)|}))
      atTop (𝓝 0) := by
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  let h (n : ℕ) := ε * cubeRate n
  let b (n : ℕ) := h n * Real.log n ^ (1/4 : ℝ)
  let env (n : ℕ) (j : Fin (windowCount l u n)) (c : Cell) :=
    |fullRetainedWeight (windowCenter l n j) (h n) (b n) c|
  obtain ⟨C, hC, h₀, h₁, hJ⟩ := mixed_density_caps hμ
  refine tendsto_common_band_any_window P hlu hε hκ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hC)
    env (fun n j => (measurable_fullRetainedWeight _ _ _).abs) ?_
  let d := min (l/2) ((1-u)/2)
  have hd : 0 < d := lt_min (half_pos hl) (half_pos (sub_pos.mpr hu))
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hh₀ : Tendsto h atTop (𝓝 0) := by
    have H := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/3 : ℝ))).comp hNat).const_mul ε
    simpa only [h, cubeRate, Function.comp_apply, mul_zero] using H
  have hb₀ : Tendsto b atTop (𝓝 0) := by
    have H := ((isLittleO_log_rpow_rpow_atTop (1/4)
      (by norm_num : 0 < (1/3 : ℝ))).tendsto_div_nhds_zero.comp hNat).const_mul ε
    simp only [mul_zero, Function.comp_apply] at H
    refine H.congr' ?_
    filter_upwards [hNat.eventually_gt_atTop 0] with n hn
    change ε * (Real.log n ^ (1/4 : ℝ) / (n : ℝ) ^ (1/3 : ℝ)) = b n
    rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hn)]
    dsimp only [b, h, cubeRate]
    ring
  filter_upwards [eventually_window_geometry (ε := ε) hlu, hh₀.eventually_lt_const (half_pos hd),
    hb₀.eventually_lt_const hd, hNat.eventually_gt_atTop 1] with n hgeom hnear hsmall hn
  change 1 < (n : ℝ) at hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hh : 0 < h n := mul_pos hε (Real.rpow_pos_of_pos hn₀ _)
  have hb : 0 < b n := mul_pos hh (Real.rpow_pos_of_pos (Real.log_pos hn) _)
  refine ⟨fun j c => ?_, fun j => mixed_full_retained_mean hμ hh.le hC h₀ h₁ hJ⟩
  have hcen := hgeom.2.1 j
  change windowCenter l n j ∈ Icc l u at hcen
  have hlo : d ≤ windowCenter l n j - 2 * h n := by linarith [min_le_left (l/2) ((1-u)/2), hcen.1]
  have hhi : windowCenter l n j + 2 * h n ≤ 1-d := by linarith [min_le_right (l/2) ((1-u)/2), hcen.2]
  exact ⟨abs_nonneg _, abs_fullRetainedWeight_le hb hsmall.le hlo hhi c⟩

/-- Every fitted score changes by at most the same band weight times
the height of the value perturbation. -/
theorem mixed_fitted_score_transfer {lo hi n : ℕ} (hn₀ : lo ≤ n) (hn₁ : n ≤ hi)
    (w : CommonRows Cell hi) (hN₀ : lo ≤ w.1) (hN₁ : w.1 ≤ hi)
    {a h b : ℝ} (hh : 0 ≤ h) (F : ℝ → ℝ) (m : ℝ) :
    let f := fun c => fullRetainedWeight a h b c * windowBump a h (F (retainedCellEndpoint a h c))
    |((∑ i : Fin n, f (commonFixedRow w (Fin.castLE hn₁ i))) - m) -
      (markSum f (commonPoissonRow w) - m)| ≤
      (h/2) * ∑ i : Fin (hi-lo), |fullRetainedWeight a h b (commonBand (lo := lo) w i)| := by
  dsimp only
  let g := fun c => fullRetainedWeight a h b c
  let q := fun c => windowBump a h (F (retainedCellEndpoint a h c))
  have hEnv (i : Fin (hi-lo)) :
      |g (commonBand (lo := lo) w i) * q (commonBand (lo := lo) w i)| ≤
        (h/2) * |g (commonBand (lo := lo) w i)| := by
    have hq := windowBump_bounds (a := a) hh (F (retainedCellEndpoint a h (commonBand (lo := lo) w i)))
    rw [abs_mul, abs_of_nonneg hq.1, mul_comm |g (commonBand (lo := lo) w i)|]
    exact mul_le_mul_of_nonneg_right hq.2 (abs_nonneg _)
  simpa only [← Finset.mul_sum] using common_band_score_error hn₀ hn₁ w hN₀ hN₁
    (f := fun c => g c * q c) (g := fun c => (h/2)*|g c|) hEnv m

#print axioms mixed_window_count_band
#print axioms mixed_fitted_score_transfer

end GW.LEANFULLB
