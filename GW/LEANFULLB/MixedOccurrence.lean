import GW.LEANFULLB.MixedGrid
import GW.LEANFULLB.WindowGeometry

/-! Occurrence of a successful retained-window trial under the mixed
Poissonized observed-cell model. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open GW.KMONL_5B (Configuration intensityPoisson)

noncomputable section

/-- The failure event measures the signed prefix around its tilted
intensity, while the configuration is drawn under the original law. -/
def mixedWindowFailure (ρ : Measure Cell) (a h b D cut : ℝ) : Set (Configuration Cell) :=
  let ν := ρ.withDensity (fun c => ENNReal.ofReal (Real.exp (retainedLogTilt a h b D c)))
  {w | ∃ t ∈ Icc (a-2*h) (a+2*h),
    cut < |weightedPrefix ν (retainedCellEndpoint a h) (retainedCellWeight a h b D) (a-2*h) t w|}

set_option maxHeartbeats 1200000 in
/-- On the S8 grid, the probability of missing every retained-window
trial tends to zero for a sufficiently small fixed `ε`. -/
theorem mixed_window_occurrence {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {l u κ : ℝ} (hlu : l < u) (hκ : 0 < κ) :
    ∃ ε > 0, Tendsto (fun n : ℕ =>
      let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
      let ρ := (n : ℝ≥0∞) • P
      let h := ε * cubeRate n
      let L := Real.log n
      let b := h * L ^ (1/4 : ℝ)
      let D := (n : ℝ) ^ (-(1/12) : ℝ)
      intensityPoisson ρ (⋂ j : Fin (windowCount l u n),
        mixedWindowFailure ρ (windowCenter l n j) h b D (κ*n*h^2*L))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hcap⟩ := mixed_adjacent_density_cap hμ
  obtain ⟨ε, hε, hsmall⟩ := exists_window_tilt_scale (show 0 ≤ 2*C by positivity)
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  let ρ (n : ℕ) := (n : ℝ≥0∞) • P
  let h (n : ℕ) := ε * cubeRate n
  let L (n : ℕ) := Real.log n
  let b (n : ℕ) := h n * (L n) ^ (1/4 : ℝ)
  let D (n : ℕ) := (n : ℝ) ^ (-(1/12) : ℝ)
  let m := windowCount l u
  let failed (n : ℕ) (j : Fin (m n)) := mixedWindowFailure (ρ n) (windowCenter l n j)
    (h n) (b n) (D n) (κ*n*(h n)^2*L n)
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  letI (n : ℕ) : IsFiniteMeasure (ρ n) := P.smul_finite (by simp)
  have hgeom := eventually_window_geometry (ε := ε) hlu
  have hlength : 0 < (u-l)/6 := div_pos (sub_pos.mpr hlu) (by norm_num)
  refine ⟨ε, hε, tendsto_all_windows_fail_zero (fun n => intensityPoisson (ρ n)) m failed
    (c := (u-l)/6) hlength hsmall (hgeom.mono fun n hn => hn.1) ?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hbLarge := ((tendsto_rpow_atTop (by norm_num : 0 < (1/4 : ℝ))).comp hLog).eventually_ge_atTop 2
  filter_upwards [hgeom, eventually_mixed_window_trial hμ hε hκ hC hcap,
    hNat.eventually_gt_atTop 1, hbLarge] with n hg htrial hn hlarge
  dsimp only [Function.comp_apply] at hn hlarge
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hh : 0 < h n := mul_pos hε (Real.rpow_pos_of_pos hn₀ _)
  have hb : 0 < b n := mul_pos hh (Real.rpow_pos_of_pos (Real.log_pos hn) _)
  have hhb : 2*h n ≤ b n := by
    rw [mul_comm 2 (h n)]
    exact mul_le_mul_of_nonneg_left hlarge hh.le
  obtain ⟨hm, hi⟩ := mixed_window_failures_independent (ρ n)
    (fun j : Fin (m n) => windowCenter l n j) hh.le hb hhb hg.2.2 (κ*n*(h n)^2*L n)
  refine ⟨hm, hi, fun j => ?_⟩
  have hj := htrial (windowCenter l n j)
  dsimp only at hj
  have heq : (failed n j)ᶜ = {w | ∀ t ∈ Icc (windowCenter l n j - 2*h n) (windowCenter l n j + 2*h n),
      |weightedPrefix ((ρ n).withDensity (fun c => ENNReal.ofReal
        (Real.exp (retainedLogTilt (windowCenter l n j) (h n) (b n) (D n) c))))
        (retainedCellEndpoint (windowCenter l n j) (h n))
        (retainedCellWeight (windowCenter l n j) (h n) (b n) (D n))
        (windowCenter l n j - 2*h n) t w| ≤ κ*n*(h n)^2*L n} := by
    ext w
    simp only [failed, mixedWindowFailure, mem_compl_iff, mem_setOf_eq, not_exists, not_and, not_lt]
  rw [heq, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn₀,
    ENNReal.ofReal_ofNat, div_eq_mul_inv, show (2 : ℝ≥0∞)⁻¹ = 1/2 by simp [one_div],
    mul_comm (Real.log (n : ℝ))]
  exact hj

#print axioms mixed_window_occurrence

end
end GW.LEANFULLB
