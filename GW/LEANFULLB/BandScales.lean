import GW.LEANFULLB.CountBand
import GW.LEANFULLB.WindowScales

/-! The deterministic endpoints in ESM S8 and the size of their mean
score budget on the paper's cube-root scale. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLB

noncomputable def countBandRadius (n : ℕ) : ℕ :=
  ⌈Real.sqrt n * Real.log n⌉₊

/-- The integer band contains the Poisson count with probability tending
to one under the same common law that supplies the band records. -/
theorem tendsto_common_count_outside_band {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] :
    Tendsto (fun n : ℕ => let k := countBandRadius n
      commonCountLaw P (n : ℝ≥0) (n+k) {w | w.1 ∉ Icc (n-k) (n+k)}) atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := ((tendsto_inv_atTop_zero.comp hlog).pow 2)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), Function.comp_apply] at hsmall
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsmall
  simp only [ENNReal.ofReal_zero, Function.comp_apply] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  let k := countBandRadius n
  refine (measure_mono ?_).trans (common_count_sqrt_log_failure P hn (n+k))
  intro w hw
  change w.1 ∉ Icc (n-k) (n+k) at hw
  have hr : Real.sqrt n * Real.log n ≤ (k : ℝ) := Nat.le_ceil _
  change Real.sqrt n * Real.log n ≤ |(w.1 : ℝ) - n|
  by_contra! h
  have hdiff : |(w.1 : ℝ) - n| < (k : ℝ) := h.trans_le hr
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hdiff
  have h₀ : n ≤ w.1 + k := by exact_mod_cast (show (n : ℝ) ≤ (w.1 : ℝ) + k by linarith)
  have h₃ : w.1 ≤ n+k := by exact_mod_cast (show (w.1 : ℝ) ≤ (n : ℝ) + k by linarith)
  exact hw ⟨by omega, h₃⟩

/-- If the one-record envelope has mean at most `C h`, the band's
total mean eventually uses less than half of any fixed positive
multiple of `n h² log n`. -/
theorem eventually_count_band_mean_budget {ε κ C : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let k := countBandRadius n
      let h := ε * cubeRate n
      (((n+k)-(n-k) : ℕ) : ℝ) * (C*h) ≤ (κ*n*h^2*Real.log n)/2 := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsmall := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/6 : ℝ))).comp hnat).const_mul (4*C)
  simp only [mul_zero, Function.comp_apply] at hsmall
  have hlog := (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 1
  filter_upwards [hnat.eventually_gt_atTop 1, hlog,
    hsmall.eventually_lt_const (show 0 < (κ*ε)/2 by positivity)] with n hn hL hs
  dsimp only [Function.comp_apply] at hn hL hs
  let h := ε * cubeRate n
  let r := Real.sqrt n * Real.log n
  let k := countBandRadius n
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hh : 0 < h := mul_pos hε (Real.rpow_pos_of_pos hn₀ _)
  have hsqrt : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn.le
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hsqrt hL
  have hk : (k : ℝ) ≤ 2*r := by
    have h := Nat.ceil_lt_add_one ((zero_le_one : (0 : ℝ) ≤ 1).trans hr)
    change (↑⌈r⌉₊ : ℝ) < r + 1 at h
    change (↑⌈r⌉₊ : ℝ) ≤ 2*r
    linarith only [hr, h]
  have hsize : n+k-(n-k) ≤ 2*k := by omega
  have hsize' : (((n+k)-(n-k) : ℕ) : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast hsize
  have hfactor : (n : ℝ) ^ (-(1/6) : ℝ) * ((n : ℝ) * cubeRate n) = Real.sqrt n := by
    calc
      _ = (n : ℝ) ^ (-(1/6) : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1/3) : ℝ)) := by
        rw [Real.rpow_one, cubeRate]
      _ = _ := by
        rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀, Real.sqrt_eq_rpow]
        congr 1
        norm_num
  have hcube : 0 ≤ cubeRate n := Real.rpow_nonneg hn₀.le _
  have hsmall' := mul_le_mul_of_nonneg_right hs.le
    (mul_nonneg (mul_nonneg hn₀.le hcube) (mul_nonneg hh.le ((zero_le_one : (0 : ℝ) ≤ 1).trans hL)))
  have hscale : 4*C*Real.sqrt n*(h*Real.log n) ≤ (κ*n*h^2*Real.log n)/2 := by
    have hleft : 4*C*(n : ℝ)^(-(1/6) : ℝ)*(((n : ℝ)*cubeRate n)*(h*Real.log n)) =
        4*C*Real.sqrt n*(h*Real.log n) := by
      calc
        _ = 4*C*((n : ℝ)^(-(1/6) : ℝ)*((n : ℝ)*cubeRate n))*(h*Real.log n) := by ring
        _ = _ := by rw [hfactor]
    have hright : (κ*ε)/2 * (((n : ℝ)*cubeRate n)*(h*Real.log n)) =
        (κ*n*h^2*Real.log n)/2 := by dsimp [h]; ring
    rwa [hleft, hright] at hsmall'
  change (((n+k)-(n-k) : ℕ) : ℝ) * (C*h) ≤ _
  calc
    _ ≤ (4*r)*(C*h) := mul_le_mul_of_nonneg_right
      (hsize'.trans (by linarith only [hk])) (mul_nonneg hC hh.le)
    _ = 4*C*Real.sqrt n*(h*Real.log n) := by dsimp only [r]; ring
    _ ≤ _ := hscale

#print axioms tendsto_common_count_outside_band
#print axioms eventually_count_band_mean_budget

end GW.LEANFULLB
