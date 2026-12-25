import GW.LEANFULLB.BandScales
import GW.LEANFULLB.BandTransfer
import GW.LEANFULLB.WindowGeometry

/-! The deterministic band can be controlled on the whole growing grid
before any window is chosen. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLB

/-- On the window scales of S8, a per-record mean of order `h` and cap
`1/b` suffice for the fixed-count band, uniformly over all windows. -/
theorem tendsto_common_band_any_window {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P]
    {l u ε κ C : ℝ} (hlu : l < u) (hε : 0 < ε) (hκ : 0 < κ) (hC : 0 ≤ C)
    (env : ∀ n : ℕ, Fin (windowCount l u n) → α → ℝ)
    (henv : ∀ n j, Measurable (env n j))
    (hbound : ∀ᶠ n : ℕ in atTop,
      let h := ε * cubeRate n
      let b := h * Real.log n ^ (1/4 : ℝ)
      (∀ j x, env n j x ∈ Icc 0 (1/b)) ∧ (∀ j, (∫ x, env n j x ∂P) ≤ C*h)) :
    Tendsto (fun n : ℕ =>
      let h := ε * cubeRate n
      let t := κ * n * h^2 * Real.log n
      let k := countBandRadius n
      commonCountLaw P (n : ℝ≥0) (n+k)
        (⋃ j : Fin (windowCount l u n), {w | t ≤ ∑ i : Fin ((n+k)-(n-k)), env n j (commonBand (lo := n-k) w i)}))
      atTop (𝓝 0) := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (11/12 : ℝ))).comp hNat).const_mul ((u-l)/3)
  simp only [mul_zero, Function.comp_apply] at hlim
  have hlim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  simp only [ENNReal.ofReal_zero, Function.comp_apply] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le _) ?_
  have hlarge := ((tendsto_rpow_atTop (by norm_num : 0 < (1/4 : ℝ))).comp
    (Real.tendsto_log_atTop.comp hNat)).eventually_ge_atTop (12/(κ*ε^3))
  filter_upwards [hNat.eventually_gt_atTop 1, hlarge, hbound, eventually_count_band_mean_budget hε hκ hC]
    with n hn hlarge hbnd hbudget
  dsimp only [Function.comp_apply] at hn hlarge
  let h := ε * cubeRate n
  let L := Real.log n
  let b := h * L ^ (1/4 : ℝ)
  let t := κ*n*h^2*L
  let k := countBandRadius n
  let Q := commonCountLaw P (n : ℝ≥0) (n+k)
  let T (j : Fin (windowCount l u n)) :=
    {w | t ≤ ∑ i : Fin ((n+k)-(n-k)), env n j (commonBand (lo := n-k) w i)}
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hh : 0 < h := mul_pos hε (Real.rpow_pos_of_pos hn₀ _)
  have hL : 0 < L := Real.log_pos hn
  have hb : 0 < b := mul_pos hh (Real.rpow_pos_of_pos hL _)
  have ht : 0 < t := by dsimp only [t]; positivity
  have hsize := (div_le_iff₀ (mul_pos hκ (pow_pos hε 3))).mp hlarge
  have htb : t*b = (κ*ε^3)*(L * L ^ (1/4 : ℝ)) := by
    calc
      _ = κ*((n : ℝ)*h^3)*(L * L ^ (1/4 : ℝ)) := by dsimp only [t, b]; ring
      _ = _ := by rw [window_cube_normalization (Nat.cast_pos.mp hn₀)]
  have hcost : L ≤ t / (12 * (1/b)) := by
    have heq : t / (12 * (1/b)) = t*b/12 := by field_simp
    rw [heq, htb, le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
    have := mul_le_mul_of_nonneg_left hsize hL.le
    nlinarith only [this]
  have hexp : Real.exp (-t / (12*(1/b))) ≤ (n : ℝ)⁻¹ := by
    rw [← Real.exp_log hn₀, ← Real.exp_neg]
    rw [neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg hcost)
  have hprob (j : Fin (windowCount l u n)) : Q (T j) ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := by
    have hmean : (((n+k)-(n-k) : ℕ) : ℝ) * (∫ x, env n j x ∂P) ≤ t/2 :=
      (mul_le_mul_of_nonneg_left (hbnd.2 j) (Nat.cast_nonneg _)).trans hbudget
    exact (common_band_weight_tail P (n : ℝ≥0) (n-k) (n+k) (henv n j)
      (one_div_pos.mpr hb) ht (hbnd.1 j) hmean).trans (ENNReal.ofReal_le_ofReal hexp)
  have hm : (windowCount l u n : ℝ) ≤ ((u-l)/3) * (n : ℝ) ^ (1/12 : ℝ) :=
    Nat.floor_le (mul_nonneg (div_nonneg (sub_nonneg.mpr hlu.le) (by norm_num)) (Real.rpow_nonneg hn₀.le _))
  change Q (⋃ j, T j) ≤ ENNReal.ofReal (((u-l)/3) * (n : ℝ) ^ (-(11/12) : ℝ))
  calc
    _ ≤ ∑ j, Q (T j) := measure_iUnion_fintype_le Q T
    _ ≤ ∑ _j : Fin (windowCount l u n), ENNReal.ofReal ((n : ℝ)⁻¹) := Finset.sum_le_sum fun j _ => hprob j
    _ = ENNReal.ofReal ((windowCount l u n : ℝ) * (n : ℝ)⁻¹) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((((u-l)/3) * (n : ℝ) ^ (1/12 : ℝ)) * (n : ℝ)⁻¹) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hn₀.le))
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hn₀]
      congr 2
      norm_num

#print axioms tendsto_common_band_any_window

end GW.LEANFULLB
