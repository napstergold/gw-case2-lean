import GW.LEANFULLB.SelectedWindow

/-! The squared inverse gaps on the fixed-sample grid of S8. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open GW.BT3L_GAUSS (iIndepFun_eval_pi map_eval_pi)
open LEANG1 (orderedTriangle)
open private abs_retainedCellWeight_le from GW.LEANFULLB.MixedTrial
open private mixed_density_caps from GW.LEANFULLB.MixedBand

/-- The integral of the squared reciprocal middle weight has the
logarithmic bound under the actual marked law. -/
theorem mixed_reciprocal_envelope_mean {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {a h b C : ℝ}
    (hh : 0 ≤ h) (hb : 0 < b) (hb₁ : b ≤ 1) (hC : 0 ≤ C)
    (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C) :
    (∫ x, retainedCellWeight a h b 1 x ^ 2 ∂(cellBase μ).withDensity
      (fun x => ENNReal.ofReal (cellMass id x))) ≤ 8*C*h*Real.log (1/b) := by
  have hlog := Real.log_nonneg (one_le_div₀ hb |>.mpr hb₁)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    ((measurable_retainedCellWeight _ _ _ _).pow_const 2).aestronglyMeasurable]
  rw [← ENNReal.toReal_ofReal (show 0 ≤ 8*C*h*Real.log (1/b) by positivity)]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  have hm := mixed_retained_square_budget hμ (a := a) (h := h) hb hb₁ hC (fun p hp _ => hcap p hp)
  refine hm.trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (show 0 ≤ 4*h by positivity),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Bernstein controls the squared inverse gaps at every candidate
window of the ordinary fixed sample. -/
theorem mixed_reciprocal_grid {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {l u ε : ℝ}
    (hl : 0 < l) (hlu : l < u) (hu : u < 1) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), Tendsto (fun n : ℕ =>
      let h := ε * cubeRate n
      let L := Real.log n
      let b := h * L ^ (1/4 : ℝ)
      mixedSamples μ n (⋃ j : Fin (windowCount l u n), {row |
        C*n*h*L ≤ ∑ i : Fin n, retainedCellWeight (windowCenter l n j) h b 1 (row i) ^ 2}))
      atTop (𝓝 0) := by
  let P := (cellBase μ).withDensity (fun x => ENNReal.ofReal (cellMass id x))
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  obtain ⟨M, hM, _, _, hcap⟩ := mixed_density_caps hμ
  let C := 16*M+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  obtain ⟨_, _, hcut⟩ := eventually_interior_window_cutoffs hl hlu hu hε
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hNat
  have hsqrt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hL
  have hgap := (tendsto_window_gap_log hε).eventually_lt_const (by norm_num : (1/4 : ℝ) < 1/2)
  have hpow := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (11/12 : ℝ))).comp hNat).const_mul ((u-l)/3)
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow
  simp only [mul_zero, ENNReal.ofReal_zero, Function.comp_apply] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hcut, hgap, hsqrt.eventually_ge_atTop (12/(C*ε^3)),
    hNat.eventually_gt_atTop 1] with n hcut hgap hs hn
  rcases hcut with ⟨hh, h4, hbD, hD₁, _, _, _⟩
  let h := ε * cubeRate n
  let L := Real.log n
  let b := h * L ^ (1/4 : ℝ)
  let D := (n : ℝ) ^ (-(1/12) : ℝ)
  let t := C*n*h*L
  let W := fun j : Fin (windowCount l u n) => {row : Rows Cell n |
    t ≤ ∑ i : Fin n, retainedCellWeight (windowCenter l n j) h b 1 (row i) ^ 2}
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hLpos : 0 < L := Real.log_pos hn
  change 0 < h at hh
  change 4*h < b at h4
  have hb : 0 < b := by linarith
  have hb₁ : b ≤ 1 := hbD.trans hD₁
  have hD : 0 < D := hb.trans_le hbD
  have ht : 0 < t := by dsimp only [t]; positivity
  have hlog : Real.log (1/b) ≤ L := by
    rw [Real.log_div one_ne_zero hb.ne', Real.log_one, zero_sub]
    have hg : Real.log (D/b) < (1/2)*L := (div_lt_iff₀ hLpos).mp hgap
    rw [Real.log_div hD.ne' hb.ne', show Real.log D = -(1/12)*L by
      dsimp only [D, L]; rw [Real.log_rpow hn₀]] at hg
    linarith
  have hεH : (n : ℝ)*h^3 = ε^3 := window_cube_normalization (Nat.cast_pos.mp hn₀)
  have hpower : (L ^ (1/4 : ℝ))^2 = L ^ (1/2 : ℝ) := by
    rw [pow_two, ← Real.rpow_add hLpos]
    norm_num
  have hcost : L ≤ t / (12 * (1/b)^2) := by
    have hsize : 12 ≤ (C*ε^3)*L ^ (1/2 : ℝ) := by
      have hs' : 12/(C*ε^3) ≤ L ^ (1/2 : ℝ) := hs
      rw [div_le_iff₀ (by positivity)] at hs'
      simpa only [mul_comm (L ^ (1/2 : ℝ)) (C*ε^3)] using hs'
    have heq : t / (12 * (1/b)^2) = (C*ε^3)*L*L ^ (1/2 : ℝ)/12 := by
      calc
        _ = t*b^2/12 := by field_simp
        _ = (C*((n : ℝ)*h^3))*L*(L ^ (1/4 : ℝ))^2/12 := by dsimp only [t, b]; ring
        _ = _ := by rw [hεH, hpower]
    rw [heq, le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
    nlinarith only [mul_le_mul_of_nonneg_right hsize hLpos.le]
  have hexp : Real.exp (-t / (12 * (1/b)^2)) ≤ (n : ℝ)⁻¹ := by
    rw [← Real.exp_log hn₀, ← Real.exp_neg, neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg hcost)
  have hp (j : Fin (windowCount l u n)) : mixedSamples μ n (W j) ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := by
    let a := windowCenter l n j
    let f := fun x => retainedCellWeight a h b 1 x ^ 2
    let ν := Measure.pi fun _ : Fin n => P
    let Y : Fin n → Rows Cell n → ℝ := fun i row => f (row i)
    have hf : Measurable f := (measurable_retainedCellWeight _ _ _ _).pow_const 2
    have hY (i : Fin n) : Measurable (Y i) := hf.comp (measurable_pi_apply i)
    have hi : iIndepFun Y ν := (iIndepFun_eval_pi (fun _ : Fin n => P)).comp (g := fun _ => f) (fun _ => hf)
    have hbnd (i : Fin n) (row : Rows Cell n) : Y i row ∈ Icc 0 ((1/b)^2) := by
      change retainedCellWeight a h b 1 (row i) ^ 2 ∈ Icc 0 _
      exact ⟨sq_nonneg _, by rw [← sq_abs (retainedCellWeight a h b 1 (row i))]
                             exact pow_le_pow_left₀ (abs_nonneg _) (abs_retainedCellWeight_le hb _) 2⟩
    have hEY (i : Fin n) : (∫ row, Y i row ∂ν) = ∫ x, f x ∂P := by
      have he : Measurable (fun row : Rows Cell n => row i) := measurable_pi_apply i
      change (∫ row, f (row i) ∂ν) = _
      rw [← integral_map he.aemeasurable hf.aestronglyMeasurable, show ν.map (fun row => row i) = P from map_eval_pi _ i]
    have hE : (∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ row, Y i row ∂ν) ≤ t/2 := by
      simp only [hEY, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm := mixed_reciprocal_envelope_mean hμ (a := a) hh.le hb hb₁ hM hcap
      have hlog' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 8*M*h by positivity)
      have hC' : (8*M*h)*L ≤ (C*h*L)/2 := by
        dsimp only [C]
        nlinarith only [mul_nonneg hh.le hLpos.le]
      have hE' := mul_le_mul_of_nonneg_left (hm.trans (hlog'.trans hC')) (Nat.cast_nonneg (α := ℝ) n)
      convert hE' using 1
      dsimp only [t]
      ring
    have htail := iid_band_weight_tail Finset.univ hY hi (pow_pos (one_div_pos.mpr hb) 2) ht
      (fun i _ => hbnd i) hE
    change ν (W j) ≤ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ := ν) (W j))]
    exact ENNReal.ofReal_le_ofReal (htail.trans hexp)
  have hm : (windowCount l u n : ℝ) ≤ ((u-l)/3) * (n : ℝ) ^ (1/12 : ℝ) :=
    Nat.floor_le (mul_nonneg (div_nonneg (sub_nonneg.mpr hlu.le) (by norm_num)) (Real.rpow_nonneg hn₀.le _))
  change mixedSamples μ n (⋃ j, W j) ≤ ENNReal.ofReal (((u-l)/3)*(n : ℝ) ^ (-(11/12) : ℝ))
  calc
    _ ≤ ∑ j, mixedSamples μ n (W j) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin (windowCount l u n), ENNReal.ofReal ((n : ℝ)⁻¹) :=
      Finset.sum_le_sum fun j _ => hp j
    _ = ENNReal.ofReal ((windowCount l u n : ℝ)*(n : ℝ)⁻¹) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((u-l)/3) * (n : ℝ) ^ (1/12 : ℝ) * (n : ℝ)⁻¹) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hn₀.le))
    _ = _ := by rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hn₀]; congr 2; norm_num

#print axioms mixed_reciprocal_envelope_mean
#print axioms mixed_reciprocal_grid

end GW.LEANFULLB
