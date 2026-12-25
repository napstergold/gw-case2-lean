import GW.LEANFULLB.FixedTruthCurvatureEvent
import GW.LEANFULLB.FixedTruthJumpExclusion
import GW.LEANFULLB.FixedTruthInsertionEvent

/-! The scales for the two fitting balls and the anchored comparison. -/

open Filter Set
open scoped Topology

namespace GW.LEANFULLB

open private curvature_log_limit from GW.LEANFULLB.FixedTruthCurvatureEvent
open private anchor_translation_scales from GW.LEANFULLB.FixedTruthJumpExclusion

private theorem shift_log_power_tendsto (C a b : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => C*(n : ℝ)^(-a)*Real.log n^b) atTop (𝓝 0) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have h := ((isLittleO_log_rpow_rpow_atTop (s := a) b ha).tendsto_div_nhds_zero.comp hN).const_mul C
  simp only [Function.comp_apply, mul_zero] at h
  convert h using 1
  funext n
  rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  ring

/-- The block and three mesh windows lie in the rectangle-count
neighborhood. The local and global fitting balls give the gap and tail
margins used in the score comparison. -/
theorem eventual_fixed_truth_shift_scales {y r c B : ℝ} (hy : y ∈ Ioo 0 1)
    (hr : 0 < r) (hc₀ : c < y) (hc₁ : y+c < 1) (hB : 0 < B) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let δ := B*slowerRate n
      let e := tailAnchorRadius n
      let s := precedingCellWidth n
      let ρ := (n : ℝ)^(-(1/5) : ℝ)
      let E := A*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ)
      1 < (n : ℝ) ∧ 0 < δ ∧ 0 < e ∧ 0 < s ∧
      2*e < δ ∧ e ≤ s ∧ 4*E+3*δ ≤ ρ/2 ∧
      c ≤ y-e-δ ∧ y+δ+c ≤ 1 ∧
      3*δ+e ≤ r ∧ Icc (y-3*δ) (y+3*δ) ⊆ Ioo 0 1 ∧
      Real.log n^2 = (n : ℝ)*e := by
  have hδlim : Tendsto (fun n : ℕ => B*slowerRate n) atTop (𝓝 0) := by
    simpa only [slowerRate, cubeRate, mul_assoc] using
      shift_log_power_tendsto B (1/3) (1/3) (by norm_num)
  obtain ⟨helim, _, hmesh⟩ := anchor_translation_scales
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hgap := (shift_log_power_tendsto (4*A) (1/45) (1/9) (by norm_num)).add
    (shift_log_power_tendsto (3*B) (2/15) (1/3) (by norm_num))
  simp only [add_zero] at hgap
  have hmargin : 0 < min (y-c) (1-y-c) := lt_min (sub_pos.mpr hc₀) (by linarith)
  have hinside : 0 < min y (1-y) := lt_min hy.1 (sub_pos.mpr hy.2)
  have hmarg := helim.add hδlim
  have hwin := (hδlim.const_mul 3).add helim
  have hinner := hδlim.const_mul 3
  simp only [mul_zero, zero_add] at hmarg hwin hinner
  filter_upwards [hN.eventually_gt_atTop 1, hmesh,
    (curvature_log_limit 1 (5/3)).eventually (gt_mem_nhds hB),
    hgap.eventually_le_const (show 0 < (1/2 : ℝ) by norm_num),
    hmarg.eventually_le_const hmargin,
    hwin.eventually_le_const hr, hinner.eventually (gt_mem_nhds hinside)] with n hn hmesh hsδ hg hm hw hi
  dsimp only at *
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hL : 0 < Real.log n := Real.log_pos hn
  let δ := B*slowerRate n
  let e := tailAnchorRadius n
  let s := precedingCellWidth n
  let ρ := (n : ℝ)^(-(1/5) : ℝ)
  let E := A*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ)
  have hslow : 0 < slowerRate n := by
    unfold slowerRate cubeRate
    exact mul_pos (Real.rpow_pos_of_pos hn₀ _) (Real.rpow_pos_of_pos hL _)
  have he : 0 < e := div_pos (sq_pos_of_pos hL) hn₀
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hn₀ _
  have hf :
      s = slowerRate n*(Real.log n^(5/3 : ℝ)/(n : ℝ)^(1/3 : ℝ)) := by
    unfold s precedingCellWidth slowerRate cubeRate
    simp only [div_eq_mul_inv]
    rw [← Real.rpow_neg hn₀.le]
    calc
      _ = ((n : ℝ)^(-(1/3) : ℝ)*(n : ℝ)^(-(1/3) : ℝ)) *
          (Real.log n^(1/3 : ℝ)*Real.log n^(5/3 : ℝ)) := by
        rw [← Real.rpow_add hn₀, ← Real.rpow_add hL]
        norm_num [Real.rpow_two]
      _ = _ := by ring
  have hsδ' : s < δ := by
    unfold δ
    rw [hf, mul_comm B, mul_lt_mul_left hslow]
    simpa only [one_mul] using hsδ
  have hratio (u v b d : ℝ) :
      (u*(n : ℝ)^v*Real.log n^b)/(n : ℝ)^d =
        u*(n : ℝ)^(v-d)*Real.log n^b := by
    rw [Real.rpow_sub hn₀]
    ring
  have hg' : (4*E+3*δ)/ρ ≤ 1/2 := by
    unfold ρ
    rw [add_div, show 4*E = (4*A)*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ) by
        dsimp only [E]; ring,
      show 3*δ = (3*B)*(n : ℝ)^(-(1/3) : ℝ)*Real.log n^(1/3 : ℝ) by
        dsimp only [δ, slowerRate, cubeRate]; ring, hratio, hratio]
    convert hg using 1
    norm_num
  refine ⟨hn, mul_pos hB hslow, he, ?_, hmesh.trans_lt hsδ', ?_, ?_, ?_, ?_, hw, ?_, ?_⟩
  · linarith only [he, hmesh]
  · linarith only [he, hmesh]
  · have h := (div_le_iff₀ hρ).mp hg'
    change 4*E+3*δ ≤ ρ/2
    linarith only [h]
  · have h := hm.trans (min_le_left (y-c) (1-y-c))
    linarith only [h]
  · have h := hm.trans (min_le_right (y-c) (1-y-c))
    linarith only [h, he]
  · intro t ht
    have hl := hi.trans_le (min_le_left y (1-y))
    have hu := hi.trans_le (min_le_right y (1-y))
    exact ⟨by linarith only [ht.1, hl], by linarith only [ht.2, hu]⟩
  · exact (mul_div_cancel₀ _ hn₀.ne').symm

end GW.LEANFULLB
