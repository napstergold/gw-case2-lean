import GW.LEANANN3.Scales
import GW.LEANJ4A.Coarse

/-! The annular upper radius and log clock work on the full range of
preliminary errors used by the signed comparison. -/

open Filter
open scoped Topology

namespace GW.LEANFULLA

open LEANANCH (anchorScale fitScale)
open LEANJ4A (coarseRadius)

/-- The radius range is nonempty even when the local error is as large
as twice the coarse fitting radius. -/
theorem mixed_eventual_propagation_scales {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log n
      let b := c/L
      let s := anchorScale n
      0 < (n : ℝ) ∧ 1 ≤ L ∧ 0 < s ∧ 8*s ≤ b ∧ b ≤ D ∧
      ∀ Δ ∈ Set.Icc (fitScale n) (2*coarseRadius n),
        0 < Δ ∧ Δ*L^6 ≤ s ∧ -Real.log (Δ*L^6) ≤ L := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsmall := (LEANANCH.anchor_buffer_limits c).1.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hnat.eventually hsmall,
    hnat.eventually (LEANANN3.manuscript_annular_uniform_inputs hc hD)] with n hsmall hscale
  dsimp only at hsmall hscale ⊢
  let L := Real.log n
  let s := anchorScale n
  obtain ⟨hn, hL, hbD, _, _, hinputs⟩ := hscale
  have hpow : (Real.log n)^(6 : ℝ) = (Real.log n)^6 := Real.rpow_natCast _ 6
  have hfactor : (n : ℝ)^(-1/5 + 1/1200 : ℝ) * s = coarseRadius n := by
    dsimp only [s]
    rw [anchorScale, neg_div, ← Real.rpow_add hn]
    norm_num [coarseRadius]
  have hs : 0 < s := Real.rpow_pos_of_pos hn _
  have hcoarse : 2*coarseRadius n*L^6 ≤ s := by
    have h := mul_le_mul_of_nonneg_right hsmall hs.le
    rw [one_mul, hpow] at h
    calc
      _ = (2*((n : ℝ)^(-1/5 + 1/1200 : ℝ) * L^6))*s := by rw [← hfactor]; ring
      _ ≤ _ := h
  have hfit₀ : 0 < fitScale n := Real.rpow_pos_of_pos hn _
  have hnNat : 0 < n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hnNat
  have hratio : fitScale n ≤ 2*coarseRadius n := by
    have hle : fitScale n ≤ coarseRadius n := by
      unfold fitScale coarseRadius
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
    exact hle.trans (by linarith [show 0 ≤ coarseRadius n from Real.rpow_nonneg hn.le _])
  have hfit : fitScale n*L^6 ≤ s :=
    (mul_le_mul_of_nonneg_right hratio (pow_nonneg (zero_le_one.trans hL) _)).trans hcoarse
  have hsb := (hinputs (fitScale n) s le_rfl hfit le_rfl).2.1
  refine ⟨hn, hL, hs, hsb, hbD, ?_⟩
  rintro Δ ⟨hΔ, hΔmax⟩
  have hΔ₀ := hfit₀.trans_le hΔ
  have ht : Δ*L^6 ≤ s :=
    (mul_le_mul_of_nonneg_right hΔmax (pow_nonneg (zero_le_one.trans hL) _)).trans hcoarse
  have hlog := Real.log_le_log hfit₀
    (hΔ.trans (le_mul_of_one_le_right hΔ₀.le (one_le_pow₀ hL : 1 ≤ L^6)))
  rw [fitScale, Real.log_rpow hn] at hlog
  exact ⟨hΔ₀, ht, by change -Real.log (Δ*L^6) ≤ L; linarith only [hlog, hL]⟩

#print axioms mixed_eventual_propagation_scales

end GW.LEANFULLA
