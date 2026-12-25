import GW.LEANFULLC.CombReturnSlabExcursion
import GW.LEANFULLC.CombResolvedRegions

/-! The two test levels and the slabs stay between the checkpoints
uniformly over the retained interval. -/

open Filter Set
open scoped Topology

namespace GW.LEANFULLC

theorem comb_return_slab_geometry {D : CombDesign} (hD : D.allowed)
    {F : ℝ → ℝ} (hlo : |F (78/100)-78/100| ≤ 1/1000)
    (hhi : |F (869/1000)-869/1000| ≤ 1/1000)
    {j : ℕ} {u x B : ℝ} (hu : u ∈ Icc (D.start j) (combReturnEnd D))
    (hx : 0 ≤ x) (hx₁ : x ≤ 1/1000) (hB : 0 ≤ B) (hB₁ : B ≤ 1/1000) :
    (Ioc (u-x/2) (u+x/2) ⊆ combCheckpointBand) ∧
    ∀ backward : Bool,
      (Ioc (combReturnSlabLower backward u x) (combReturnSlabUpper backward u x)
        ⊆ combCheckpointBand) ∧
      let y := u + (if backward then (1 : ℝ) else -1)*(3*B+x)
      y ∈ Icc (79/100 : ℝ) (87/100) ∧ F (78/100) ≤ y ∧ y < F (869/1000) := by
  have hu₀ := (comb_stage_locations hD j).1.trans hu.1
  have hu₁ := hu.2.trans (comb_return_end_bounds hD).2
  have hlo' := (abs_le.mp hlo).2
  have hhi' := (abs_le.mp hhi).1
  have hband : Ioc (u-x/2) (u+x/2) ⊆ combCheckpointBand := by
    intro v hv
    exact ⟨by linarith only [hu₀,hx₁,hv.1], by linarith only [hu₁,hx₁,hv.2]⟩
  refine ⟨hband, fun b => ⟨?_, ?_⟩⟩
  · intro v hv
    apply hband
    cases b
    · exact ⟨hv.1, (show v ≤ u from hv.2).trans (by linarith only [hx])⟩
    · exact ⟨by linarith only [show u < v from hv.1,hx], hv.2⟩
  · cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      exact ⟨⟨by linarith only [hu₀,hu₁,hB,hB₁,hx,hx₁],
          by linarith only [hu₀,hu₁,hB,hB₁,hx,hx₁]⟩,
        by linarith only [hu₀,hu₁,hB,hB₁,hx,hx₁,hlo'],
        by linarith only [hu₀,hu₁,hB,hB₁,hx,hx₁,hhi']⟩

/-- The square of the coarse fitting error is negligible already at
the smallest radius used for the slab comparison. -/
theorem comb_return_slab_scales {D : CombDesign} (hD : D.allowed)
    {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      let h := (n:ℝ)^(-1/3:ℝ)
      let R := (n:ℝ)^(-1/7:ℝ)
      let e₀ := LEANJ4A.coarseRadius n
      let b := LEANJ4A.preliminaryRadius B n
      0 < h ∧ (n:ℝ)*h^3 = 1 ∧ e₀ ≤ R ∧ R ≤ 1/1000 ∧ e₀ ≤ D.peakWidth ∧
        0 ≤ b ∧ b ≤ 1/1000 ∧ 80*e₀^2 ≤ h/12 := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hr := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/7)).comp hcast
  have he := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp hcast
  have hw : 0 < D.peakWidth := hD.2.2.2.2.2.1
  have hb := (LeanHalv.power_log_vanishes (by norm_num : (-1/3:ℝ) < 0) (1/6)).comp hcast
  have hb₀ : Tendsto (LEANJ4A.preliminaryRadius B) atTop (𝓝 0) := by
    have H := hb.const_mul B
    rw [mul_zero] at H
    convert H using 1
    funext n
    simp only [LEANJ4A.preliminaryRadius, Function.comp_apply, neg_div, mul_assoc]
  have hsmall := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/15)).comp hcast
  filter_upwards [eventually_ge_atTop (1:ℕ), hr.eventually_le_const (by norm_num : (0:ℝ) < 1/1000),
    he.eventually_le_const hw, hb₀.eventually_le_const (by norm_num : (0:ℝ) < 1/1000),
    hsmall.eventually_le_const (by norm_num : (0:ℝ) < 1/960)] with n hn hr he hb hs
  intro h R e₀ b
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn₁
  have h₀ : 0 < h := Real.rpow_pos_of_pos hn₀ _
  refine ⟨h₀, ?_, Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [h]
    rw [← Real.rpow_mul_natCast hn₀.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hn₀.ne']
  · simpa only [R, neg_div] using hr
  · simpa only [e₀, LEANJ4A.coarseRadius] using he
  · dsimp [b, LEANJ4A.preliminaryRadius]
    positivity
  · exact hb
  · have heq : e₀^2 = h * (n:ℝ)^(-(1/15):ℝ) := by
      dsimp [e₀, h, LEANJ4A.coarseRadius]
      rw [← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀]
      congr 1
      norm_num
    rw [heq]
    change (n:ℝ)^(-(1/15):ℝ) ≤ 1/960 at hs
    linarith only [mul_le_mul_of_nonneg_left hs h₀.le]

#print axioms comb_return_slab_geometry
#print axioms comb_return_slab_scales

end GW.LEANFULLC
