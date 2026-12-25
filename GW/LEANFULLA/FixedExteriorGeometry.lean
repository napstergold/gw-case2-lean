import GW.LEANFULLA.ExteriorWindowGeometry

/-! The fixed comparison parent fits inside the retained cutoff. -/

open Filter Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open private retained_tilt_scales from GW.LEANFULLA.RetainedTilt

/-- The fixed parent and constant trial level satisfy the same exterior
score bounds used for a growing parent. -/
theorem eventually_mixed_fixed_exterior_geometry {y D R z BLoc : ℝ}
    (hD : 0 < D) (hL : 0 < y-D) (hR : y+D < 1) (hR₀ : 0 < R) (hBLoc : 1 ≤ BLoc) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log n
      let r := LEANI1.scale n
      let h := r*L^(1/3 : ℝ)
      let b := LEANI1.cutoff (5/12) n
      let a := y-r*R
      let u := y+r*R
      let G := (BLoc+|z|)*h
      let x := y+r*z
      1 < (n:ℝ) ∧ 0 < r ∧ 0 < L ∧ h = LEANFULLB.cubeRate n ∧
        0 ≤ a ∧ a < u ∧ u ≤ 1 ∧ u-a = (2*R)*r ∧
        0 < BLoc*h ∧ BLoc*h ≤ b ∧ b ≤ D ∧ 4*G ≤ b ∧ 0 ≤ G ∧ BLoc*h ≤ D/6 ∧
        (∀ t ∈ Icc a u, |t-y| < b ∧ |t-y| ≤ R*h ∧ |x-y|+BLoc*h ≤ G) := by
  let A := BLoc+|z|
  have hB : 0 < BLoc := zero_lt_one.trans_le hBLoc
  have hA : 0 < A := by dsimp [A]; positivity
  have hD' : D < 1 := by linarith only [hL,hR]
  have hy₀ : 0 < y := sub_pos.mp hL |>.trans' hD
  have hy₁ : y < 1 := (lt_add_of_pos_right y hD).trans hR
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hclock := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).comp hlog
  have hcube : Tendsto LEANFULLB.cubeRate atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := hcube.const_mul BLoc
  rw [mul_zero] at hsmall
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
    hclock.eventually_ge_atTop (4*A), hsmall.eventually_le_const (show 0 < D/6 by positivity),
    retained_tilt_scales hBLoc,
    LEANI1.eventually_cutoff_geometry (α := 5/12) (z := 0) (R := 0) hD hD' (by norm_num),
    LEANI1.eventually_cutoff_geometry (α := 5/12) (z := z) (R := R) hy₀ hy₁ (by norm_num)]
    with n hn hwide hsmall hscale ⟨hb,hbD,_,_,_⟩ ⟨_,_,_,_,hRc⟩
  obtain ⟨hL₁,hr,he,_,_⟩ := hscale
  dsimp only
  let L := Real.log n
  let r := LEANI1.scale n
  let h := r*L^(1/3 : ℝ)
  let b := LEANI1.cutoff (5/12) n
  have hLp : 0 < L := Real.log_pos hn
  have hh : 0 < h := by dsimp [h]; positivity
  have hrh : r ≤ h := le_mul_of_one_le_right hr.le (Real.one_le_rpow hL₁ (by norm_num))
  have hbEq : h*L^(1/12 : ℝ) = b := by
    dsimp only [h,b,LEANI1.cutoff,L]
    rw [mul_assoc, ← Real.rpow_add hLp]
    norm_num
    rfl
  have hG : 4*(A*h) ≤ b := by
    rw [← hbEq,show 4*(A*h) = h*(4*A) by ring]
    exact mul_le_mul_of_nonneg_left hwide hh.le
  have hmG : BLoc*h ≤ A*h := mul_le_mul_of_nonneg_right
    (by dsimp [A]; linarith [abs_nonneg z]) hh.le
  have hG₀ : 0 ≤ A*h := mul_nonneg hA.le hh.le
  have hGb : A*h ≤ b := (le_mul_of_one_le_left hG₀ (by norm_num)).trans hG
  have hRc' : r*R < b/2 := by simpa only [abs_of_pos hR₀] using hRc
  have hdist : r*R ≤ R*h := by simpa only [mul_comm r R] using mul_le_mul_of_nonneg_left hrh hR₀.le
  have hz : |y+r*z-y| ≤ |z| * h := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hr,mul_comm r]
    exact mul_le_mul_of_nonneg_left hrh (abs_nonneg z)
  refine ⟨hn,hr,hLp,he,?_,?_,?_,by ring,mul_pos hB hh,hmG.trans hGb,hbD,hG,hG₀,?_,?_⟩
  · change 0 ≤ y-r*R
    linarith only [hRc',hbD,hL,hD]
  · change y-r*R < y+r*R
    linarith [mul_pos hr hR₀]
  · change y+r*R ≤ 1
    linarith only [hRc',hbD,hR,hD]
  · simpa only [he] using hsmall
  · intro t ht
    have ht' : |t-y| ≤ r*R := abs_le.mpr
      ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    refine ⟨ht'.trans_lt (hRc'.trans (by linarith only [hb])),ht'.trans hdist,?_⟩
    change |y+r*z-y| + BLoc*h ≤ (BLoc+|z|)*h
    calc
      _ ≤ |z| * h + BLoc*h := add_le_add_right hz _
      _ = _ := by ring

#print axioms eventually_mixed_fixed_exterior_geometry

end GW.LEANFULLA
