import GW.LEANFULLA.RetainedTilt

/-! Geometry of the actual growing interval and its midpoint levels. -/

open Filter Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open private retained_tilt_scales from GW.LEANFULLA.RetainedTilt

/-- The growing midpoint and every prefix fit inside the cutoff at the
same fixed radius used for the local fitting ball and signed tilt. -/
theorem eventual_mixed_exterior_window_geometry {y D a z BLoc : ℝ}
    (hD : 0 < D) (hL : 0 < y-D) (hR : y+D < 1) (ha : 1 ≤ a) (hBLoc : 1 ≤ BLoc) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log n
      let r := LEANI1.scale n
      let h := r*L^(1/3 : ℝ)
      let b := LEANI1.cutoff (5/12) n
      let C := 2*BLoc+2
      let A := C+|z|+BLoc
      let l := y+r*a
      let P := C*L^(1/3 : ℝ)-a
      let u := y+C*h
      let w (t : ℝ) := (y+r*z+t)/2
      1 < n ∧ a ≤ P ∧ l+r*P = u ∧ 0 ≤ l ∧ u ≤ 1 ∧
        0 < r ∧ h = LEANFULLB.cubeRate n ∧ 0 < b ∧ b ≤ D ∧ 4*(A*h) ≤ b ∧
        BLoc*h ≤ b ∧ BLoc*h ≤ D/6 ∧ C*h < b ∧ y-b < l ∧ u < y+b ∧
        (∀ t ∈ Icc l u, |t-y| ≤ C*h ∧ |w t-y|+BLoc*h ≤ A*h) := by
  let C := 2*BLoc+2
  let A := C+|z|+BLoc
  have hB : 0 < BLoc := zero_lt_one.trans_le hBLoc
  have hC : 0 < C := by dsimp [C]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hCA : C ≤ A := by dsimp only [A]; linarith only [hB,abs_nonneg z]
  have hBA : BLoc ≤ A := by dsimp only [A]; linarith only [hC,abs_nonneg z]
  have hD' : D < 1 := by linarith only [hL,hR]
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hclock₁ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hlog
  have hclock₂ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).comp hlog
  have hcube : Tendsto LEANFULLB.cubeRate atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hwidth := hcube.const_mul BLoc
  simp only [mul_zero] at hwidth
  filter_upwards [eventually_gt_atTop (1:ℕ),
    hclock₁.eventually_ge_atTop (max 1 (2*a/C)), hclock₂.eventually_ge_atTop (4*A+1),
    hwidth.eventually_le_const (show 0 < D/6 by positivity), retained_tilt_scales hBLoc,
    LEANI1.eventually_cutoff_geometry (α := 5/12) (z := 0) (R := 0) hD hD' (by norm_num)]
    with n hn hp hbig hwidth hscale ⟨hb,hbD,_,_,_⟩
  dsimp only at hscale
  obtain ⟨hlog₁,hr,hh,_,_⟩ := hscale
  dsimp only
  let L := Real.log n
  let r := LEANI1.scale n
  let h := r*L^(1/3 : ℝ)
  let b := LEANI1.cutoff (5/12) n
  let l := y+r*a
  let u := y+C*h
  let P := C*L^(1/3 : ℝ)-a
  let w (t : ℝ) := (y+r*z+t)/2
  have hL₀ : 0 < L := zero_lt_one.trans_le hlog₁
  have hpow₁ : 1 ≤ L^(1/3 : ℝ) := (le_max_left _ _).trans hp
  have hh₀ : 0 < h := by dsimp only [h]; positivity
  have hrh : r ≤ h := le_mul_of_one_le_right hr.le hpow₁
  have hbig' : 4*A < L^(1/12 : ℝ) := (lt_add_of_pos_right _ (by norm_num)).trans_le hbig
  have hbEq : h*L^(1/12 : ℝ) = b := by
    dsimp only [h,b,LEANI1.cutoff,L]
    rw [mul_assoc, ← Real.rpow_add hL₀]
    norm_num
    rfl
  have hwide : 4*(A*h) < b := by
    rw [← hbEq]
    calc
      _ = h*(4*A) := by ring
      _ < _ := mul_lt_mul_of_pos_left hbig' hh₀
  have hAcut : A*h < b := ((le_mul_of_one_le_left (mul_nonneg hA.le hh₀.le)
    (by norm_num : (1:ℝ) ≤ 4))).trans_lt hwide
  have hCcut : C*h < b := (mul_le_mul_of_nonneg_right hCA hh₀.le).trans_lt hAcut
  have hBcut : BLoc*h ≤ b := (mul_le_mul_of_nonneg_right hBA hh₀.le).trans hAcut.le
  have haP : a ≤ P := by
    have hc := (div_le_iff₀ hC).mp ((le_max_right _ _).trans hp)
    change 2*a ≤ L^(1/3 : ℝ)*C at hc
    dsimp only [P]
    linarith only [hc]
  have hu : l+r*P = u := by dsimp only [l,r,P,u,h]; ring
  have hy : y ≤ l := le_add_of_nonneg_right (mul_nonneg hr.le (zero_le_one.trans ha))
  have hx : |y+r*z-y| ≤ |z| * h := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr, mul_comm r]
    exact mul_le_mul_of_nonneg_left hrh (abs_nonneg z)
  refine ⟨hn,haP,hu,?_,?_,hr,hh,hb,hbD,hwide.le,hBcut,?_,hCcut,
    (sub_lt_self _ hb).trans_le hy,?_,?_⟩
  · change 0 ≤ l
    exact (show 0 ≤ y by linarith only [hL,hD]).trans hy
  · change y+C*h ≤ 1
    linarith only [hCcut,hbD,hR]
  · change BLoc*h ≤ D/6
    exact (congrArg (BLoc * ·) hh).le.trans hwidth
  · exact add_lt_add_left hCcut y
  intro t ht
  change t ∈ Icc l u at ht
  have hyl := hy.trans ht.1
  have hloc : |t-y| ≤ C*h := by
    rw [abs_of_nonneg (sub_nonneg.mpr hyl)]
    have htu : t ≤ y+C*h := ht.2
    linarith only [htu]
  refine ⟨hloc,?_⟩
  have hmid : |w t-y| ≤ (|y+r*z-y| + |t-y|)/2 := by
    rw [show w t-y = ((y+r*z-y)+(t-y))/2 by dsimp only [w]; ring, abs_div,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  have htotal := (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp
    (hmid.trans (div_le_div_of_nonneg_right (add_le_add hx hloc) (by norm_num)))
  change |w t-y| + BLoc*h ≤ (C+|z|+BLoc)*h
  nlinarith only [htotal, mul_nonneg hC.le hh₀.le, mul_nonneg (abs_nonneg z) hh₀.le]

#print axioms eventual_mixed_exterior_window_geometry

end GW.LEANFULLA
