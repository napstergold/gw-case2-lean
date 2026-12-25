import GW.LEANFULLA.LocalFitting
import GW.LEANP11.Bracketing

/-! The signed propagation estimate at the cutoff for the strict window
boundaries and the fixed-window likelihood. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANJ4A
open LEANANCH (fitScale)
open LEANQR (symmetricRow)
open LEANTILT (foldedRow radialTilt)

private theorem retained_tilt_scales {BLoc : ℝ} (hBLoc : 1 ≤ BLoc) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log n
      let r := LEANI1.scale n
      let b := LEANI1.cutoff (5/12) n
      let Δ := BLoc * LEANFULLB.cubeRate n
      1 ≤ L ∧ 0 < r ∧
      r * L^(1/3 : ℝ) = LEANFULLB.cubeRate n ∧
      Δ ∈ Icc (fitScale n) (coarseRadius n) ∧
      b ∈ Icc (Δ/L) (Δ*L^6) := by
  let hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hratio := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/15)).comp hnat).const_mul BLoc
  simp only [mul_zero] at hratio
  filter_upwards [hlog.eventually_ge_atTop BLoc, eventually_gt_atTop (0:ℕ),
    hratio.eventually_le_const (by norm_num : (0:ℝ) < 1)] with n hLB hn hratio
  dsimp only [Function.comp_apply] at hLB hratio
  let L := Real.log n
  let h := LEANFULLB.cubeRate n
  let r := LEANI1.scale n
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hL : 1 ≤ L := hBLoc.trans hLB
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hh : 0 < h := Real.rpow_pos_of_pos hn₀ _
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hn₀ hL₀) _)
  have hscale : r * L^(1/3 : ℝ) = h := by
    change (((n:ℝ)*L)^(1/3 : ℝ))⁻¹ * L^(1/3 : ℝ) = h
    rw [Real.mul_rpow hn₀.le hL₀.le, mul_inv, mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hL₀ _).ne', mul_one, ← Real.rpow_neg hn₀.le]
    simp only [h, LEANFULLB.cubeRate]
  have hcut : LEANI1.cutoff (5/12) n = h * L^(1/12 : ℝ) := by
    rw [← hscale, mul_assoc, ← Real.rpow_add hL₀]
    norm_num [LEANI1.cutoff, L, r]
  have hcoarse : (n:ℝ)^(-(2/15) : ℝ) * coarseRadius n = h := by
    rw [coarseRadius, ← Real.rpow_add hn₀]
    norm_num [h, LEANFULLB.cubeRate]
  refine ⟨hL, hr, hscale, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · simpa only [h, fitScale, LEANFULLB.cubeRate, neg_div] using le_mul_of_one_le_left hh.le hBLoc
  · change BLoc * h ≤ coarseRadius n
    rw [← hcoarse, ← mul_assoc]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hn₀.le _) hratio
  · change BLoc*h/L ≤ LEANI1.cutoff (5/12) n
    rw [hcut]
    have hleft : BLoc*h/L ≤ h := (div_le_iff₀ hL₀).mpr
      (by simpa only [mul_comm h L] using mul_le_mul_of_nonneg_right hLB hh.le)
    exact hleft.trans (le_mul_of_one_le_right hh.le (Real.one_le_rpow hL (by norm_num)))
  · change LEANI1.cutoff (5/12) n ≤ BLoc*h*L^6
    rw [hcut]
    exact mul_le_mul (le_mul_of_one_le_left hh.le hBLoc)
      (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
      (Real.rpow_nonneg hL₀.le _) (mul_nonneg (zero_le_one.trans hBLoc) hh.le)

/-- The signed population correction on the two fitting balls has the
normalized bound (S.16), uniformly over the ordinary maximizing CDFs. -/
theorem mixed_retained_window_tilt {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    {y D κ B BLoc : ℝ} (hD : 0 < D) (hκ : 0 < κ)
    (hlo : 0 < y-4*D) (hhi : y+4*D < 1)
    (hpositive : ∀ x v, |x-y| ≤ 4*D → |v-y| ≤ 4*D → κ ≤ symmetricRow J x v)
    (hBLoc : 1 ≤ BLoc) :
    let μ := transformDesign η hH hI
    ∃ C ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ cells : CellSample n,
      (∀ i, cells i ∈ legalCells) → RectangleCounts μ cells →
      ∀ F ∈ maximizingFits reducedLikelihood cells, weightedError μ F ≤ preliminaryRadius B n →
        GW.LeanHalv.fitsOn F y D (BLoc*LEANFULLB.cubeRate n) →
        let L := Real.log n
        |radialTilt (foldedRow (symmetricRow J) F y) D (LEANI1.cutoff (5/12) n) /
          (LEANI1.scale n * L)| ≤ C*(B*L^(-1/2 : ℝ)+BLoc*L^(-2/3 : ℝ)*(1+Real.log L)) := by
  let μ := transformDesign η hH hI
  obtain ⟨hfinite,hprob⟩ := mixed_cellLaw_instances hm hH hI hd
  letI : IsFiniteMeasure (cellBase μ) := hfinite
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  obtain ⟨C,hC,hprop⟩ := mixed_signed_propagation hm hH hI hd hD hκ hD hlo hhi hpositive B
  refine ⟨C,hC,?_⟩
  filter_upwards [hprop, retained_tilt_scales hBLoc] with n hprop hsc
  dsimp only at hsc
  obtain ⟨hL,hr,hh,hΔ,hcut⟩ := hsc
  intro cells hlegal hrect F hF hweight hlocal
  let L := Real.log n
  let r := LEANI1.scale n
  let Δ := BLoc * LEANFULLB.cubeRate n
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hlocal' t (ht : |t-y| ≤ D) : |F t-t| ≤ Δ := by
    obtain ⟨hleft,hright⟩ := abs_le.mp ht
    exact hlocal t ⟨by linarith,by linarith⟩
  have hc₀ : 0 ≤ coarseRadius n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hΔ' : Δ ∈ Icc (fitScale n) (2*coarseRadius n) := ⟨hΔ.1,
    hΔ.2.trans (by linarith only [hc₀])⟩
  have hraw := hprop y (by simp [hD.le]) cells hlegal hrect F hF hweight Δ hΔ'
    (fun t ht => hlocal' t (ht.trans (div_le_self hD.le hL)))
    (fun t ht => (hlocal' t ht.2).trans hΔ.2) (LEANI1.cutoff (5/12) n) hcut
  have hΔeq : Δ = BLoc*r*L^(1/3 : ℝ) := by rw [mul_assoc, hh]
  have hweight' : weightedError μ F ≤ B*r*L^(1/2 : ℝ) := by
    refine hweight.trans_eq ?_
    calc
      preliminaryRadius B n = B*r*(L^(1/3 : ℝ)*L^(1/6 : ℝ)) := by
        change B*(n:ℝ)^(-(1/3) : ℝ)*L^(1/6 : ℝ) = _
        rw [show (n:ℝ)^(-(1/3) : ℝ) = r*L^(1/3 : ℝ) from hh.symm]
        ring
      _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
  exact GW.LEANP11.tilt_bound hL hr hC hΔeq.le hweight' hraw

#print axioms mixed_retained_window_tilt

end GW.LEANFULLA
