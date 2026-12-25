import GW.LEANFULLA.GrowingPrefix
import GW.LEANFULLA.ProfilePrefix
import GW.LEANTERM.Terminal

/-! Strict comparison on the right of the growing window. -/

open Set

noncomputable section

namespace GW.LEANFULLA

open LEANG1 (reduce fits)
open LEANMIX LEANJ4C LEANTERM LeanHalv
open private boundaryMark_mem from GW.LEANPEEL2.Buckets

set_option maxHeartbeats 1200000 in
/-- If the occupied-cell oracle dominates the two prefix errors and the
terminal penalty is below the remaining drift, the likelihood forces
the fitted value strictly above the test level. -/
theorem mixed_pinned_growing_strict_right {n : ℕ} {cells : CellSample n} {s : LEANG1.Sample n}
    (hs : reduce ∘ s = cells) (F : ℝ → ℝ) {y : ℝ} (hF : PinnedRowFit s y F)
    {b D q a κ l e u x r η A m : ℝ} (hstart : y < l)
    (hy : y ∈ Icc (0:ℝ) 1) (hb : 0 < b) (hbD : b ≤ D) (hD : D ≤ 1) (hq : 0 < q)
    (hr : 0 < r) (hη : 0 < η) (hη' : η ≤ 1/2)
    (ha : 1 ≤ a) (hκ : 0 < κ) (hm : 0 ≤ m) (hbuf : 2*(A+m) ≤ b)
    (hq₀ : q+A ≤ y) (hq₁ : q+A ≤ 1-y)
    (hl : y-b < l) (hu : u < y+b) (he : l+r*a ≤ e) (heu : e ≤ u) (hx : x < l)
    (hclip₁ : x-r*Real.log η ≤ 1) (hclip₂ : x-r*Real.log η ≤ u-m)
    (hball : ∀ t, |t-y| ≤ D → |F t-t| ≤ m)
    (ht : ∀ t ∈ Icc l u, |t-y|+m ≤ A)
    (hw : ∀ t ∈ Icc l u, |(x+t)/2-y| ≤ A)
    (hend : ∀ i j, (s i).1.val j ≠ l ∧ (s i).1.val j ≠ u) :
    let w (t : ℝ) := (x+t)/2
    let H (i : Fin n) := rowEnvelope y b D q (s i)
    (∀ p ∈ Icc a ((u-l)/r), κ*(p*(a+p)) <
      ∑ i, r*mixedMovingOracle y b (Ioc l (l+r*p)) w (cells i)) →
    (∀ p ∈ Icc a ((u-l)/r), |r*retainedExteriorCorrection cells y b l (l+r*p) F w| +
      mixedShortPrefix cells l (l+r*p) y b < (κ/2)*p^2) →
    r*boundaryPenalty s F w (Ico l u) (Ioo (y-b) (y+b)) H x r η < κ*a^2/4 →
    x < F e := by
  intro w H horacle herr hpen
  let W := Ico l u
  let B := Ioo (y-b) (y+b)
  have hη₁ : η ≤ 1 := hη'.trans (by norm_num)
  have hA : A ≤ D := by linarith
  have hloc t (h : t ∈ Icc l u) : |F t-t| ≤ m :=
    hball t ((by linarith only [ht t h, hm] : |t-y| ≤ A).trans hA)
  have hlu : l ≤ u := by linarith only [he,heu,mul_nonneg hr.le (zero_le_one.trans ha)]
  have hstop := psi_zero_of_cutoff hr hη hη₁
    (hclip₂.trans (show u-m ≤ F u by linarith [(abs_le.mp (hloc u ⟨hlu,le_rfl⟩)).1]))
  have hW : W ⊆ B := fun _ h => ⟨hl.trans_le h.1,h.2.trans hu⟩
  refine strict_right_of_pinned_sample_prefix hF (l := l) (D := κ*a^2/(2*r)) heu hr hη₁
    (psi_zero_of_cutoff hr hη hη₁ hclip₁) hstop hW w H ?_ ?_ ?_ ?_
  · intro i t mark hmark
    have htW : t ∈ Icc l u := Ico_subset_Icc_self (boundaryMark_mem hmark)
    have hwx : x < w t := by dsimp only [w]; linarith [htW.1]
    refine retained_direction_of_row_gap hF.1.1 hy hb hbD hD hq hbuf hW hball
      hr hη.le hwx hmark ?_
    have hFt : |F t-y| ≤ A :=
      calc
        _ ≤ |F t-t|+|t-y| := by
          simpa only [sub_add_sub_cancel] using abs_add_le (F t-t) (t-y)
        _ ≤ A := by linarith only [hloc t htW, ht t htW]
    have hwt : |w t-y| ≤ A := hw t htW
    intro v hv
    change min (w t) (F t) ≤ v ∧ v ≤ max (w t) (F t) at hv
    have h₀ := (le_min (show y-A ≤ w t by linarith [(abs_le.mp hwt).1])
      (show y-A ≤ F t by linarith [(abs_le.mp hFt).1])).trans hv.1
    have h₁ := hv.2.trans (max_le (show w t ≤ y+A by linarith [(abs_le.mp hwt).2])
      (show F t ≤ y+A by linarith [(abs_le.mp hFt).2]))
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩, ⟨by linarith,by linarith⟩⟩
  · intro c hc
    let p := (c-l)/r
    have hpr : r*p = c-l := by dsimp only [p]; field_simp
    have hp : p ∈ Icc a ((u-l)/r) := by
      refine ⟨(le_div_iff₀ hr).mpr ?_, div_le_div_of_nonneg_right (sub_le_sub_right hc.2 l) hr.le⟩
      linarith only [he,hc.1,mul_comm a r]
    have hpc : l+r*p = c := by linarith only [hpr]
    have ho := horacle p hp
    have herror := herr p hp
    rw [hpc] at ho herror
    have hpre := mixed_growing_prefix_eq hs F w hr.ne' hl hu hc.2 hend
    have hp₀ : 0 ≤ p := (zero_le_one.trans ha).trans hp.1
    have hpa : a^2 ≤ p^2 := pow_le_pow_left₀ (zero_le_one.trans ha) hp.1 2
    have hdrift := mul_nonneg hκ.le (mul_nonneg hp₀ (zero_le_one.trans ha))
    have hrhs : κ*a^2/2 ≤ r * boundaryPrefix s F w W B r c := by
      nlinarith only [ho,herror,hpre,neg_abs_le (r*retainedExteriorCorrection cells y b l c F w),
        mul_le_mul_of_nonneg_left hpa hκ.le,hdrift]
    apply (div_le_iff₀ (show 0 < 2*r by positivity)).mpr
    linarith only [hrhs]
  · have hK : 0 ≤ κ*a^2 := by positivity
    have hηK := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-η by linarith) hK
    apply lt_of_mul_lt_mul_left _ hr.le
    calc
      r * boundaryPenalty s F w W B H x r η < κ*a^2/4 := hpen
      _ ≤ (1-η)*(κ*a^2/2) := by linarith only [hηK]
      _ = r*((1-η)*(κ*a^2/(2*r))) := by field_simp; ring

  · intro _
    exact if_neg (not_le.mpr hstart)

#print axioms mixed_pinned_growing_strict_right

end GW.LEANFULLA
