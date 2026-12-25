import GW.LEANANN3.Residual

/-! Split the complementary middle-cell integral into the near square
and the two boxes controlled by the integrated row condition (R2). -/

open MeasureTheory Set

namespace GW.LEANFULLC

open LEANG1 LEANANN2 LEANANN3

/-- The fitted bump makes the middle term vanish when both visits are
outside the local window. The remaining part of the complement is the
near square and the two far boxes. -/
theorem split_middle_complement {y s D : ℝ} (w : AnnularWindow y s D)
    {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g (orderedTriangle 0 1))
    (hzero : ∀ x u, x ∉ Icc (y - 3 * s) (y + 3 * s) →
      u ∉ Icc (y - 3 * s) (y + 3 * s) → g (x,u) = 0) :
    let W := Icc (y - 3 * s) (y + 3 * s)
    let N := Icc (y - 8 * s) (y + 8 * s)
    let R := (W ×ˢ Ioc (y + 8 * s) (y + D)) ∪ (Ico (y - D) (y - 8 * s) ×ˢ W)
    let C := orderedTriangle 0 1 \ R
    (∫ p in C, g p) = (∫ p in C ∩ (N ×ˢ N), g p) +
      ((∫ p in W ×ˢ Ioo (y + D) 1, g p) + (∫ p in Ioo 0 (y - D) ×ˢ W, g p)) := by
  intro W N R C
  let farR := W ×ˢ Ioo (y + D) 1
  let farL := Ioo 0 (y - D) ×ˢ W
  let S := C \ (N ×ˢ N)
  have hs := w.scale_pos
  have hD := w.near_le_outer
  have hy₀ := w.left_nonneg
  have hy₁ := w.right_le_one
  have hfarR : farR ⊆ S := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    refine ⟨⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hu.1], hu.2⟩, by linarith [hx.2, hu.1]⟩, ?_⟩, ?_⟩
    · rintro (h | h)
      · exact (not_lt_of_ge h.2.2) hu.1
      · linarith only [h.1.2,hx.1,hs]
    · intro h
      linarith only [h.2.2, hu.1, hD]
  have hfarL : farL ⊆ S := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    refine ⟨⟨⟨⟨hx.1, by linarith [hx.2]⟩,
      ⟨by linarith [hu.1], by linarith [hu.2]⟩, by linarith [hx.2, hu.1]⟩, ?_⟩, ?_⟩
    · rintro (h | h)
      · linarith only [h.2.1, hu.2, hs]
      · exact (not_lt_of_ge h.1.1) hx.2
    · intro h
      linarith only [h.1.1, hx.2, hD]
  have hRm : MeasurableSet farR := measurableSet_Icc.prod measurableSet_Ioo
  have hLm : MeasurableSet farL := measurableSet_Ioo.prod measurableSet_Icc
  have hdisj : Disjoint farR farL := by
    refine disjoint_left.2 ?_
    rintro ⟨x,u⟩ hx hu
    linarith only [hx.1.1, hu.1.2, hs, hD]
  have hT : MeasurableSet (orderedTriangle (0 : ℝ) 1) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hCm : MeasurableSet C := hT.diff <|
    (measurableSet_Icc.prod measurableSet_Ioc).union (measurableSet_Ico.prod measurableSet_Icc)
  have hNm : MeasurableSet (N ×ˢ N) := measurableSet_Icc.prod measurableSet_Icc
  have hiC : IntegrableOn g C := hg.mono_set diff_subset
  have hiS : IntegrableOn g S := hiC.mono_set diff_subset
  have hparts : ∫ p in C, g p = (∫ p in C ∩ (N ×ˢ N), g p) + ∫ p in S, g p :=
    (integral_inter_add_diff hNm hiC).symm
  have hout : (∫ p in S \ (farR ∪ farL), g p) = 0 := by
    have hz : EqOn g (fun _ => 0) (S \ (farR ∪ farL)) := by
      rintro ⟨x,u⟩ hp
      have hp' : (x,u) ∈ S \ (farR ∪ farL) := hp
      have hord := hp'.1.1.1
      rcases complementary_middle_geometry hs hord.2.2 hp'.1.1.2 with h | h | h | h
      · exact (hp'.1.2 h).elim
      · exact (hp'.2 (Or.inl ⟨h.1, h.2, hord.2.1.2⟩)).elim
      · exact (hp'.2 (Or.inr ⟨⟨hord.1.1, h.1⟩, h.2⟩)).elim
      · exact hzero x u h.1 h.2
    rw [setIntegral_congr_fun ((hCm.diff hNm).diff (hRm.union hLm)) hz, integral_zero]
  have hfull := integral_diff (hRm.union hLm) hiS (union_subset hfarR hfarL)
  rw [hout] at hfull
  rw [hparts, sub_eq_zero.mp hfull.symm,
    setIntegral_union hdisj hLm (hiS.mono_set hfarR) (hiS.mono_set hfarL)]

private theorem abs_integral_le_box {A B : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {c : ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hfin : volume B < ⊤)
    (hf : IntegrableOn f A) (hc : 0 ≤ c) (hbound : ∀ p ∈ A ∩ B, |f p| ≤ c)
    (hzero : ∀ p ∈ A \ B, f p = 0) : |∫ p in A, f p| ≤ c * volume.real B := by
  rw [← integral_inter_add_diff hB hf,
    setIntegral_congr_fun (hA.diff hB) (show EqOn f (fun _ => 0) (A \ B) from hzero),
    integral_zero, add_zero, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const ((measure_mono inter_subset_right).trans_lt hfin)
    (fun p hp => by simpa only [Real.norm_eq_abs] using hbound p hp)).trans ?_
  exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right hfin.ne) hc

private theorem real_volume_box {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (Icc a b ×ˢ Icc c d) = (b - a) * (d - c) := by
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

/-- Bound the other three terms of the complementary population score.
They only use the local ball, the bump bounds, and the global density cap. -/
theorem local_complement_population_bounds {y s D Δ K M B : ℝ} (hs : 0 < s)
    (hΔ : 0 ≤ Δ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hB : 0 ≤ B)
    {J : ℝ × ℝ → ℝ} {F ψ : ℝ → ℝ}
    (hJ : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K)
    (he : ∀ t ∈ Icc (y - 8 * s) (y + 8 * s), |F t - t| ≤ Δ)
    (hnear : ∀ x u, |LEANTILT2.score ψ (F x) (F u)| ≤ M / s)
    (hleft₀ : ∀ t ∉ Icc (y - 3 * s) (y + 3 * s), LEANTILT2.score ψ 0 (F t) = 0)
    (hright₀ : ∀ t ∉ Icc (y - 3 * s) (y + 3 * s), LEANTILT2.score ψ (F t) 1 = 0)
    (hleft : ∀ t ∈ Icc (y - 3 * s) (y + 3 * s), |LEANTILT2.score ψ 0 (F t)| ≤ B)
    (hright : ∀ t ∈ Icc (y - 3 * s) (y + 3 * s), |LEANTILT2.score ψ (F t) 1| ≤ B) :
    let W := Icc (y - 3 * s) (y + 3 * s)
    let N := Icc (y - 8 * s) (y + 8 * s)
    let T := orderedTriangle 0 1
    let R := (W ×ˢ Ioc (y + 8 * s) (y + D)) ∪ (Ico (y - D) (y - 8 * s) ×ˢ W)
    let e := fun t => F t - t
    let left := fun p : ℝ × ℝ => J p * (e p.1 * LEANTILT2.score ψ 0 (F p.1))
    let right := fun p : ℝ × ℝ => J p * (e p.2 * LEANTILT2.score ψ (F p.2) 1)
    let mid := fun p : ℝ × ℝ => J p * (e p.2 - e p.1) * LEANTILT2.score ψ (F p.1) (F p.2)
    IntegrableOn left T → IntegrableOn right T →
    |(∫ p in T, left p) / s| ≤ 6 * K * Δ * B ∧
      |(∫ p in T, right p) / s| ≤ 6 * K * Δ * B ∧
      |(∫ p in (T \ R) ∩ (N ×ˢ N), mid p) / s| ≤ 512 * K * M * Δ := by
  intro W N T R e left right mid hiL hiR
  let I := Icc (0 : ℝ) 1
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hWn : W ⊆ N := fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hboxL : volume.real (W ×ˢ I) = 6 * s := by
    rw [real_volume_box (by linarith : y - 3 * s ≤ y + 3 * s) zero_le_one]
    ring
  have hboxR : volume.real (I ×ˢ W) = 6 * s := by
    rw [real_volume_box zero_le_one (by linarith : y - 3 * s ≤ y + 3 * s)]
    ring
  have hboxM : volume.real (N ×ˢ N) = (16 * s) ^ 2 := by
    rw [real_volume_box (by linarith : y - 8 * s ≤ y + 8 * s) (by linarith)]
    ring
  have htail {x u : ℝ} {q : ℝ} (hd : (x,u) ∈ T) {t : ℝ} (ht : t ∈ W) (hq : |q| ≤ B) :
      |J (x,u) * (e t * q)| ≤ K * Δ * B := by
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul (hJ _ hd) (mul_le_mul (he _ (hWn ht)) hq (abs_nonneg _) hΔ)
      (by positivity) hK
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    have h := abs_integral_le_box (B := W ×ˢ I) hT (measurableSet_Icc.prod measurableSet_Icc)
      ((isCompact_Icc.prod isCompact_Icc).measure_lt_top) hiL (by positivity : 0 ≤ K * Δ * B)
      (fun p hp => htail hp.1 hp.2.1 (hleft _ hp.2.1)) ?_
    · rw [hboxL] at h
      exact h.trans_eq (by ring)
    · intro p hp
      have hx : p.1 ∉ W := fun h => hp.2 ⟨h, Ioo_subset_Icc_self hp.1.2.1⟩
      simp [left, hleft₀ _ hx]
  · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    have h := abs_integral_le_box (B := I ×ˢ W) hT (measurableSet_Icc.prod measurableSet_Icc)
      ((isCompact_Icc.prod isCompact_Icc).measure_lt_top) hiR (by positivity : 0 ≤ K * Δ * B)
      (fun p hp => htail hp.1 hp.2.2 (hright _ hp.2.2)) ?_
    · rw [hboxR] at h
      exact h.trans_eq (by ring)
    · intro p hp
      have hx : p.2 ∉ W := fun h => hp.2 ⟨Ioo_subset_Icc_self hp.1.1, h⟩
      simp [right, hright₀ _ hx]
  · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, ← Real.norm_eq_abs]
    have hfin : volume (N ×ˢ N) < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have hsub : (T \ R) ∩ (N ×ˢ N) ⊆ N ×ˢ N := inter_subset_right
    have h := norm_setIntegral_le_of_norm_le_const (f := mid)
      ((measure_mono hsub).trans_lt hfin) (C := K * (2 * Δ) * (M / s)) ?_
    · refine h.trans ((mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin.ne)
        (by positivity)).trans_eq ?_)
      rw [hboxM]
      field_simp [hs.ne']
      ring
    · intro p hp
      have hd := (abs_sub (e p.2) (e p.1)).trans (add_le_add (he _ hp.2.2) (he _ hp.2.1))
      dsimp only [mid]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hJ _ hp.1.1) (hd.trans_eq (by ring)) (by positivity) hK)
        (hnear _ _) (by positivity) (by positivity)

#print axioms split_middle_complement
#print axioms local_complement_population_bounds

end GW.LEANFULLC
