import GW.LEANFULLA.AnnularScore
import GW.LEANANN3.Population

/-! Bound the population terms outside the two directional charts. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANG1 (orderedTriangle)
open LEANANN2 (AnnularWindow annular_bump_support)
open private annularScore_bound from GW.LEANFULLA.AnnularScore
open private abs_score_le_of_gap from GW.LEANANN3.Population
open private measurableSet_triangle from GW.LEANFULLA.InformationPairing
open private abs_setIntegral_le_majorant indicator_nonnegative interval_indicator_int
  from GW.LEANANN3.Residual

private theorem compact_tail_correction {y s C A : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hA : 0 ≤ A)
    {J : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}
    (hJ : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ C)
    (hf : ∀ t ∈ Icc (y-3*s) (y+3*s), |f t| ≤ A)
    (hg : ∀ t ∈ Icc (y-3*s) (y+3*s), |g t| ≤ A)
    (hf₀ : ∀ t ∉ Icc (y-3*s) (y+3*s), f t = 0)
    (hg₀ : ∀ t ∉ Icc (y-3*s) (y+3*s), g t = 0) :
    |(∫ p in orderedTriangle 0 1, J p * f p.1) -
      (∫ p in orderedTriangle 0 1, J p * g p.2)| ≤ 12*s*C*A := by
  let W := Icc (y-3*s) (y+3*s)
  let I := Icc (0 : ℝ) 1
  let w := W.indicator (fun _ => (1 : ℝ))
  let i := I.indicator (fun _ => (1 : ℝ))
  have hw : Integrable w := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const.2 (Or.inr isCompact_Icc.measure_lt_top))
  have hi : Integrable i := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const.2 (Or.inr isCompact_Icc.measure_lt_top))
  have hwn : ∀ t, 0 ≤ w t := indicator_nonnegative fun _ => zero_le_one
  have hin : ∀ t, 0 ≤ i t := indicator_nonnegative fun _ => zero_le_one
  have hwI : ∫ t, w t = 6*s := (interval_indicator_int _ _ (by linarith)).trans (by ring)
  have hiI : ∫ t, i t = 1 := by simp [i,I]
  have hf' : |∫ p in orderedTriangle 0 1, J p * f p.1| ≤ C*A*(6*s) := by
    have h := abs_setIntegral_le_majorant measurableSet_triangle ((hw.mul_prod hi).const_mul (C*A))
      (fun p => mul_nonneg (mul_nonneg hC hA) (mul_nonneg (hwn p.1) (hin p.2)))
      (f := fun p => J p * f p.1) (fun p hp => by
        by_cases ht : p.1 ∈ W
        · have hv : p.2 ∈ I := Ioo_subset_Icc_self hp.2.1
          simpa only [w, i, indicator_of_mem ht, indicator_of_mem hv, mul_one, abs_mul] using
            mul_le_mul (hJ p hp) (hf _ ht) (abs_nonneg _) hC
        · simp [hf₀ _ ht, w, ht])
    simpa only [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul, hwI, hiI, mul_one] using h
  have hg' : |∫ p in orderedTriangle 0 1, J p * g p.2| ≤ C*A*(6*s) := by
    have h := abs_setIntegral_le_majorant measurableSet_triangle ((hi.mul_prod hw).const_mul (C*A))
      (fun p => mul_nonneg (mul_nonneg hC hA) (mul_nonneg (hin p.1) (hwn p.2)))
      (f := fun p => J p * g p.2) (fun p hp => by
        by_cases ht : p.2 ∈ W
        · have hx : p.1 ∈ I := Ioo_subset_Icc_self hp.1
          simpa only [w, i, indicator_of_mem ht, indicator_of_mem hx, mul_one, abs_mul] using
            mul_le_mul (hJ p hp) (hg _ ht) (abs_nonneg _) hC
        · simp [hg₀ _ ht, w, ht])
    simpa only [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul, hwI, hiI, one_mul] using h
  exact (abs_sub _ _).trans ((add_le_add hf' hg').trans_eq (by ring))

/-- The compact complementary-middle estimate also works for the two
actual tail intensities. We bound both pairs of tails to transfer it. -/
theorem mixed_annular_residual_bound
    {y s D Δ E C K B M : ℝ} (hs : 0 < s) (hD : 8*s ≤ D) (hy₀ : 0 ≤ y-D) (hy₁ : y+D ≤ 1)
    (hΔ : 0 ≤ Δ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M)
    {s₀ s₁ F ψ ω : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hω : ∀ x, 0 ≤ ω x) (hωi : IntegrableOn ω (Icc 0 1))
    (hωE : (∫ x in Icc 0 1, ω x) ≤ E)
    (hJ : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ C)
    (hJwL : ∀ p ∈ orderedTriangle 0 1, |J p * (F p.1 - p.1)| ≤ K*ω p.1)
    (hJwR : ∀ p ∈ orderedTriangle 0 1, |J p * (F p.2 - p.2)| ≤ K*ω p.2)
    (he : ∀ t ∈ Icc (y-8*s) (y+8*s), |F t-t| ≤ Δ)
    (hs₀ : ∀ t ∈ Icc (y-3*s) (y+3*s), |s₀ t| ≤ C)
    (hs₁ : ∀ t ∈ Icc (y-3*s) (y+3*s), |s₁ t| ≤ C)
    (hnear : ∀ x v, |LEANTILT2.score ψ (F x) (F v)| ≤ M/s)
    (hl₀ : ∀ t ∉ Icc (y-3*s) (y+3*s), LEANTILT2.score ψ 0 (F t) = 0)
    (hr₀ : ∀ t ∉ Icc (y-3*s) (y+3*s), LEANTILT2.score ψ (F t) 1 = 0)
    (hm₀ : ∀ t v, t ∉ Icc (y-3*s) (y+3*s) → v ∉ Icc (y-3*s) (y+3*s) →
      LEANTILT2.score ψ (F t) (F v) = 0)
    (hl : ∀ t ∈ Icc (y-3*s) (y+3*s), |LEANTILT2.score ψ 0 (F t)| ≤ B)
    (hr : ∀ t ∈ Icc (y-3*s) (y+3*s), |LEANTILT2.score ψ (F t) 1| ≤ B)
    (hfar : ∀ p ∈ orderedTriangle 0 1,
      (p.1 ∈ Icc (y-3*s) (y+3*s) ∧ y+D < p.2) ∨
      (p.1 < y-D ∧ p.2 ∈ Icc (y-3*s) (y+3*s)) →
      |LEANTILT2.score ψ (F p.1) (F p.2)| ≤ B) :
    let W := Icc (y-3*s) (y+3*s)
    let R := (W ×ˢ Ioc (y+8*s) (y+D)) ∪ (Ico (y-D) (y-8*s) ×ˢ W)
    let e (t : ℝ) := F t-t
    let S := LEANTILT2.score ψ
    |((∫ t in Icc (0 : ℝ) 1, s₀ t * (e t * S 0 (F t))) -
      (∫ t in Icc (0 : ℝ) 1, s₁ t * (e t * S (F t) 1)) +
      (∫ p in orderedTriangle 0 1 \ R, J p * (e p.2-e p.1) * S (F p.1) (F p.2))) / s| ≤
      512*C*M*Δ + 48*B*C*Δ + 12*B*K*E := by
  let W := Icc (y-3*s) (y+3*s)
  let R := (W ×ˢ Ioc (y+8*s) (y+D)) ∪ (Ico (y-D) (y-8*s) ×ˢ W)
  let e (t : ℝ) := F t-t
  let S := LEANTILT2.score ψ
  let f (t : ℝ) := e t * S 0 (F t)
  let g (t : ℝ) := e t * S (F t) 1
  let left := ∫ t in Icc (0 : ℝ) 1, s₀ t * f t
  let right := ∫ t in Icc (0 : ℝ) 1, s₁ t * g t
  let old := (∫ p in orderedTriangle 0 1, J p*f p.1) - (∫ p in orderedTriangle 0 1, J p*g p.2)
  let mid := ∫ p in orderedTriangle 0 1 \ R, J p*(e p.2-e p.1)*S (F p.1) (F p.2)
  have hW : W ⊆ Icc 0 1 := fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he' : ∀ t ∈ W, |e t| ≤ Δ := fun t ht => he t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hleft : |left| ≤ (6*s)*(C*Δ*B) := by
    have h := mixed_annular_tail_bound (s := s₀) (e := e) (D := fun t => S 0 (F t))
      (by linarith : y-3*s ≤ y+3*s) hW hC hΔ hs₀ he' hl hl₀
    simpa only [left, f, show y+3*s-(y-3*s) = 6*s by ring] using h
  have hright : |right| ≤ (6*s)*(C*Δ*B) := by
    have h := mixed_annular_tail_bound (s := s₁) (e := e) (D := fun t => S (F t) 1)
      (by linarith : y-3*s ≤ y+3*s) hW hC hΔ hs₁ he' hr hr₀
    simpa only [right, g, show y+3*s-(y-3*s) = 6*s by ring] using h
  have hold : |old| ≤ 12*s*C*(Δ*B) := compact_tail_correction hs hC (mul_nonneg hΔ hB) hJ
    (fun t ht => by
      change |e t * S 0 (F t)| ≤ _
      rw [abs_mul]
      exact mul_le_mul (he' _ ht) (hl _ ht) (abs_nonneg _) hΔ)
    (fun t ht => by
      change |e t * S (F t) 1| ≤ _
      rw [abs_mul]
      exact mul_le_mul (he' _ ht) (hr _ ht) (abs_nonneg _) hΔ)
    (fun t ht => by simp [f, S, hl₀ t ht]) (fun t ht => by simp [g, S, hr₀ t ht])
  have hcomp := LEANANN3.complementary_population_bound hs hΔ hC hK hB hM
    hω hωi hωE hJ hJwL hJwR he hnear hl₀ hr₀ hm₀ hl hr hfar
  change |(old+mid)/s| ≤ _ at hcomp
  change |(left-right+mid)/s| ≤ _
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs] at hcomp ⊢
  calc
    _ = |(old+mid)+((left-right)-old)| := by congr 1; ring
    _ ≤ |old+mid| + (|left|+|right|+|old|) :=
      (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)) _)
    _ ≤ _ := by linarith only [hcomp,hleft,hright,hold]

#print axioms mixed_annular_residual_bound

/-- The local and coarse fitting bounds give the separated far and tail
scores. Visit energy controls the error at the far visit. -/
theorem mixed_fitted_annular_residual
    {y s D Δ δ E C K M : ℝ} {s₀ s₁ F φ ψ m : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (w : AnnularWindow y s D) (hF : Monotone F) (hΔ : 0 ≤ Δ) (hΔs : Δ ≤ s/2)
    (hδ : δ ≤ D/8) (hC : 0 ≤ C) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hnear : ∀ t ∈ Icc (y-8*s) (y+8*s), |F t-t| ≤ Δ)
    (hFl : |F (y-D)-(y-D)| ≤ δ) (hFu : |F (y+D)-(y+D)| ≤ δ)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0) (hψ : ∀ u, 2*s < |u-y| → ψ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hψc : Continuous ψ)
    (h₀ : ∀ u, |φ u| ≤ M) (h₁ : ∀ u, |ψ u| ≤ M/s)
    (hs₀ : ∀ t ∈ Icc (y-3*s) (y+3*s), |s₀ t| ≤ C)
    (hs₁ : ∀ t ∈ Icc (y-3*s) (y+3*s), |s₁ t| ≤ C)
    (hJ : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ C)
    (hJL : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K*Real.sqrt (m p.1))
    (hJR : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K*Real.sqrt (m p.2))
    (hL2 : MemLp (fun t => (F t-t)*Real.sqrt (m t)) 2 (volume.restrict (Icc 0 1)))
    (hE : Real.sqrt (∫ t in Icc (0 : ℝ) 1, ((F t-t)*Real.sqrt (m t))^2) ≤ E) :
    let W := Icc (y-3*s) (y+3*s)
    let R := (W ×ˢ Ioc (y+8*s) (y+D)) ∪ (Ico (y-D) (y-8*s) ×ˢ W)
    let e (t : ℝ) := F t-t
    let S := LEANTILT2.score ψ
    let B := M/(D/4)
    |((∫ t in Icc (0 : ℝ) 1, s₀ t * (e t * S 0 (F t))) -
      (∫ t in Icc (0 : ℝ) 1, s₁ t * (e t * S (F t) 1)) +
      (∫ p in orderedTriangle 0 1 \ R, J p * (e p.2-e p.1) * S (F p.1) (F p.2))) / s| ≤
      512*C*M*Δ + 48*B*C*Δ + 12*B*K*E := by
  dsimp only
  have hs := w.scale_pos
  have hD : 0 < D := (show 0 < 8*s by positivity).trans_le w.near_le_outer
  have hg : 0 < D/4 := by positivity
  have hLl := hnear (y-3*s) ⟨by linarith, by linarith⟩
  have hLu := hnear (y+3*s) ⟨by linarith, by linarith⟩
  have h0 := hφ 0 ((show 2*s < -(0-y) by linarith [w.left_nonneg,w.near_le_outer]).trans_le (neg_le_abs _))
  have h1 := hφ 1 ((show 2*s < 1-y by linarith [w.right_le_one,w.near_le_outer]).trans_le (le_abs_self _))
  obtain ⟨_, hgL, hgR, htL, htR, hzL, hzR⟩ := LEANANN3.outer_fitted_geometry w hΔs hδ hLl hLu hFl hFu hφ
  obtain ⟨hl₀, hr₀, hm₀⟩ := annular_bump_support w hF (by linarith) hLl hLu hder hψc hφ hψ
  obtain ⟨hωi, hωE⟩ := LEANANN3.visit_envelope_from_energy hL2 hE
  have hJw (p : ℝ × ℝ) (t : ℝ) (hb : |J p| ≤ K*Real.sqrt (m t)) :
      |J p*(F t-t)| ≤ K*|(F t-t)*Real.sqrt (m t)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_eq (by ring)
  refine mixed_annular_residual_bound hs w.near_le_outer w.left_nonneg w.right_le_one
    hΔ hC hK (by positivity) hM (fun _ => abs_nonneg _) hωi hωE hJ
    (fun p hp => hJw p _ (hJL p hp)) (fun p hp => hJw p _ (hJR p hp))
    hnear hs₀ hs₁ (fun x v => annularScore_bound h₁ (F x) (F v)) hl₀ hr₀ hm₀ ?_ ?_ ?_
  · intro t ht
    refine abs_score_le_of_gap hder hψc hg ?_ ?_ hM
    · exact (htL.trans (by linarith [hF ht.1])).trans (le_abs_self _)
    · simpa only [h0, sub_zero] using h₀ (F t)
  · intro t ht
    refine abs_score_le_of_gap hder hψc hg ?_ ?_ hM
    · exact (htR.trans (by linarith [hF ht.2])).trans (le_abs_self _)
    · simpa only [h1, zero_sub, abs_neg] using h₀ (F t)
  · intro p _ hp
    refine abs_score_le_of_gap hder hψc hg ?_ ?_ hM
    · apply le_trans ?_ (le_abs_self _)
      rcases hp with h | h
      · linarith only [hgR,hF h.1.2,hF h.2.le]
      · linarith only [hgL,hF h.1.le,hF h.2.1]
    · rcases hp with h | h
      · simpa only [hzR _ (hF h.2.le), zero_sub, abs_neg] using h₀ (F p.1)
      · simpa only [hzL _ (hF h.1.le), sub_zero] using h₀ (F p.2)

#print axioms mixed_fitted_annular_residual

end GW.LEANFULLA
