import GW.LEANANN3.Outer
import GW.LEANANN3.Residual

open Set MeasureTheory
open GW.LEANANN2 GW.LEANG1

namespace GW.LEANANN3

/-- The compact row has unit Lebesgue mass. Cauchy–Schwarz turns the
visit-weighted L² budget into the absolute row integral for both far terms. -/
theorem visit_envelope_from_energy {F m : ℝ → ℝ} {E : ℝ}
    (hL2 : MemLp (fun t => (F t-t)*Real.sqrt (m t)) 2 (volume.restrict (Icc 0 1)))
    (hE : Real.sqrt (∫ t in Icc (0:ℝ) 1, ((F t-t)*Real.sqrt (m t))^2) ≤ E) :
    IntegrableOn (fun t => |(F t-t)*Real.sqrt (m t)|) (Icc 0 1) ∧
      (∫ t in Icc (0:ℝ) 1, |(F t-t)*Real.sqrt (m t)|) ≤ E := by
  let ν := volume.restrict (Icc (0:ℝ) 1)
  letI : IsProbabilityMeasure ν := ⟨by simp [ν,Real.volume_Icc]⟩
  let f (t : ℝ) := (F t-t)*Real.sqrt (m t)
  constructor
  · exact (hL2.integrable (by norm_num)).abs
  have ha : MemLp f (ENNReal.ofReal (2 : ℝ)) ν := by simpa [f,ν] using hL2
  have hb : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) ν := memLp_const 1
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two ha hb
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, norm_one, mul_one, Real.one_rpow,
    integral_const, measureReal_univ_eq_one, one_smul, ← Real.sqrt_eq_rpow,
    one_pow, Real.sqrt_one] at hh
  exact hh.trans hE

private theorem abs_score_le_of_gap {φ ψ : ℝ → ℝ} {x v g K : ℝ}
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hc : Continuous ψ) (hg : 0 < g)
    (hsep : g ≤ |v-x|) (hb : |φ v-φ x| ≤ K) (hK : 0 ≤ K) :
    |LEANTILT2.score ψ x v| ≤ K/g := by
  rw [score_quotient hder hc (abs_pos.mp (hg.trans_le hsep)), abs_div]
  exact (div_le_div_of_nonneg_right hb (abs_nonneg _)).trans
    (div_le_div_of_nonneg_left hK hg hsep)

/-- Bound the actual signed complementary population contribution in the
predecessor's decomposition. The only remote error input is visit energy. -/
theorem fitted_complementary_population
    {y s D Δ δ E C K M : ℝ} {J : ℝ × ℝ → ℝ} {F φ ψ m : ℝ → ℝ}
    (w : AnnularWindow y s D) (hF : Monotone F) (hΔ : 0 ≤ Δ) (hΔs : Δ ≤ s/2)
    (hδ : δ ≤ D/8) (hC : 0 ≤ C) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hnear : ∀ t ∈ Icc (y-8*s) (y+8*s), |F t-t| ≤ Δ)
    (hFl : |F (y-D)-(y-D)| ≤ δ) (hFu : |F (y+D)-(y+D)| ≤ δ)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0) (hψ : ∀ u, 2*s < |u-y| → ψ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hψc : Continuous ψ)
    (h₀ : ∀ u, |φ u| ≤ M) (h₁ : ∀ u, |ψ u| ≤ M/s)
    (hJ : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ C)
    (hJL : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K * Real.sqrt (m p.1))
    (hJR : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K * Real.sqrt (m p.2))
    (hL2 : MemLp (fun t => (F t-t)*Real.sqrt (m t)) 2 (volume.restrict (Icc 0 1)))
    (hE : Real.sqrt (∫ t in Icc (0:ℝ) 1, ((F t-t)*Real.sqrt (m t))^2) ≤ E) :
    let W := Icc (y-3*s) (y+3*s)
    let R := (W ×ˢ Ioc (y+8*s) (y+D)) ∪ (Ico (y-D) (y-8*s) ×ˢ W)
    let T := orderedTriangle 0 1
    let e := fun t => F t-t
    let B := M/(D/4)
    |((∫ p in T, J p * (e p.1 * LEANTILT2.score ψ 0 (F p.1))) -
      (∫ p in T, J p * (e p.2 * LEANTILT2.score ψ (F p.2) 1)) +
      (∫ p in T \ R, J p * (e p.2 - e p.1) * LEANTILT2.score ψ (F p.1) (F p.2))) / s| ≤
      512*C*M*Δ + 24*B*C*Δ + 12*B*K*E := by
  dsimp only
  have hs := w.scale_pos
  have hD : 0 < D := (show 0 < 8*s by positivity).trans_le w.near_le_outer
  have hg : 0 < D/4 := by positivity
  have hLl := hnear (y-3*s) ⟨by linarith,by linarith⟩
  have hLu := hnear (y+3*s) ⟨by linarith,by linarith⟩
  have h0 : φ 0 = 0 := hφ _ ((show 2*s < -(0-y) by linarith [w.left_nonneg,w.near_le_outer]).trans_le (neg_le_abs _))
  have h1 : φ 1 = 0 := hφ _ ((show 2*s < 1-y by linarith [w.right_le_one,w.near_le_outer]).trans_le (le_abs_self _))
  obtain ⟨_,hgL,hgR,htL,htR,hzL,hzR⟩ := outer_fitted_geometry w hΔs hδ hLl hLu hFl hFu hφ
  obtain ⟨hl0,hr0,hm0⟩ := annular_bump_support w hF (by linarith) hLl hLu hder hψc hφ hψ
  obtain ⟨hωi,hωE⟩ := visit_envelope_from_energy hL2 hE
  have hJw (p : ℝ × ℝ) (t : ℝ) (hb : |J p| ≤ K * Real.sqrt (m t)) :
      |J p * (F t-t)| ≤ K * |(F t-t)*Real.sqrt (m t)| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_eq (by ring)
  refine complementary_population_bound hs hΔ hC hK (by positivity) hM (fun _ => abs_nonneg _)
    hωi hωE hJ (fun p hp => hJw p _ (hJL p hp)) (fun p hp => hJw p _ (hJR p hp))
    hnear ?_ hl0 hr0 hm0 ?_ ?_ ?_
  · intro x v
    exact (LEANL6.near_weight_envelopes (x := F x) (y := F v)
      (D := fun _ => 0) (DD := fun _ => 0) h₁ (fun _ => abs_zero.le) (fun _ => abs_zero.le)).1
  · intro t ht
    refine abs_score_le_of_gap hder hψc hg ?_ ?_ hM
    · exact (htL.trans (by linarith [hF ht.1])).trans (le_abs_self _)
    · simpa only [h0,sub_zero] using h₀ (F t)
  · intro t ht
    refine abs_score_le_of_gap hder hψc hg ?_ ?_ hM
    · exact (htR.trans (by linarith [hF ht.2])).trans (le_abs_self _)
    · simpa only [h1,zero_sub,abs_neg] using h₀ (F t)
  · intro p _ hp
    refine abs_score_le_of_gap hder hψc hg ?_ ?_ hM
    · apply le_trans ?_ (le_abs_self _)
      rcases hp with h | h
      · linarith only [hgR,hF h.1.2,hF h.2.le]
      · linarith only [hgL,hF h.1.le,hF h.2.1]
    · rcases hp with h | h
      · simpa only [hzR _ (hF h.2.le),zero_sub,abs_neg] using h₀ (F p.1)
      · simpa only [hzL _ (hF h.1.le),sub_zero] using h₀ (F p.2)

#print axioms visit_envelope_from_energy
#print axioms fitted_complementary_population


/-- A lower bound on the sum of visit marginals in the interior window
converts the single weighted model energy into both directional chart norms. -/
theorem directional_energy_of_visit_lower_bound {F m : ℝ → ℝ} {y b D c E : ℝ}
    (hF : Measurable F) (hc : 0 < c) (hb : 0 ≤ b) (hbD : b ≤ D)
    (hy₀ : 0 ≤ y-D) (hy₁ : y+D ≤ 1)
    (hfloor : ∀ t ∈ Icc (y-D) (y+D), c ≤ m t)
    (hL2 : MemLp (fun t => (F t-t)*Real.sqrt (m t)) 2 (volume.restrict (Icc 0 1)))
    (hE : Real.sqrt (∫ t in Icc (0:ℝ) 1, ((F t-t)*Real.sqrt (m t))^2) ≤ E) :
    Real.sqrt (∫ d in b..D, (F (y+d)-(y+d))^2) ≤ E/Real.sqrt c ∧
      Real.sqrt (∫ d in b..D, (F (y-d)-(y-d))^2) ≤ E/Real.sqrt c := by
  let W := Icc (y-D) (y+D)
  let I := Icc (0:ℝ) 1
  let f (t : ℝ) := (F t-t)^2
  let g (t : ℝ) := ((F t-t)*Real.sqrt (m t))^2
  have hWI : W ⊆ I := fun _ h => ⟨hy₀.trans h.1,h.2.trans hy₁⟩
  have hgi : IntegrableOn g I := hL2.integrable_sq
  have hbound (t) (ht : t ∈ W) : f t ≤ g t/c := by
    rw [le_div_iff₀ hc]
    dsimp [f,g]
    rw [mul_pow, Real.sq_sqrt (hc.le.trans (hfloor t ht))]
    exact mul_le_mul_of_nonneg_left (hfloor t ht) (sq_nonneg _)
  have hsub (a z : ℝ) (h : Icc a z ⊆ W) (haz : a ≤ z) :
      Real.sqrt (∫ t in a..z, f t) ≤ E/Real.sqrt c := by
    have hgiI : IntegrableOn (fun t => g t/c) I := hgi.div_const c
    have hgi' := hgiI.mono_set (h.trans hWI)
    have hfi : IntegrableOn f (Icc a z) := hgi'.mono'
      ((hF.sub measurable_id).pow_const 2).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact hbound t (h ht))
    rw [intervalIntegral.integral_of_le haz, ← integral_Icc_eq_integral_Ioc]
    have hle := setIntegral_mono_on hfi hgi' measurableSet_Icc (fun t ht => hbound t (h ht))
    have hle' := setIntegral_mono_set hgiI (Filter.Eventually.of_forall fun t =>
      div_nonneg (sq_nonneg ((F t-t)*Real.sqrt (m t))) hc.le)
      (Filter.Eventually.of_forall fun _ ht => hWI (h ht))
    refine (Real.sqrt_le_sqrt (hle.trans hle')).trans ?_
    rw [integral_div,Real.sqrt_div (integral_nonneg_of_ae (Filter.Eventually.of_forall fun t => sq_nonneg _))]
    exact div_le_div_of_nonneg_right hE (Real.sqrt_nonneg _)
  constructor
  · have h := intervalIntegral.integral_comp_add_left (a := b) (b := D) f y
    change Real.sqrt (∫ d in b..D, f (y+d)) ≤ _
    rw [h]
    exact hsub _ _ (fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩) (add_le_add_left hbD y)
  · have h := intervalIntegral.integral_comp_sub_left (a := b) (b := D) f y
    change Real.sqrt (∫ d in b..D, f (y-d)) ≤ _
    rw [h]
    exact hsub _ _ (fun _ h => ⟨h.1,by linarith [h.2]⟩) (sub_le_sub_left hbD y)

#print axioms directional_energy_of_visit_lower_bound

end GW.LEANANN3
