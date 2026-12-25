import GW.LEANFULLC.CombAnchorMass
import GW.LEANFULLD.Threshold

/-! The fixed smooth anchor has matching logarithmic mass bounds
uniformly over the allowed centres. -/

open Filter MeasureTheory Set

namespace GW.LEANFULLC

open GW.LEANFULLD (CombAnchor)

noncomputable section

set_option maxHeartbeats 950000 in
theorem eventual_comb_early_anchor_log {D : CombDesign} (hD : D.allowed) {t : ℝ}
    (A : CombAnchor t) :
    ∀ᶠ n : ℕ in atTop,
      let S := (n:ℝ)^(-1/1000:ℝ)
      let L := Real.log n
      ∀ y, |y-t| ≤ A.radius →
        let g x := anchorProfile D.kappa A.inner A.outer S |x-y|
        (∀ x ∈ core 1, 0 ≤ g x ∧ |g x| ≤ D.kappa*S⁻¹) ∧
        (D.kappa/1000)*L ≤ (∫ x, g x ∂combCoreLaw 1) ∧
        (∫ x, g x ∂combCoreLaw 1) ≤ (D.kappa/500)*L ∧
        ContinuousOn g (core 1) ∧
        ∃ dg : ℝ → ℝ, ContinuousOn dg (core 1) ∧
          ∀ x ∈ core 1, HasDerivWithinAt g (dg x) (core 1) x ∧
            |dg x| ≤ (D.kappa+D.kappa*A.innerBound+D.kappa*A.outerBound)*S⁻¹^2 := by
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hS := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/1000)).comp hcast
  have hLo := Real.tendsto_log_atTop.comp hcast
  have hκ := (comb_kappa_pos hD).le
  filter_upwards [hS.eventually_le_const (half_pos A.radius_pos),
    hLo.eventually_ge_atTop (-2000*Real.log (A.radius/2)),eventually_ge_atTop (1:ℕ)]
      with n hS hL hn
  intro S L y hy g
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.2 (by omega)
  have hSp : 0 < S := Real.rpow_pos_of_pos hn₀ _
  have hd : 0 < A.radius := A.radius_pos
  have hSd : 2*S ≤ A.radius := by
    have h : S ≤ A.radius/2 := by simpa only [S,Function.comp_apply,neg_div] using hS
    linarith only [h]
  have hS₁ : S ≤ 1 := by linarith only [hSd,A.radius_le]
  have hsub : core 1 ⊆ Icc (0:ℝ) 1 := by
    intro x hx
    have h := comb_core_range hx
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hgpos (x : ℝ) : 0 ≤ g x ∧ |g x| ≤ D.kappa*S⁻¹ := by
    have h := comb_anchor_profile_bounds hκ hSp A.inner_range A.outer_range A.inner_zero (abs_nonneg (x-y))
    exact ⟨h.1,by simpa only [g,abs_of_nonneg h.1,div_eq_mul_inv] using h.2⟩
  obtain ⟨_,_,hder₀⟩ := comb_anchor_profile_derivative hκ hSp hS₁ A.inner_range A.outer_range A.inner_zero
    A.inner_hasDerivAt A.outer_hasDerivAt A.innerDeriv_continuous A.outerDeriv_continuous
    A.innerDeriv_le A.outerDeriv_le 0
  have hc : ContinuousOn (anchorProfile D.kappa A.inner A.outer S) (Icc 0 (2*A.radius)) := by
    have hs : Icc (0:ℝ) (2*A.radius) ⊆ Icc 0 1 :=
      Icc_subset_Icc_right (by linarith only [A.radius_le])
    apply ContinuousOn.congr (f := fun x : ℝ => anchorProfile D.kappa A.inner A.outer S |x-0|)
    · intro x hx
      exact ((hder₀ x (hs hx)).1.mono hs).continuousWithinAt
    · intro x hx
      change _ = anchorProfile D.kappa A.inner A.outer S |x-0|
      rw [sub_zero,abs_of_nonneg hx.1]
  have hm := comb_anchor_profile_mass hκ hSp hSd (A.flat y hy) A.inner_range A.outer_range
    A.inner_zero A.inner_one A.outer_zero A.outer_one hc
  have hm' : (∫ x, |anchorProfile D.kappa A.inner A.outer S (|x-y|)| ∂combCoreLaw 1) =
      ∫ x, g x ∂combCoreLaw 1 :=
    integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg (hgpos x).1)
  rw [hm'] at hm
  have hlogS : Real.log S = -(1/1000:ℝ)*L := by
    change Real.log ((n:ℝ)^(-1/1000:ℝ)) = _
    rw [Real.log_rpow hn₀]
    ring
  have hlow : (1/2000:ℝ)*L ≤ Real.log (A.radius/(2*S)) := by
    rw [show A.radius/(2*S) = (A.radius/2)/S by ring,
      Real.log_div (by positivity : A.radius/2 ≠ 0) hSp.ne',hlogS]
    have h := show -2000*Real.log (A.radius/2) ≤ L from hL
    linarith only [h]
  have hhi : Real.log (2*A.radius/S) ≤ (1/1000:ℝ)*L := by
    rw [Real.log_div (by positivity : 2*A.radius ≠ 0) hSp.ne',hlogS]
    have h := Real.log_nonpos (by positivity : 0 ≤ 2*A.radius) (by linarith only [A.radius_le] : 2*A.radius ≤ 1)
    linarith only [h]
  obtain ⟨dg,hdc,hder⟩ := comb_anchor_profile_derivative hκ hSp hS₁ A.inner_range A.outer_range A.inner_zero
    A.inner_hasDerivAt A.outer_hasDerivAt A.innerDeriv_continuous A.outerDeriv_continuous
    A.innerDeriv_le A.outerDeriv_le y
  refine ⟨fun x _ => hgpos x,?_,?_,fun x hx => ((hder x (hsub hx)).1.mono hsub).continuousWithinAt,
    dg,hdc.mono hsub,fun x hx => ⟨(hder x (hsub hx)).1.mono hsub,(hder x (hsub hx)).2⟩⟩
  · calc
      _ = (2*D.kappa)*((1/2000:ℝ)*L) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlow (by positivity)).trans hm.1
  · exact (hm.2.trans (mul_le_mul_of_nonneg_left hhi (show 0 ≤ 2*D.kappa by positivity))).trans_eq (by ring)

#print axioms eventual_comb_early_anchor_log

end

end GW.LEANFULLC
