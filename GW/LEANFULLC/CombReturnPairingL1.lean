import GW.LEANFULLC.CombReturnForcing

/-! The pairing error is uniform over the smooth forcing class.
Its retained part depends on the integral of the absolute forcing,
so a narrow cutoff need not be bounded by its maximum there. -/

open Filter MeasureTheory Set

namespace GW.LEANFULLC

open LEANG1 LEANJ4A LEANMIX LEANFBALL LEANINT9
open private comb_link_test_mass_bound from GW.LEANFULLC.CombReturnForcing

set_option maxHeartbeats 600000 in
theorem comb_return_pairing_l1 {D : CombDesign} (hD : D.allowed) (i : Fin 3)
    {B M N : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let h := (n:ℝ)^(-1/3:ℝ)
      let S := (n:ℝ)^(-1/1000:ℝ)
      let b := B*h*(Real.log n)^(1/6:ℝ)
      ∀ j : ℕ, (∀ k < j, (D.n k:ℝ) ≤ (n:ℝ)^(6/1000:ℝ)) →
        let γ := (D.profileLink i).restrict (Icc (D.start j) (combReturnEnd D))
        ∀ (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ],
          μ.map visitPair = D.visitLaw → ∀ {row : Sample n}, RectangleCounts μ row →
          ∀ {F : ℝ → ℝ}, F ∈ fits row → weightedError (twoVisitDesign μ) F ≤ b →
          ∀ {g dg : ℝ → ℝ}, ContinuousOn g (core i) → ContinuousOn dg (core i) →
            (∀ x ∈ core i, HasDerivWithinAt g (dg x) (core i) x) →
            (∀ x ∈ core i, |g x| ≤ M*S⁻¹) → (∀ x ∈ core i, |dg x| ≤ N*S⁻¹^2) →
            |∫ x, (F x-x)*g x ∂combCoreLaw i| ≤ K*
              ((∫ x, |g x| ∂combCoreLaw i)*(∫ z, |F z-z| ∂γ)+h*(n:ℝ)^(-6/1000:ℝ)) := by
  obtain ⟨P,hP,hpair⟩ := comb_pairing_rate hD i hB hM hN
  obtain ⟨_,_,hfit⟩ := comb_fitting_integrals hD i
  let W := ((25/2:ℝ)*(2/D.peakWidth))*50
  have hw : 0 < D.peakWidth := hD.2.2.2.2.2.1
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let K := P+W
  refine ⟨K,add_nonneg hP hW,?_⟩
  filter_upwards [hpair,eventually_ge_atTop (1:ℕ)] with n hpair hn
  intro h S b j hj γ μ inst hμ row hrect F hF hb g dg hg hd hdg hgB hdB
  obtain ⟨v,hv,hEq,herr⟩ := hpair j hj (g := g) (dg := dg) hg hd hdg hgB hdB
  let V := Icc (D.start j) (combReturnEnd D)
  have hε : 0 < (n:ℝ)^(-3/100:ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
  have herror := herr μ hμ hrect hF hb
  simp only [compl_compl] at herror
  have hvm := comb_regularized_inverse_signed_mass hD i Vᶜ hε hg hv hEq
  have hG : 0 ≤ ∫ x, |g x| ∂combCoreLaw i := integral_nonneg fun _ => abs_nonneg _
  have hE : 0 ≤ ∫ z, |F z-z| ∂γ := integral_nonneg fun _ => abs_nonneg _
  have hd₀ : 0 ≤ h*(n:ℝ)^(-6/1000:ℝ) := by dsimp [h]; positivity
  obtain ⟨_,heI,_,_⟩ := hfit μ hμ hF.1 hb V
  have hlink : |∫ z, (F z-z)*combLinkTest (combCoreLaw i) (D.peakAt i) v z ∂γ| ≤
      W*(∫ x, |g x| ∂combCoreLaw i)*(∫ z, |F z-z| ∂γ) := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (heI.const_mul _)
    filter_upwards [(comb_profile_ae hD i).filter_mono (ae_mono Measure.restrict_le_self)]
      with z hz
    have hlink := (comb_link_test_mass_bound hD i hv hz).trans
      (mul_le_mul_of_nonneg_left hvm (by positivity : 0 ≤ (25/2:ℝ)*(2/D.peakWidth)))
    rw [abs_mul,mul_comm (W * _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact hlink.trans_eq (by dsimp [W]; ring)
  calc
    _ ≤ |(∫ x, (F x-x)*g x ∂combCoreLaw i) -
         (∫ z, (F z-z)*combLinkTest (combCoreLaw i) (D.peakAt i) v z ∂γ)| +
         |∫ z, (F z-z)*combLinkTest (combCoreLaw i) (D.peakAt i) v z ∂γ| := by
      let X := ∫ x, (F x-x)*g x ∂combCoreLaw i
      let Y := ∫ z, (F z-z)*combLinkTest (combCoreLaw i) (D.peakAt i) v z ∂γ
      change |X| ≤ |X-Y|+|Y|
      simpa only [sub_add_cancel] using abs_add_le (X-Y) Y
    _ ≤ P*(h*(n:ℝ)^(-6/1000:ℝ)) +
        W*(∫ x, |g x| ∂combCoreLaw i)*(∫ z, |F z-z| ∂γ) := add_le_add herror hlink
    _ ≤ _ := by
      dsimp [K]
      have h₁ := mul_nonneg hP (mul_nonneg hG hE)
      have h₂ := mul_nonneg hW hd₀
      nlinarith only [h₁,h₂]

#print axioms comb_return_pairing_l1

end GW.LEANFULLC
