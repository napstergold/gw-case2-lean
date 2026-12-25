import GW.LEANFULLC.CombAnchorMass
import GW.LEANFULLC.CombReturnPairingRate

/-! Equation (S10.12) for the ordinary maximizing set and the actual
anchor cutoff of S6.3. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANJ4A LEANMIX
open LEANQR (symmetricRow)

set_option maxHeartbeats 650000 in
theorem eventual_comb_cutoff_moment_rate {D : CombDesign} (hD : D.allowed) {t : ℝ}
    (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000)) :
    ∃ d > (0 : ℝ), ∃ χ ω : ℝ → ℝ,
      (∀ r, χ r ∈ Icc 0 1) ∧ (∀ r, ω r ∈ Icc 0 1) ∧
      (∀ r ∈ Icc (0:ℝ) 1, χ r = 0) ∧ (∀ r, 2 ≤ r → χ r = 1) ∧
      (∀ r, 2*d ≤ r → ω r = 0) ∧ (∀ r, r ≤ d → ω r = 1) ∧
      (∀ y, |y-t| ≤ d → Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore) ∧
      (∀ {s : ℝ}, 0 < s → 2*s ≤ d → ∀ y, |y-t| ≤ d →
        let m := ∫ x, |anchorProfile D.kappa χ ω s (|x-y|)| ∂combCoreLaw 1
        2*D.kappa*Real.log (d/(2*s)) ≤ m ∧ m ≤ 2*D.kappa*Real.log (2*d/s)) ∧
      ∀ (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ], μ.map visitPair = D.visitLaw →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
            ∀ j : ℕ, (n:ℝ)^(6/1000:ℝ) < D.n j →
              (∀ k < j, (D.n k:ℝ) ≤ (n:ℝ)^(6/1000:ℝ)) →
              let h := (n:ℝ)^(-1/3:ℝ)
              let S := (n:ℝ)^(-1/1000:ℝ)
              LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
                ∀ F ∈ fits w, ∀ y, |y-t| ≤ d →
                  |cutoffMoment (fun p => symmetricRow D.density p.1 p.2) χ ω F y S| ≤
                    C*(Real.log n*D.a j*h+h*(n:ℝ)^(-6/1000:ℝ))) := by
  obtain ⟨d,hd,hd₁,hflat⟩ := comb_anchor_neighborhood ht
  obtain ⟨χ,ω,χ',ω',U,V,hU₀,hV₀,hχ,hω,hχ₀,hχ₁,hω₀,hω₁,hdχ,hdω,hcχ,hcω,hU,hV⟩ :=
    LEANANCH2.exists_anchor_cutoffs hd
  have hκ := (comb_kappa_pos hD).le
  let N := D.kappa+D.kappa*U+D.kappa*V
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hmass {s : ℝ} (hs : 0 < s) (hsd : 2*s ≤ d) (y : ℝ) (hy : |y-t| ≤ d) :
      let m := ∫ x, |anchorProfile D.kappa χ ω s (|x-y|)| ∂combCoreLaw 1
      2*D.kappa*Real.log (d/(2*s)) ≤ m ∧ m ≤ 2*D.kappa*Real.log (2*d/s) := by
    have hs₁ : s ≤ 1 := by linarith only [hd₁,hsd]
    obtain ⟨dg,_,hder⟩ := comb_anchor_profile_derivative hκ hs hs₁ hχ hω hχ₀
      hdχ hdω hcχ hcω hU hV 0
    have hc : ContinuousOn (fun r : ℝ => anchorProfile D.kappa χ ω s |r-0|) (Icc 0 (2*d)) := by
      intro r hr
      have hsub : Icc (0 : ℝ) (2*d) ⊆ Icc 0 1 := Icc_subset_Icc_right (by linarith only [hd₁])
      exact (hder r (hsub hr)).1.continuousWithinAt.mono hsub
    apply comb_anchor_profile_mass hκ hs hsd (hflat y hy) hχ hω hχ₀ hχ₁ hω₀ hω₁
    exact hc.congr (fun r hr => by rw [sub_zero, abs_of_nonneg hr.1])
  refine ⟨d,hd,χ,ω,hχ,hω,hχ₀,hχ₁,hω₀,hω₁,hflat,@hmass,?_⟩
  intro μ inst hμ ε hε
  obtain ⟨v,_⟩ := nonempty_of_measure_ne_zero (show μ univ ≠ 0 by simp)
  let G := D.kappa/500
  have hG : 0 ≤ G := by dsimp [G]; positivity
  obtain ⟨C,hC,hpair⟩ := eventual_comb_return_pairing_rate hD 1 μ hμ (v,0) hε hκ hN hG
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlimit := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/1000)).comp hcast
  have hsmall := hlimit.eventually_lt_const (half_pos hd)
  refine ⟨C,hC,?_⟩
  filter_upwards [hpair,hsmall,eventually_ge_atTop (1:ℕ)] with n hpair hsmall hn
  intro j hj hj' h S
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hS : 0 < S := Real.rpow_pos_of_pos hn₀ _
  have hSd : 2*S ≤ d := by
    have hs' : S < d/2 := by simpa only [S, Function.comp_apply, neg_div] using hsmall
    linarith only [hs']
  have hS₁ : S ≤ 1 := by linarith only [hSd,hd₁]
  refine (hpair j hj hj').mono le_rfl fun w hw F hF y hy => ?_
  let g (x : ℝ) := anchorProfile D.kappa χ ω S |x-y|
  have hsub : core 1 ⊆ Icc (0:ℝ) 1 := by
    intro x hx
    have hx' := comb_core_range hx
    exact ⟨by linarith only [hx'.1], by linarith only [hx'.2]⟩
  obtain ⟨dg,hcdg,hder⟩ := comb_anchor_profile_derivative hκ hS hS₁ hχ hω hχ₀
    hdχ hdω hcχ hcω hU hV y
  have hg : ContinuousOn g (core 1) := fun x hx => ((hder x (hsub hx)).1.mono hsub).continuousWithinAt
  have hgB (x : ℝ) : |g x| ≤ D.kappa*S⁻¹ := by
    have hp := comb_anchor_profile_bounds hκ hS hχ hω hχ₀ (abs_nonneg (x-y))
    simpa only [g,abs_of_nonneg hp.1,div_eq_mul_inv] using hp.2
  have hlog : Real.log (2*d/S) ≤ (1/1000:ℝ)*Real.log n := by
    calc
      _ ≤ Real.log (1/S) := (Real.log_le_log_iff (by positivity) (by positivity)).mpr
        (div_le_div_of_nonneg_right (by linarith only [hd₁] : 2*d ≤ 1) hS.le)
      _ = _ := by rw [Real.log_div one_ne_zero hS.ne',Real.log_one,zero_sub]; dsimp [S]; rw [Real.log_rpow hn₀]; ring
  have hgL : (∫ x, |g x| ∂combCoreLaw 1) ≤ G*Real.log n :=
    (hmass hS hSd y hy).2.trans ((mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*D.kappa)).trans_eq (by
      dsimp [G]; ring))
  rw [comb_anchor_moment_core hD hd.le (hflat y hy) hω₀]
  exact hw F hF hg (hcdg.mono hsub) (fun x hx => (hder x (hsub hx)).1.mono hsub)
    (fun x _ => hgB x) (fun x hx => (hder x (hsub hx)).2) hgL

#print axioms eventual_comb_cutoff_moment_rate

end GW.LEANFULLC
