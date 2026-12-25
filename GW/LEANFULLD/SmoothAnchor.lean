import GW.LEANFULLD.Design
import GW.LEANFULLC.CombAnchorRate

/-! The cutoff estimate for prescribed smooth functions. This lets the
annular equation use the same cutoff and radius as the comb estimate. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANG3 LEANMIX LEANFULLC

set_option maxHeartbeats 650000 in
/-- Specialize the proved return-pairing estimate to a fixed smooth
cutoff whose support stays in the flat part of the target core. -/
theorem eventual_comb_smooth_cutoff {D : CombDesign} (hD : D.allowed)
    {t d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1/100)
    (hflat : ∀ y, |y-t| ≤ d → Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore)
    {χ ω χ' ω' : ℝ → ℝ} {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hχ : ∀ r, χ r ∈ Icc 0 1) (hω : ∀ r, ω r ∈ Icc 0 1)
    (hχ₀ : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0) (hχ₁ : ∀ r, 2 ≤ r → χ r = 1)
    (hω₀ : ∀ r, 2*d ≤ r → ω r = 0) (hω₁ : ∀ r, r ≤ d → ω r = 1)
    (hdχ : ∀ r, HasDerivAt χ (χ' r) r) (hdω : ∀ r, HasDerivAt ω (ω' r) r)
    (hcχ : Continuous χ') (hcω : Continuous ω')
    (hχB : ∀ r, |χ' r| ≤ U) (hωB : ∀ r, |ω' r| ≤ V)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (obs : Observation) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ j : ℕ, (n:ℝ)^(6/1000:ℝ) < D.n j →
        (∀ k < j, (D.n k:ℝ) ≤ (n:ℝ)^(6/1000:ℝ)) →
        let h := (n:ℝ)^(-1/3:ℝ)
        let S := (n:ℝ)^(-1/1000:ℝ)
        Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
          ∀ F ∈ fits row, ∀ y, |y-t| ≤ d →
            |cutoffMoment (combRows D) χ ω F y S| ≤
              C*(Real.log n*D.a j*h+h*(n:ℝ)^(-6/1000:ℝ))) := by
  have hκ := (comb_kappa_pos hD).le
  let N := D.kappa+D.kappa*U+D.kappa*V
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let G := D.kappa/500
  have hG : 0 ≤ G := by dsimp [G]; positivity
  obtain ⟨C,hC,hpair⟩ :=
    eventual_comb_return_pairing_rate hD 1 μ hμ obs hε hκ hN hG
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlimit := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/1000)).comp hcast
  refine ⟨C,hC,?_⟩
  filter_upwards [hpair,hlimit.eventually_lt_const (half_pos hd),
    hcast.eventually_gt_atTop 0] with n hpair hsmall hn
  intro j hj hj' h S
  have hS : 0 < S := Real.rpow_pos_of_pos hn _
  have hSd : 2*S ≤ d := by
    have hs' : S < d/2 := by simpa only [S, Function.comp_apply, neg_div] using hsmall
    linarith
  have hS₁ : S ≤ 1 := by linarith
  refine (hpair j hj hj').mono le_rfl fun row hrow F hF y hy => ?_
  let g (x : ℝ) := anchorProfile D.kappa χ ω S |x-y|
  have hsub : core 1 ⊆ Icc (0:ℝ) 1 := by
    intro x hx
    have hb := comb_core_range hx
    exact ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  obtain ⟨dg,hcdg,hder⟩ := comb_anchor_profile_derivative hκ hS hS₁ hχ hω hχ₀
    hdχ hdω hcχ hcω hχB hωB y
  have hg : ContinuousOn g (core 1) := fun x hx => ((hder x (hsub hx)).1.mono hsub).continuousWithinAt
  have hgB (x : ℝ) : |g x| ≤ D.kappa*S⁻¹ := by
    have hp := comb_anchor_profile_bounds hκ hS hχ hω hχ₀ (abs_nonneg (x-y))
    simpa only [g,abs_of_nonneg hp.1,div_eq_mul_inv] using hp.2
  have hlog : Real.log (2*d/S) ≤ (1/1000:ℝ)*Real.log n := by
    calc
      _ ≤ Real.log (1/S) := (Real.log_le_log_iff (by positivity) (by positivity)).mpr
        (div_le_div_of_nonneg_right (by linarith : 2*d ≤ 1) hS.le)
      _ = _ := by
        rw [Real.log_div one_ne_zero hS.ne',Real.log_one,zero_sub]
        dsimp [S]
        rw [Real.log_rpow hn]
        ring
  have hc : ContinuousOn (fun r : ℝ => anchorProfile D.kappa χ ω S |r-0|) (Icc 0 (2*d)) := by
    obtain ⟨d₀,_,hder₀⟩ := comb_anchor_profile_derivative hκ hS hS₁ hχ hω hχ₀
      hdχ hdω hcχ hcω hχB hωB 0
    have hset : Icc (0 : ℝ) (2*d) ⊆ Icc 0 1 := Icc_subset_Icc_right (by linarith)
    exact fun r hr => ((hder₀ r (hset hr)).1.mono hset).continuousWithinAt
  have hmass := comb_anchor_profile_mass hκ hS hSd (hflat y hy) hχ hω hχ₀ hχ₁ hω₀ hω₁
    (hc.congr fun r hr => by rw [sub_zero, abs_of_nonneg hr.1])
  have hgL : (∫ x, |g x| ∂combCoreLaw 1) ≤ G*Real.log n :=
    hmass.2.trans ((mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*D.kappa)).trans_eq
      (by dsimp [G]; ring))
  rw [show combRows D = (fun p => LEANQR.symmetricRow D.density p.1 p.2) from rfl,
    comb_anchor_moment_core hD hd.le (hflat y hy) hω₀]
  exact hrow F hF hg (hcdg.mono hsub) (fun x hx => (hder x (hsub hx)).1.mono hsub)
    (fun x _ => hgB x) (fun x hx => (hder x (hsub hx)).2) hgL

#print axioms eventual_comb_smooth_cutoff

end GW.LEANFULLD
