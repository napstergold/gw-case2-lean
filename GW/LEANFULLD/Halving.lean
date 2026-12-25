import GW.LEANFULLD.TrialTilt
import GW.LEANFULLC.RoughHalving

/-! Apply the checked two-sided prefix margins and dyadic fitting
argument to the comb without a global translation bound. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANG3 LEANMIX LEANFULLC LEANANCH LEANFBALL LEANFBALL2
  LEANHALV2 LEANJ4A LEANUNIF

set_option maxHeartbeats 850000 in
theorem eventual_comb_local_fitting {D : CombDesign} (hD : D.allowed)
    {t d : ℝ} (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000)) (hd : 0 < d) (hd₁ : d ≤ 1/100)
    (hflat : ∀ y, |y-t| ≤ d → Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (obs : Observation) :
    ∃ Q > 0, ∀ ε > (0 : ℝ), ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) t (d/8) B Q n F) := by
  let J := combRows D
  have hJ := comb_rows_measurable hD
  have hμJ : μ.map visitPair = originalDesign 0 1 J := hμ.trans (comb_rows_law D).symm
  obtain ⟨K,hK,hKbound⟩ := comb_density_bounds hD
  obtain ⟨H,_,hR2⟩ := comb_rows_r2 hD
  obtain ⟨A,hLip⟩ := comb_rows_lipschitz_on_strip hD
  have hcapp (p : ℝ × ℝ) : J p ∈ Icc 0 K := hKbound (min p.1 p.2,max p.1 p.2)
  let κ := D.kappa
  let m := κ*(1/20:ℝ)/384
  have hκ : 0 < κ := comb_kappa_pos hD
  have hm : 0 < m := by dsimp [m]; positivity
  have hflat₀ : Icc (t-2*d) (t+2*d) ⊆ combAnchorFlatCore :=
    hflat t (by rw [sub_self,abs_zero]; exact hd.le)
  let design := twoVisitDesign μ
  letI : IsProbabilityMeasure (design 1) := by simpa only [design,twoVisitDesign_at_one]
    using (inferInstance : IsProbabilityMeasure μ)
  have hpair : (design 1).map visitPair = originalDesign 0 1 J := by
    simpa only [design,twoVisitDesign_at_one] using hμJ
  obtain ⟨Q,hQ,hgrid⟩ := eventual_rough_grid_comparison design hJ hpair
    (fun p => (hcapp p).1) (fun p => (abs_of_nonneg (hcapp p).1).trans_le (hcapp p).2)
    (q := d) (D := d/2) (r := d) (y := t) hκ hd (half_pos hd)
    (by linarith) hd (by linarith) (by linarith [ht.1]) (by linarith [ht.2])
    (fun x hx u hu _ => (comb_anchor_flat_row hD
      (hflat₀ ⟨by linarith [hu.1],by linarith [hu.2]⟩)
      (hflat₀ ⟨by linarith [hx.1],by linarith [hx.2]⟩)).ge)
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  refine ⟨2*Q,by positivity,rough_fitting_balls_of_joint_margins μ hd hQ₀ ?_⟩
  intro ε hε
  obtain ⟨B,hB,htrial⟩ := eventual_comb_trial_tilt hD hd hd₁ (b₀ := d/32) (by positivity)
    hflat μ hμ obs (ε/2) (half_pos hε) (m/8/16) (by positivity)
  refine ⟨B,hB,?_⟩
  have hcomp := eventual_rough_preliminary_exterior_both μ hJ hμJ (comb_rows_symmetric D)
    (C := H) (B := B) (r := d) (f := κ/20) hK.le (fun p _ => hcapp p)
    hLip.holderOnWith (by norm_num) (by positivity) hd (by linarith)
    (by linarith) hd hB.le (show 0 < m/8 by positivity)
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hgrid' := hgrid (ε/2) (half_pos hε)
  simp only [design,twoVisitDesign_at_one] at hgrid'
  filter_upwards [htrial,hgrid',hcomp,hL] with n htrial hgrid hcomp hL
  have hbudget : ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]
  refine (htrial.union hgrid).mono hbudget.le ?_
  rintro row ⟨⟨_,hfits⟩,hrect,hrect',hgrid⟩
  refine ⟨fun F hF => ⟨(hfits F hF).1,fun x hx => (hfits F hF).2.1 x
    ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩,hgrid B ?_⟩
  intro F hF _ _ k hk s _ hs hfit
  let Δ := coarseRadius n / 2^k
  let L := Real.log (n:ℝ)
  have hΔ₁ : fitScale n ≤ Δ := by
    have hfloor : fitScale n ≤ fittingFloor Q n := by
      rw [fittingFloor,fitScale,neg_div]
      exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) hQ
    exact hfloor.trans hk
  have hΔ₂ : Δ ≤ coarseRadius n :=
    div_le_self (Real.rpow_nonneg (Nat.cast_nonneg n) _) (one_le_pow₀ (by norm_num))
  have hΔ₀ : 0 ≤ Δ := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hΔ₁
  have hs' : |s-t| ≤ d := abs_le.2 ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hsub : Icc (s-d) (s+d) ⊆ Icc (t-2*d) (t+2*d) := by
    have h := abs_le.mp hs'
    exact fun x hx => ⟨by linarith [h.1,hx.1],by linarith [h.2,hx.2]⟩
  have hlocal (x : ℝ) (hx : |x-s| ≤ halvingBuffer d n) : |F x-x| ≤ Δ :=
    hfit x ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
  have hu : Δ*L^(2/5:ℝ) ∈ Icc (Δ/L) (Δ*L^6) := by
    refine ⟨(div_le_self hΔ₀ hL).trans (le_mul_of_one_le_right hΔ₀
      (Real.one_le_rpow hL (by norm_num))),?_⟩
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) hΔ₀
  have htilt := (hfits F hF).2.2 s hs' Δ
    ⟨hΔ₁,hΔ₂.trans (le_mul_of_one_le_left (hΔ₀.trans hΔ₂) (by norm_num))⟩
    (fun x hx => hlocal x (by simpa only [halvingBuffer,div_div] using hx)) _ hu
  exact hcomp row hrect hrect' s (by linarith [hs.1,ht.1]) (by linarith [hs.2,ht.2])
    (Eventually.of_forall fun x _ => hR2 x)
    (fun x hx => comb_flat_visit_floor hD x (hflat₀ (hsub hx))) F hF.1 (hfits F hF).1
    (fun x hx => (hfits F hF).2.1 x (hsub
      ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩)) Δ ⟨hΔ₁,hΔ₂⟩ hlocal htilt

#print axioms eventual_comb_local_fitting

end GW.LEANFULLD
