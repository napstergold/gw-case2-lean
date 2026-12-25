import GW.LEANFULLC.AnchorMoment
import GW.LEANFULLC.RetainedTilt

/-! The finite-sample signed estimate (R4), taking the uniform annular
score as input. -/

open MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

open LEANANC LEANFBALL LEANG1 LEANJ4A LEANMIX LEANTILT LEANUNIF

set_option maxHeartbeats 600000 in
theorem signed_estimate_from_uniform_score
    (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y D b K c E Δ ξ L u Q : ℝ} {A γ : ℝ≥0} {F φ χ ω : ℝ → ℝ}
    (hK : 0 ≤ K) (hcap : ∀ p ∈ LEANANC.unitInterval ×ˢ LEANANC.unitInterval, |J p| ≤ K)
    (hlo : 0 < y-2*D) (hhi : y+2*D < 1)
    (hreg : HolderOnWith A γ J (Icc (y-D) (y+D) ×ˢ Icc (y-D) (y+D)))
    (hj : 0 < J (y,y)) (hγ : 0 < γ) (hξ : 0 < ξ) (hL : 1 ≤ L) (hΔ : 0 < Δ)
    (hc : 0 < c)
    (hfloor : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc (y-2*D) (y+2*D)),
      c ≤ visitWeight J x)
    (hF : ValidCDF F) (hE₀ : 0 ≤ E) (hE : weightedError (twoVisitDesign μ) F ≤ E)
    (hQ : 0 ≤ Q)
    (hlocal : ∀ t, |t-y| ≤ b → |F t-t| ≤ Δ)
    (hSbuf : 2*Real.exp (-(ξ*L)) ≤ b) (hbD : b ≤ D)
    (hsS : Δ*L^6 ≤ Real.exp (-(ξ*L))) (hclock : -Real.log (Δ*L^6) ≤ L)
    (hu : u ∈ Icc (Δ/L) (Δ*L^6)) (hφ : LEANANN.RadialBump φ)
    (hmχ : Measurable χ) (hmω : Measurable ω)
    (hχ : ∀ d, χ d ∈ LEANANC.unitInterval) (hω : ∀ d, ω d ∈ LEANANC.unitInterval)
    (hχ₀ : ∀ d ∈ LEANANC.unitInterval, χ d = 0) (hχ₁ : ∀ d, 2 ≤ d → χ d = 1)
    (hω₁ : ∀ d, d ≤ D → ω d = 1) (hω₀ : ∀ d, 2*D < d → ω d = 0)
    (hscore : ∀ s ∈ Icc (Δ*L^6) (Real.exp (-(ξ*L))),
      |2*J (y,y)*Real.log (1/s)*annularAverage φ (foldedError F y) D s -
        radialTilt (foldedRow (fun t v => J (t,v)) F y) D s| ≤ Q*(Δ+E)) :
    let S := Real.exp (-(ξ*L))
    let T := cutoffMoment J χ ω F y S
    let C := 2*(4*K+K/(D*Real.sqrt c)+Q+2*(A : ℝ)/(γ : ℝ)+4*K*Real.log 2)/ξ +
      14*K + 7/ξ
    |radialTilt (foldedRow (fun t v => J (t,v)) F y) D u - Real.log (1/u)*(T/(ξ*L))| ≤
      C*(E+Δ*(1+Real.log L)+ |T| *Real.log L/L) := by
  dsimp only
  let S := Real.exp (-(ξ*L))
  let T := cutoffMoment J χ ω F y S
  let j := J (y,y)
  let e := foldedError F y
  let q := foldedRow (fun t v => J (t,v)) F y
  have hS : 0 < S := Real.exp_pos _
  have hD : 0 < D := (by positivity : 0 < 2*S).trans_le (hSbuf.trans hbD)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hS₁ : S ≤ 1 := by
    rw [show S = Real.exp (-(ξ*L)) from rfl, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hξ.le hL₀.le))
  have hco (d : ℝ) (hd : d ∈ Icc (0 : ℝ) D) :
      y+d ∈ Ioo (0 : ℝ) 1 ∧ y-d ∈ Ioo (0 : ℝ) 1 :=
    ⟨⟨by linarith [hd.1],by linarith [hd.2]⟩,⟨by linarith [hd.2],by linarith [hd.1]⟩⟩
  have hy : y ∈ LEANANC.unitInterval := ⟨by linarith,by linarith⟩
  have herr (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : |F x-x| ≤ 1 := by
    obtain ⟨ha,hb⟩ := hF.2 x hx
    exact abs_le.2 ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hme (g : ℝ → ℝ) (hg : Measurable g) : Measurable (fun d => F (g d)-g d) :=
    (hF.1.measurable.comp hg).sub hg
  have he : Measurable e :=
    (hme _ (measurable_const.add measurable_id)).add (hme _ (measurable_const.sub measurable_id))
  have hq : Measurable q := by
    unfold q foldedRow
    have h (g : ℝ → ℝ) (hg : Measurable g) : Measurable (fun d => J (y,g d)) :=
      hJ.comp (measurable_const.prodMk hg)
    exact ((h _ (measurable_const.add measurable_id)).mul
      ((hF.1.measurable.comp (measurable_const.add measurable_id)).sub (measurable_const.add measurable_id))).add
      ((h _ (measurable_const.sub measurable_id)).mul
        ((hF.1.measurable.comp (measurable_const.sub measurable_id)).sub (measurable_const.sub measurable_id)))
  have hEfold (d : ℝ) {v : ℝ} (hp : |F (y+d)-(y+d)| ≤ v)
      (hm : |F (y-d)-(y-d)| ≤ v) : |e d| ≤ 2*v := by
    unfold e foldedError
    exact (abs_add_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))
  have hQfold (d : ℝ) (hd : d ∈ Icc (0 : ℝ) D) {v : ℝ}
      (hp : |F (y+d)-(y+d)| ≤ v) (hm : |F (y-d)-(y-d)| ≤ v) : |q d| ≤ 2*K*v := by
    unfold q foldedRow
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul (hcap _ ⟨hy,Ioo_subset_Icc_self (hco d hd).1⟩) hp (abs_nonneg _) hK)
      (mul_le_mul (hcap _ ⟨hy,Ioo_subset_Icc_self (hco d hd).2⟩) hm (abs_nonneg _) hK)).trans_eq (by ring)
  have hnear (d : ℝ) (h₁ : 0 ≤ d) (h₂ : d ≤ b) :
      |F (y+d)-(y+d)| ≤ Δ ∧ |F (y-d)-(y-d)| ≤ Δ := by
    exact ⟨hlocal _ (by simpa only [add_sub_cancel_left,abs_of_nonneg h₁] using h₂),
      hlocal _ (by rw [show y-d-y = -d by ring,abs_neg,abs_of_nonneg h₁]; exact h₂)⟩
  have hrow (d : ℝ) (hd : d ∈ Icc (Δ*L^6) S) : |q d - j*e d| ≤ (A : ℝ)*(2*Δ)*d^(γ : ℝ) := by
    have hd₀ : 0 ≤ d := (by positivity : 0 ≤ Δ*L^6).trans hd.1
    have hdD : d ≤ D := by linarith [hd.2,hSbuf,hbD]
    have hy' : y ∈ Icc (y-D) (y+D) := ⟨by linarith,by linarith⟩
    have hp : y+d ∈ Icc (y-D) (y+D) := ⟨by linarith,by linarith⟩
    have hm : y-d ∈ Icc (y-D) (y+D) := ⟨by linarith,by linarith⟩
    have hplus := hreg.dist_le_of_le (x := (y,y+d)) (y := (y,y)) ⟨hy',hp⟩ ⟨hy',hy'⟩
      (d := d) (by simp [Prod.dist_eq, Real.dist_eq, abs_of_nonneg hd₀, hd₀])
    have hminus := hreg.dist_le_of_le (x := (y,y-d)) (y := (y,y)) ⟨hy',hm⟩ ⟨hy',hy'⟩
      (d := d) (by simp [Prod.dist_eq, Real.dist_eq, abs_of_nonneg hd₀, hd₀])
    rw [Real.dist_eq] at hplus hminus
    obtain ⟨hle₁,hle₂⟩ := hnear d hd₀ (by linarith [hd.2,hSbuf])
    unfold q e j foldedRow foldedError
    rw [show J (y,y+d)*(F (y+d)-(y+d)) + J (y,y-d)*(F (y-d)-(y-d)) -
      J (y,y)*(F (y+d)-(y+d)+(F (y-d)-(y-d))) =
      (J (y,y+d)-J (y,y))*(F (y+d)-(y+d)) +
      (J (y,y-d)-J (y,y))*(F (y-d)-(y-d)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul hplus hle₁ (abs_nonneg _) (by positivity))
      (mul_le_mul hminus hle₂ (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have hanchor := cutoff_moment_error_on_fitting_ball μ hJ hμ hK hcap hS
    (hSbuf.trans hbD) hlo hhi hc hfloor hF hE hΔ.le
    (fun x hx => hlocal x (hx.trans hSbuf)) hmχ hmω hχ hω hχ₀ hχ₁ hω₁ hω₀
  have h := holder_signed_retained_tilt (M := 2) (N := 2*K) (U := 2*Δ) (A := A)
    (Kq := 2*K) hξ hL hΔ hj.ne' (by positivity) A.coe_nonneg
    (NNReal.coe_pos.mpr hγ) (mul_nonneg hQ (add_nonneg hΔ.le hE₀)) (by positivity)
    hu.1 hu.2 hsS (hSbuf.trans hbD) hclock hφ he hq
    (fun d hd => by simpa only [mul_one] using hEfold d (herr _ (hco d hd).1) (herr _ (hco d hd).2))
    (fun d hd => (hQfold d hd (herr _ (hco d hd).1) (herr _ (hco d hd).2)).trans_eq (mul_one _))
    (fun d hd => let h := hnear d ((by positivity : 0 ≤ Δ*L^6).trans hd.1) (hd.2.trans hSbuf)
      hEfold d h.1 h.2)
    hrow
    (fun d hd => by
      have hd₀ := (div_pos hΔ hL₀).le.trans (hu.1.trans hd.1)
      have hdb : d ≤ b := by linarith [hd.2,hsS,hSbuf]
      exact hQfold d ⟨hd₀,hdb.trans hbD⟩ (hnear d hd₀ hdb).1 (hnear d hd₀ hdb).2)
    hanchor hscore
  dsimp only at h
  have hjcap : |j| ≤ K := hcap _ ⟨hy,hy⟩
  have hγ₀ : 0 < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  have hpow : S^(γ : ℝ) ≤ 1 := Real.rpow_le_one hS.le hS₁ hγ₀.le
  have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  let C₀ := 2*(4*K+K/(D*Real.sqrt c)+Q+2*(A : ℝ)/(γ : ℝ)+4*K*Real.log 2)/ξ
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hmain : 2*(4*K*Δ + K/D*(E/Real.sqrt c) + Q*(Δ+E) +
      ((A : ℝ)*(2*Δ)*(S^(γ : ℝ)/(γ : ℝ)) + |j| *(2*(2*Δ)*Real.log 2)))/ξ ≤
      C₀*(E+Δ) := by
    have h₁ := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (A : ℝ)*(2*Δ)/(γ : ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hjcap (show 0 ≤ 2*(2*Δ)*Real.log 2 by positivity)
    apply (div_le_iff₀ hξ).2
    rw [show C₀*(E+Δ)*ξ =
      2*(4*K+K/(D*Real.sqrt c)+Q+2*(A : ℝ)/(γ : ℝ)+4*K*Real.log 2)*(E+Δ) by
      dsimp [C₀]
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hξ.ne']]
    have h₃ : 0 ≤
        (K/(D*Real.sqrt c)) * Δ + (4*K+2*(A : ℝ)/(γ : ℝ)+4*K*Real.log 2)*E := by positivity
    simp only [div_eq_mul_inv,mul_inv_rev,mul_one] at h₁ h₃ ⊢
    linarith only [h₁,h₂,h₃]
  let X := E+Δ*(1+Real.log L)+ |T| *Real.log L/L
  have htilt₀ := div_nonneg (mul_nonneg (abs_nonneg T) hlogL) hL₀.le
  have hlogTerm := mul_nonneg hΔ.le hlogL
  have hX₁ : E+Δ ≤ X := by dsimp only [X]; linarith
  have hX₂ : Δ*Real.log L ≤ X := by dsimp only [X]; linarith
  have hX₃ : |T| *Real.log L/L ≤ X := by dsimp only [X]; linarith
  change _ ≤ (C₀+14*K+7/ξ)*X
  exact h.trans (calc
    _ ≤ C₀*(E+Δ) + (14*K)*(Δ*Real.log L) + (7/ξ)*(|T| *Real.log L/L) := by
      have hle := add_le_add_right (add_le_add_right hmain (7*(2*K*Δ)*Real.log L))
        (7*|T| *Real.log L/(ξ*L))
      convert hle using 1
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ C₀*X + (14*K)*X + (7/ξ)*X := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hX₁ hC₀) (mul_le_mul_of_nonneg_left hX₂ (by positivity)))
      (mul_le_mul_of_nonneg_left hX₃ (by positivity))
    _ = _ := by ring)

#print axioms signed_estimate_from_uniform_score

end GW.LEANFULLC
