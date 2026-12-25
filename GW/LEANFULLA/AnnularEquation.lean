import GW.LEANFULLA.AnnularCenteredFit
import GW.LEANFULLA.AnnularCharts
import GW.LEANFULLA.AnnularResidual
import GW.LEANANN3.Directional

/-! Assemble the signed annular equation on a mixed fitting ball. -/

open Filter MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANK1B LEANANN2
open LEANG1 (orderedTriangle originalDesign)
open LEANANN3 (annular_finite_checks directional_chart_comparison intervalIntegrable_of_measurable_bound
  partner_gaps_of_fitting_balls)

set_option maxHeartbeats 800000 in
/-- The empirical score, the residual population terms and the two
directional comparisons give (S.10) on the mixed occupied-cell law. -/
theorem mixed_annular_equation_of_stationary_fitting_balls
    {n : ℕ} (row : CellSample n) (μ : Design)
    [IsFiniteMeasure (cellBase μ)] [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hms₀ : Measurable s₀) (hms₁ : Measurable s₁) (hmJ : Measurable J)
    {y s b D Δ δ E C K A H : ℝ} {F φ ψ ψ₁ ψ₂ m : ℝ → ℝ}
    (w : AnnularWindow y s D) (hy₀ : 0 < y-D) (hy₁ : y+D < 1)
    (hsb : 8*s ≤ b) (hbD : b ≤ D) (hn : 0 < n) (hL : 1 ≤ Real.log n)
    (hΔfit : LEANANCH.fitScale n ≤ Δ) (hscale : Δ*(Real.log n)^6 ≤ s)
    (hΔs : Δ ≤ s/2) (hδ : 0 ≤ δ) (hδb : δ ≤ b/16) (hΔδ : Δ ≤ 2*δ)
    (hroot : 1 ≤ (Real.log n)^6*Real.sqrt b) (houter : 16*δ^2/b ≤ Δ)
    (hwide : s ≤ b*Real.sqrt b) (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hF : IsCDF F) (hlegal : ∀ j, row j ∈ legalCells)
    (hrect : RectangleCounts μ row)
    (hlocal : ∀ t, |t-y| ≤ b → |F t-t| ≤ Δ)
    (hcoarse : ∀ t, |t-y| ∈ Ioc b D → |F t-t| ≤ δ)
    (hφ : ∀ t, 2*s < |t-y| → φ t = 0) (hψ₀ : ∀ t, 2*s < |t-y| → ψ t = 0)
    (hstationary : ∑ i, weakScore (LEANTILT2.score ψ) F (row i) = 0)
    (hder : ∀ t, HasDerivAt φ (ψ t) t) (hψ : ∀ t, HasDerivAt ψ (ψ₁ t) t)
    (hψ₁ : ∀ t, HasDerivAt ψ₁ (ψ₂ t) t) (hc₂ : Continuous ψ₂)
    (h₀ : ∀ t, |φ t| ≤ K) (h₁ : ∀ t, |ψ t| ≤ K/s)
    (h₂ : ∀ t, |ψ₁ t| ≤ K/(s*s)) (h₃ : ∀ t, |ψ₂ t| ≤ K/(s*s^2))
    (hφpos : ∀ t, 0 ≤ φ t) (hφnorm : ∫ t in Icc (y-3*s) (y+3*s), φ t = s)
    (hcap₀ : ∀ t ∈ Ioo 0 1, s₀ t ∈ Icc 0 C) (hcap₁ : ∀ t ∈ Ioo 0 1, s₁ t ∈ Icc 0 C)
    (hcapJ : ∀ p ∈ orderedTriangle 0 1, J p ∈ Icc 0 C)
    (hJL : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ H*Real.sqrt (m p.1))
    (hJR : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ H*Real.sqrt (m p.2))
    (hL2 : MemLp (fun t => (F t-t)*Real.sqrt (m t)) 2 (volume.restrict (Icc 0 1)))
    (hE : Real.sqrt (∫ t in Icc (0 : ℝ) 1, ((F t-t)*Real.sqrt (m t))^2) ≤ E)
    (hEp : Real.sqrt (∫ d in b..D, (F (y+d)-(y+d))^2) ≤ E)
    (hEm : Real.sqrt (∫ d in b..D, (F (y-d)-(y-d))^2) ≤ E)
    (hLipP : ∀ t ∈ Icc (y-3*s) (y+3*s), ∀ d ∈ Icc (8*s) D,
      |J (t,y+d)-J (y,y+d)| ≤ A*|t-y|)
    (hLipM : ∀ t ∈ Icc (y-3*s) (y+3*s), ∀ d ∈ Icc (8*s) D,
      |J (y-d,t)-J (y-d,y)| ≤ A*|t-y|)
    (hrow : ∀ d ∈ Icc (8*s) D, |J (y,y+d)+J (y-d,y)-2*J (y,y)| ≤ A*d) :
    let U := 8+4/D
    let V := 972*K + 18*(3*K/(D/4)) + (1+U+U+U*U)*(3*K)/(D/4)
    let Bpop := (200*V*(Real.sqrt (4096*C)+1))*(7+6)
    let Bchart := 6*(C*(6*K+4*K*(1/2+1))+(5/4 : ℝ)*(6*A+12*C)*K)
    let B := K/(D/4)
    let e (t : ℝ) := F t-t
    |2*J (y,y)*Real.log (1/s)*((∫ t in Icc (y-3*s) (y+3*s), e t*φ t)/s) -
      LEANTILT.radialTilt (fun d => J (y,y+d)*e (y+d)+J (y-d,y)*e (y-d)) D s| ≤
      (Bpop + 512*C*K + 48*B*C + 12*B*H + 2*Bchart + A*D +
        |2*J (y,y)*Real.log (D/8)| + 2*C*Real.log 8)*(Δ+E) := by
  dsimp only
  let W := Icc (y-3*s) (y+3*s)
  let e (t : ℝ) := F t-t
  let kp (d : ℝ) := J (y,y+d)
  let km (d : ℝ) := J (y-d,y)
  let ep (d : ℝ) := e (y+d)
  let em (d : ℝ) := e (y-d)
  let L := Real.log n
  let U := 8+4/D
  let V := 972*K+18*(3*K/(D/4))+(1+U+U+U*U)*(3*K)/(D/4)
  let Bpop := (200*V*(Real.sqrt (4096*C)+1))*(7+6)
  let Bchart := 6*(C*(6*K+4*K*(1/2+1))+(5/4 : ℝ)*(6*A+12*C)*K)
  let B := K/(D/4)
  let S := LEANTILT2.score ψ
  have hs := w.scale_pos
  have hD : 0 < D := (show 0 < 8*s by positivity).trans_le w.near_le_outer
  have hD₁ : D ≤ 1 := by linarith
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hΔ, _, heff, hlog, k, l, hk, hl, hk', hl', hdepth⟩ :=
    annular_finite_checks hn₀ hL hΔfit hscale hsb hbD hD₁
  have hE₀ := (Real.sqrt_nonneg _).trans hE
  have hcoarse' (t : ℝ) (ht : |t-y| ∈ Icc b D) : |e t| ≤ 2*δ := by
    by_cases hb : |t-y| ≤ b
    · exact (hlocal t hb).trans hΔδ
    · exact (hcoarse t ⟨lt_of_not_ge hb,ht.2⟩).trans (by linarith)
  have hFmono := hF.1
  have hFm := hFmono.measurable
  have heM : Measurable e := hFm.sub measurable_id
  have hFvalid := isCDF_valid hF
  have hφc := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hψc := continuous_iff_continuousAt.mpr fun t => (hψ t).continuousAt
  have hφ₀ := hφ 0 ((show 2*s < -(0-y) by linarith [w.near_le_outer]).trans_le (neg_le_abs _))
  have hφ₁ := hφ 1 ((show 2*s < 1-y by linarith [w.near_le_outer]).trans_le (le_abs_self _))
  have hWabs (t : ℝ) (ht : t ∈ W) : |t-y| ≤ 3*s := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hWunit (t : ℝ) (ht : t ∈ W) : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ht.1,w.near_le_outer], by linarith [ht.2,w.near_le_outer]⟩
  have h8s : s ≤ 8*s := by linarith
  have hvisit (d : ℝ) (hd : d ∈ Icc s D) : y+d ∈ Ioo (0 : ℝ) 1 ∧ y-d ∈ Ioo (0 : ℝ) 1 :=
    ⟨⟨by linarith [hd.1], by linarith [hd.2]⟩, ⟨by linarith [hd.2], by linarith [hd.1]⟩⟩
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hJabs (p : ℝ × ℝ) (hp : p ∈ orderedTriangle 0 1) : |J p| ≤ C :=
    (abs_of_nonneg (hcapJ p hp).1).trans_le (hcapJ p hp).2
  have hnear (t : ℝ) (ht : t ∈ Icc (y-8*s) (y+8*s)) : |e t| ≤ Δ :=
    hlocal t ((abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans hsb)
  have hFD (t : ℝ) (ht : |t-y| = D) : |e t| ≤ 2*δ := hcoarse' t (by rw [ht]; exact ⟨hbD,le_rfl⟩)
  have hCL : 20*Real.log ((n : ℝ)+1) ≤ 40*L := by
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := Real.log_le_log (show 0 < (n : ℝ)+1 by positivity) (show (n : ℝ)+1 ≤ 2*n by linarith)
    rw [Real.log_mul (by norm_num) hn₀.ne'] at h
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    dsimp [L]
    linarith only [h,h₂,hL]
  have hpop := mixed_centered_annular_fit_of_stationary row μ hbase hC (fun t ht => (hcap₀ t ht).2)
    (fun t ht => (hcap₁ t ht).2) hmJ (fun p hp => (hcapJ p hp).2)
    w hsb hbD hk hl hk' hl' hdepth hn hΔ hL hscale heff hCL hF hlegal hΔs
    (show 2*δ ≤ b/8 by linarith) hlocal hcoarse' hφ hψ₀ hder hψ hψ₁ hc₂ hK h₀ h₁ h₂ h₃ hrect hstationary
  have hpop' : |-(∫ c, weakScore S F c ∂cellLaw μ)/s| ≤ Bpop*Δ := by
    rw [neg_div, abs_neg]
    have hLsqrt : 1 ≤ L*Real.sqrt L := one_le_mul_of_one_le_of_one_le hL
      (by simpa using Real.sqrt_le_sqrt hL)
    refine hpop.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (div_le_self hΔ.le hLsqrt) (by norm_num : (0:ℝ) ≤ 7))
      (mul_le_mul_of_nonneg_left (div_le_self hΔ.le (one_le_pow₀ hL)) (by norm_num : (0:ℝ) ≤ 6)))
      (show 0 ≤ 200*V*(Real.sqrt (4096*C)+1) by dsimp [V,U]; positivity)).trans_eq ?_)
    dsimp only [Bpop]
    ring
  have hres := mixed_fitted_annular_residual w hFmono hΔ.le hΔs
    (show 2*δ ≤ D/8 by linarith) hC hH hK hnear
    (hFD _ (by rw [sub_sub_cancel_left,abs_neg,abs_of_pos hD]))
    (hFD _ (by rw [add_sub_cancel_left,abs_of_pos hD])) hφ hψ₀ hder hψc h₀ h₁
    (fun t ht => (abs_of_nonneg (hcap₀ t (hWunit t ht)).1).trans_le (hcap₀ t (hWunit t ht)).2)
    (fun t ht => (abs_of_nonneg (hcap₁ t (hWunit t ht)).1).trans_le (hcap₁ t (hWunit t ht)).2)
    hJabs hJL hJR hL2 hE
  have hright := directional_chart_comparison (F := F) (φ := φ) (v := fun d => y+d)
    (J := fun p => J (p.1,y+p.2)) hs hsb hbD hD₁ hΔ.le hδ hΔδ hE₀ hC hK hA hL hΔs hδb
    hscale hlog hroot houter hwide hFm (by fun_prop) (by fun_prop)
    (fun d hd => by rw [add_sub_cancel_left,abs_of_nonneg (hs.le.trans (h8s.trans hd.1))])
    hlocal hcoarse hder h₀ h₁ (fun t ht d hd =>
      hJabs _ ⟨hWunit t ht, (hvisit d ⟨h8s.trans hd.1,hd.2⟩).1,
        show t < y+d by linarith [ht.2,hd.1]⟩) hLipP hEp
  have hleft := directional_chart_comparison (F := F) (φ := φ) (v := fun d => y-d)
    (J := fun p => J (y-p.2,p.1)) hs hsb hbD hD₁ hΔ.le hδ hΔδ hE₀ hC hK hA hL hΔs hδb
    hscale hlog hroot houter hwide hFm (by fun_prop) (by fun_prop)
    (fun d hd => by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg (hs.le.trans (h8s.trans hd.1))])
    hlocal hcoarse hder h₀ h₁ (fun t ht d hd =>
      hJabs _ ⟨(hvisit d ⟨h8s.trans hd.1,hd.2⟩).2, hWunit t ht,
        show y-d < t by linarith [ht.1,hd.1]⟩) hLipM hEm
  have hremote (v : ℝ) (hv : 8*s < |v-y|) : φ (F v) = 0 := by
    apply hφ
    apply LEANANN.fitted_annular_support hFmono (show Δ < s by linarith)
      (hnear (y-3*s) ⟨by linarith,by linarith⟩) (hnear (y+3*s) ⟨by linarith,by linarith⟩)
    linarith
  have hsep (t : ℝ) (ht : t ∈ W) (v : ℝ) (hv : |v-y| ∈ Ioc (8*s) D) : F t ≠ F v := by
    have h := (partner_gaps_of_fitting_balls hs hsb hΔs hδb hlocal hcoarse (hWabs _ ht) ⟨hv.1.le,hv.2⟩).1
    exact (sub_ne_zero.mp (abs_pos.mp ((show 0 < |v-y|/2 by linarith [hv.1]).trans_le h))).symm
  have hdecomp := mixed_annular_partner_decomposition μ hbase hms₀ hms₁ hmJ
    (fun t ht => (hcap₀ t ht).1) (fun t ht => (hcap₁ t ht).1) (fun p hp => (hcapJ p hp).1)
    hs w.near_le_outer hy₀ hy₁ hFvalid hder hψc hφ₀ hφ₁ hJabs h₁ hremote hsep
  have hφi : IntegrableOn φ W := hφc.continuousOn.integrableOn_Icc
  have heφ : ∀ᵐ t ∂volume.restrict W, ‖e t*φ t‖ ≤ Δ*φ t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hφpos t)]
      exact mul_le_mul_of_nonneg_right (hlocal t ((hWabs t ht).trans (by linarith))) (hφpos t)
  have hei : IntegrableOn (fun t => e t*φ t) W := (hφi.const_mul Δ).mono'
    (heM.mul hφc.measurable).aestronglyMeasurable heφ
  have havg : |(∫ t in W, e t*φ t)/s| ≤ Δ := by
    have h := norm_integral_le_of_norm_le (hφi.const_mul Δ) heφ
    rw [Real.norm_eq_abs,integral_const_mul,hφnorm] at h
    rwa [abs_div,abs_of_pos hs,div_le_iff₀ hs]
  have herror (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : |e t| ≤ 1 := abs_le.2
    ⟨by dsimp [e]; linarith [(hFvalid.2 t ht).1,ht.2],
      by dsimp [e]; linarith [(hFvalid.2 t ht).2,ht.1]⟩
  have hkp (d : ℝ) (hd : d ∈ Icc s D) : |kp d| ≤ C :=
    hJabs _ ⟨hy, (hvisit d hd).1, show y < y+d by linarith [hd.1]⟩
  have hkm (d : ℝ) (hd : d ∈ Icc s D) : |km d| ≤ C :=
    hJabs _ ⟨(hvisit d hd).2, hy, show y-d < y by linarith [hd.1]⟩
  have hkpM : Measurable kp := hmJ.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  have hkmM : Measurable km := hmJ.comp ((measurable_const.sub measurable_id).prodMk measurable_const)
  have hepM : Measurable ep := heM.comp (by fun_prop)
  have hemM : Measurable em := heM.comp (by fun_prop)
  have hrad (k' q : ℝ → ℝ) (hk' : ∀ d ∈ Icc s D, |k' d| ≤ C)
      (hq : ∀ d ∈ Icc s D, |q d| ≤ 1) (hkm' : Measurable k') (hqm : Measurable q) :
      IntervalIntegrable (fun d => k' d/d) volume (8*s) D ∧
      IntervalIntegrable (fun d => (k' d/d)*q d) volume (8*s) D ∧
      ∀ d ∈ Icc s D, |k' d/d*q d| ≤ C/s := by
    have hd (d : ℝ) (ht : d ∈ Icc s D) : |k' d/d| ≤ C/s := by
      rw [abs_div,abs_of_pos (hs.trans_le ht.1)]
      exact (div_le_div_of_nonneg_right (hk' d ht) (hs.trans_le ht.1).le).trans
        (div_le_div_of_nonneg_left hC hs ht.1)
    have hq' (d : ℝ) (ht : d ∈ Icc s D) : |k' d/d*q d| ≤ C/s := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hd d ht) (hq d ht) (abs_nonneg _) (div_nonneg hC hs.le)
    exact ⟨intervalIntegrable_of_measurable_bound w.near_le_outer (by fun_prop)
      (fun d ht => hd d ⟨h8s.trans ht.1,ht.2⟩),
      intervalIntegrable_of_measurable_bound w.near_le_outer (by fun_prop)
        (fun d ht => hq' d ⟨h8s.trans ht.1,ht.2⟩),hq'⟩
  obtain ⟨hip, hiep, hkpB⟩ := hrad kp ep hkp (fun d hd => herror _ (hvisit d hd).1) hkpM hepM
  obtain ⟨him, hiem, hkmB⟩ := hrad km em hkm (fun d hd => herror _ (hvisit d hd).2) hkmM hemM
  have hcut : IntervalIntegrable (fun d => (kp d*ep d+km d*em d)/d) volume s (8*s) := by
    apply intervalIntegrable_of_measurable_bound (K := C/s+C/s) h8s (by fun_prop)
    intro d hd
    have hd' : d ∈ Icc s D := ⟨hd.1,hd.2.trans w.near_le_outer⟩
    rw [show (kp d*ep d+km d*em d)/d = (kp d/d)*ep d+(km d/d)*em d by ring]
    exact (abs_add_le _ _).trans (add_le_add (hkpB d hd') (hkmB d hd'))
  have hcutB (d : ℝ) (hd : d ∈ Icc s (8*s)) : |kp d*ep d+km d*em d| ≤ 2*C*Δ := by
    have hd' : d ∈ Icc s D := ⟨hd.1,hd.2.trans w.near_le_outer⟩
    have hp : |ep d| ≤ Δ := hnear _ ⟨by linarith [hd.1],by linarith [hd.2]⟩
    have hm' : |em d| ≤ Δ := hnear _ ⟨by linarith [hd.2],by linarith [hd.1]⟩
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    exact (add_le_add (mul_le_mul (hkp d hd') hp (abs_nonneg _) hC)
      (mul_le_mul (hkm d hd') hm' (abs_nonneg _) hC)).trans_eq (by ring)
  have heq := equation10_of_chart_bounds W hs w.near_le_outer hφi hei hφnorm havg
    hip him hiep hiem hcut hcutB hrow hdecomp hpop' hres hright hleft
  refine heq.trans ?_
  have h₄ : 0 ≤ Bpop := by dsimp [Bpop,V,U]; positivity
  have h₅ : 0 ≤ B := by dsimp [B]; positivity
  have hlog8 : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
  change Bpop*Δ + (512*C*K*Δ + 48*B*C*Δ + 12*B*H*E) + Bchart*(Δ+E) + Bchart*(Δ+E) +
    ((A*(D-8*s)+|2*J (y,y)*Real.log (D/8)|)*Δ + (2*C*Δ)*Real.log 8) ≤ _
  change _ ≤ (Bpop + 512*C*K + 48*B*C + 12*B*H + 2*Bchart + A*D +
    |2*J (y,y)*Real.log (D/8)| + 2*C*Real.log 8)*(Δ+E)
  nlinarith only [mul_nonneg h₄ hE₀, mul_nonneg (mul_nonneg hC hK) hE₀,
    mul_nonneg (mul_nonneg h₅ hC) hE₀, mul_nonneg (mul_nonneg h₅ hH) hΔ.le,
    mul_nonneg (mul_nonneg hA hD.le) hE₀, mul_nonneg (mul_nonneg hA hs.le) hΔ.le,
    mul_nonneg (abs_nonneg (2*J (y,y)*Real.log (D/8))) hE₀,
    mul_nonneg (mul_nonneg hC hlog8) hE₀]

theorem mixed_annular_equation_of_fitting_balls
    {n : ℕ} (row : CellSample n) (μ : Design)
    [IsFiniteMeasure (cellBase μ)] [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hms₀ : Measurable s₀) (hms₁ : Measurable s₁) (hmJ : Measurable J)
    {y s b D Δ δ E C K A H : ℝ} {F φ ψ ψ₁ ψ₂ m : ℝ → ℝ}
    (w : AnnularWindow y s D) (hy₀ : 0 < y-D) (hy₁ : y+D < 1)
    (hsb : 8*s ≤ b) (hbD : b ≤ D) (hn : 0 < n) (hL : 1 ≤ Real.log n)
    (hΔfit : LEANANCH.fitScale n ≤ Δ) (hscale : Δ*(Real.log n)^6 ≤ s)
    (hΔs : Δ ≤ s/2) (hδ : 0 ≤ δ) (hδb : δ ≤ b/16) (hΔδ : Δ ≤ 2*δ)
    (hroot : 1 ≤ (Real.log n)^6*Real.sqrt b) (houter : 16*δ^2/b ≤ Δ)
    (hwide : s ≤ b*Real.sqrt b) (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hF : F ∈ maximizingFits reducedLikelihood row) (hlegal : ∀ j, row j ∈ legalCells)
    (hrect : RectangleCounts μ row)
    (hlocal : ∀ t, |t-y| ≤ b → |F t-t| ≤ Δ)
    (hcoarse : ∀ t, |t-y| ∈ Ioc b D → |F t-t| ≤ δ)
    (hφ : ∀ t, 2*s < |t-y| → φ t = 0) (hψ₀ : ∀ t, 2*s < |t-y| → ψ t = 0)
    (hder : ∀ t, HasDerivAt φ (ψ t) t) (hψ : ∀ t, HasDerivAt ψ (ψ₁ t) t)
    (hψ₁ : ∀ t, HasDerivAt ψ₁ (ψ₂ t) t) (hc₂ : Continuous ψ₂)
    (h₀ : ∀ t, |φ t| ≤ K) (h₁ : ∀ t, |ψ t| ≤ K/s)
    (h₂ : ∀ t, |ψ₁ t| ≤ K/(s*s)) (h₃ : ∀ t, |ψ₂ t| ≤ K/(s*s^2))
    (hφpos : ∀ t, 0 ≤ φ t) (hφnorm : ∫ t in Icc (y-3*s) (y+3*s), φ t = s)
    (hcap₀ : ∀ t ∈ Ioo 0 1, s₀ t ∈ Icc 0 C) (hcap₁ : ∀ t ∈ Ioo 0 1, s₁ t ∈ Icc 0 C)
    (hcapJ : ∀ p ∈ orderedTriangle 0 1, J p ∈ Icc 0 C)
    (hJL : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ H*Real.sqrt (m p.1))
    (hJR : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ H*Real.sqrt (m p.2))
    (hL2 : MemLp (fun t => (F t-t)*Real.sqrt (m t)) 2 (volume.restrict (Icc 0 1)))
    (hE : Real.sqrt (∫ t in Icc (0 : ℝ) 1, ((F t-t)*Real.sqrt (m t))^2) ≤ E)
    (hEp : Real.sqrt (∫ d in b..D, (F (y+d)-(y+d))^2) ≤ E)
    (hEm : Real.sqrt (∫ d in b..D, (F (y-d)-(y-d))^2) ≤ E)
    (hLipP : ∀ t ∈ Icc (y-3*s) (y+3*s), ∀ d ∈ Icc (8*s) D,
      |J (t,y+d)-J (y,y+d)| ≤ A*|t-y|)
    (hLipM : ∀ t ∈ Icc (y-3*s) (y+3*s), ∀ d ∈ Icc (8*s) D,
      |J (y-d,t)-J (y-d,y)| ≤ A*|t-y|)
    (hrow : ∀ d ∈ Icc (8*s) D, |J (y,y+d)+J (y-d,y)-2*J (y,y)| ≤ A*d) :
    let U := 8+4/D
    let V := 972*K + 18*(3*K/(D/4)) + (1+U+U+U*U)*(3*K)/(D/4)
    let Bpop := (200*V*(Real.sqrt (4096*C)+1))*(7+6)
    let Bchart := 6*(C*(6*K+4*K*(1/2+1))+(5/4 : ℝ)*(6*A+12*C)*K)
    let B := K/(D/4)
    let e (t : ℝ) := F t-t
    |2*J (y,y)*Real.log (1/s)*((∫ t in Icc (y-3*s) (y+3*s), e t*φ t)/s) -
      LEANTILT.radialTilt (fun d => J (y,y+d)*e (y+d)+J (y-d,y)*e (y-d)) D s| ≤
      (Bpop + 512*C*K + 48*B*C + 12*B*H + 2*Bchart + A*D +
        |2*J (y,y)*Real.log (D/8)| + 2*C*Real.log 8)*(Δ+E) := by
  exact mixed_annular_equation_of_stationary_fitting_balls row μ hbase hms₀ hms₁ hmJ
    w hy₀ hy₁ hsb hbD hn hL hΔfit hscale hΔs hδ hδb hΔδ hroot houter hwide hC hK hA hH
    hF.1 hlegal hrect hlocal hcoarse hφ hψ₀
    (mixed_sample_annular_score_zero w hF hlegal hφ hder
      (continuous_iff_continuousAt.mpr fun u => (hψ u).continuousAt) h₁)
    hder hψ hψ₁ hc₂ h₀ h₁ h₂ h₃ hφpos hφnorm hcap₀ hcap₁ hcapJ hJL hJR hL2 hE hEp hEm hLipP hLipM hrow

#print axioms mixed_annular_equation_of_stationary_fitting_balls
#print axioms mixed_annular_equation_of_fitting_balls

end GW.LEANFULLA
