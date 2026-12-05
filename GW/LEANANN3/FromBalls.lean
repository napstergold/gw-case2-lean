import GW.LEANANN3.Centered
import GW.LEANANN3.Directional
import GW.LEANANN3.Equation

open Set MeasureTheory
open GW.LEANANN2 GW.LEANG1 GW.LEANMIX GW.LEANK1B
open private weakScore_measurable from GW.LEANK1B.WeakScore

namespace GW.LEANANN3

/-- Equation (10), for a compact maximizing fit on the rectangle event and
fitting balls. The two directional L² budgets share the energy parameter
with the absolute remote row bound. All three score bounds are derived. -/
theorem equation10_from_fitting_balls
    {n : ℕ} (row : Sample n) (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJm : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hJpos : ∀ p, 0 ≤ J p) {y s b D Δ δ E C K A H j : ℝ} {F φ ψ ψ₁ ψ₂ m : ℝ → ℝ}
    (w : AnnularWindow y s D) (hy₀ : 0 < y-D) (hy₁ : y+D < 1)
    (hsb : 8*s ≤ b) (hbD : b ≤ D) (hn : 0 < n) (hL : 1 ≤ Real.log n)
    (hΔfit : LEANANCH.fitScale n ≤ Δ) (hscale : Δ*(Real.log n)^6 ≤ s)
    (hΔs : Δ ≤ s/2) (hδ : 0 ≤ δ) (hδb : δ ≤ b/16) (hΔδ : Δ ≤ 2*δ)
    (hroot : 1 ≤ (Real.log n)^6*Real.sqrt b) (houter : 16*δ^2/b ≤ Δ)
    (hwide : s ≤ b*Real.sqrt b) (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hF : F ∈ fits row) (hunit : ∀ x, F x ∈ Icc 0 1)
    (hlocal : ∀ t, |t-y| ≤ b → |F t-t| ≤ Δ)
    (hcoarse : ∀ t, |t-y| ∈ Ioc b D → |F t-t| ≤ δ)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0) (hψ₀ : ∀ u, 2*s < |u-y| → ψ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hψ : ∀ u, HasDerivAt ψ (ψ₁ u) u)
    (hψ₁ : ∀ u, HasDerivAt ψ₁ (ψ₂ u) u) (hc₂ : Continuous ψ₂)
    (h₀ : ∀ u, |φ u| ≤ K) (h₁ : ∀ u, |ψ u| ≤ K/s)
    (h₂ : ∀ u, |ψ₁ u| ≤ K/(s*s)) (h₃ : ∀ u, |ψ₂ u| ≤ K/(s*s^2))
    (hφpos : ∀ t, 0 ≤ φ t) (hφnorm : ∫ t in Icc (y-3*s) (y+3*s), φ t = s)
    (hcap : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, J p ≤ C)
    (hJL : ∀ p ∈ orderedTriangle 0 1, J p ≤ H*Real.sqrt (m p.1))
    (hJR : ∀ p ∈ orderedTriangle 0 1, J p ≤ H*Real.sqrt (m p.2))
    (hL2 : MemLp (fun t => (F t-t)*Real.sqrt (m t)) 2 (volume.restrict (Icc 0 1)))
    (hE : Real.sqrt (∫ t in Icc (0:ℝ) 1, ((F t-t)*Real.sqrt (m t))^2) ≤ E)
    (hEp : Real.sqrt (∫ d in b..D, (F (y+d)-(y+d))^2) ≤ E)
    (hEm : Real.sqrt (∫ d in b..D, (F (y-d)-(y-d))^2) ≤ E)
    (hLipP : ∀ t ∈ Icc (y-3*s) (y+3*s), ∀ d ∈ Icc (8*s) D,
      |J (t,y+d)-J (y,y+d)| ≤ A*|t-y|)
    (hLipM : ∀ t ∈ Icc (y-3*s) (y+3*s), ∀ d ∈ Icc (8*s) D,
      |J (y-d,t)-J (y-d,y)| ≤ A*|t-y|)
    (hrow : ∀ d ∈ Icc (8*s) D, |J (y,y+d)+J (y-d,y)-2*j| ≤ A*d)
    (hcount : ∀ R : LEANEMP2.TaggedRectangle 3,
      |(∑ q, R.event.indicator (fun _ => (1 : ℝ)) (LEANC3.taggedObservation (row q))) -
        n * ((observationLaw μ id).map LEANC3.taggedObservation).real R.event| ≤
        2 * Real.sqrt (n * ((observationLaw μ id).map LEANC3.taggedObservation).real R.event * (20*Real.log ((n:ℝ)+1))) +
        5 * (20*Real.log ((n:ℝ)+1))) :
    let U := 8+4/D
    let V := 972*K + 18*(3*K/(D/4)) + (1+U+U+U*U)*(3*K)/(D/4)
    let Bpop := (200*V*(Real.sqrt (4096*C)+1))*(7+6)
    let Bchart := 6*(C*(6*K+4*K*(1/2+1))+(5/4:ℝ)*(6*A+12*C)*K)
    let B := K/(D/4)
    let e := fun t => F t-t
    |2*j*Real.log (1/s)*((∫ t in Icc (y-3*s) (y+3*s), e t*φ t)/s) -
      LEANTILT.radialTilt (fun d => J (y,y+d)*e (y+d)+J (y-d,y)*e (y-d)) D s| ≤
      (Bpop + 512*C*K + 24*B*C + 12*B*H + 2*Bchart + A*D +
        |2*j*Real.log (D/8)| + 2*C*Real.log 8)*(Δ+E) := by
  dsimp only
  let W := Icc (y-3*s) (y+3*s)
  let T := orderedTriangle 0 1
  let e (t : ℝ) := F t-t
  let kp (d : ℝ) := J (y,y+d)
  let km (d : ℝ) := J (y-d,y)
  let ep (d : ℝ) := e (y+d)
  let em (d : ℝ) := e (y-d)
  have hs := w.scale_pos
  have hD : 0 < D := (show 0 < 8*s by positivity).trans_le w.near_le_outer
  have hD₁ : D ≤ 1 := by linarith
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hΔ,_,heff,hlog,k,l,hk,hl,hk',hl',hdepth⟩ :=
    annular_finite_checks hn₀ hL hΔfit hscale hsb hbD hD₁
  have hcoarse' (t) (ht : |t-y| ∈ Icc b D) : |F t-t| ≤ 2*δ := by
    by_cases h : |t-y| ≤ b
    · exact (hlocal t h).trans hΔδ
    · exact (hcoarse t ⟨lt_of_not_ge h,ht.2⟩).trans (by linarith)
  have hunitW (t) (ht : t ∈ W) : t ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [ht.1,w.near_le_outer],by linarith [ht.2,w.near_le_outer]⟩
  have hvisit (d) (hd : d ∈ Icc s D) : y+d ∈ Icc (0:ℝ) 1 ∧ y-d ∈ Icc (0:ℝ) 1 := by
    exact ⟨⟨by linarith [hd.1],by linarith [hd.2]⟩,⟨by linarith [hd.2],by linarith [hd.1]⟩⟩
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hcapT (p) (hp : p ∈ T) : J p ≤ C :=
    hcap p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1⟩
  have hE₀ : 0 ≤ E := (Real.sqrt_nonneg _).trans hE
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hLc : 0 ≤ 20*Real.log ((n:ℝ)+1) := by
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hCL : 20*Real.log ((n:ℝ)+1) ≤ 40*Real.log n := by
    have h := Real.log_le_log (show 0 < (n:ℝ)+1 by positivity) (show (n:ℝ)+1 ≤ 2*n by linarith)
    rw [Real.log_mul (by norm_num) hn₀.ne'] at h
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    linarith only [h,h₂,hL]
  have hpop := centered_annular_fit row μ hJm hμ hC hcapT w hsb hbD hk hl hk' hl' hdepth
    hn hΔ hL hscale heff hF hunit hΔs (by linarith) hlocal hcoarse'
    hφ hψ₀ hder hψ hψ₁ hc₂ hK h₀ h₁ h₂ h₃ hLc hCL hcount
  have hWabs (t) (ht : t ∈ W) : |t-y| ≤ 3*s := abs_le.2 ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h8s : s ≤ 8*s := by linarith
  have hright := directional_chart_comparison (F := F) (φ := φ) (v := fun d => y+d)
    (J := fun p => J (p.1,y+p.2)) hs hsb hbD hD₁ hΔ.le hδ hΔδ hE₀ hC hK hA hL hΔs hδb
    hscale hlog hroot houter hwide hF.1.1.measurable (by fun_prop) (by fun_prop)
    (fun d hd => by rw [add_sub_cancel_left,abs_of_nonneg (hs.le.trans (h8s.trans hd.1))])
    hlocal hcoarse hder h₀ h₁ (fun t ht d hd => by
      rw [abs_of_nonneg (hJpos _)]
      exact hcap _ ⟨hunitW _ ht,(hvisit _ ⟨h8s.trans hd.1,hd.2⟩).1⟩) hLipP hEp
  have hleft := directional_chart_comparison (F := F) (φ := φ) (v := fun d => y-d)
    (J := fun p => J (y-p.2,p.1)) hs hsb hbD hD₁ hΔ.le hδ hΔδ hE₀ hC hK hA hL hΔs hδb
    hscale hlog hroot houter hwide hF.1.1.measurable (by fun_prop) (by fun_prop)
    (fun d hd => by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg (hs.le.trans (h8s.trans hd.1))])
    hlocal hcoarse hder h₀ h₁ (fun t ht d hd => by
      rw [abs_of_nonneg (hJpos _)]
      exact hcap _ ⟨(hvisit _ ⟨h8s.trans hd.1,hd.2⟩).2,hunitW _ ht⟩) hLipM hEm
  have hS : Measurable (fun p : ℝ × ℝ => LEANTILT2.score ψ p.1 p.2) := by
    have hc : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hψ t).continuousAt
    simpa only [LEANTILT2.score,one_mul] using
      (continuous_affine_average (c := fun _ => 1) hc continuous_const).measurable
  have hwm := weakScore_measurable hF.1 hS
  have hsep (t) (ht : t ∈ W) (v) (hv : |v-y| ∈ Ioc (8*s) D) : F t ≠ F v := by
    have h := (partner_gaps_of_fitting_balls hs hsb hΔs hδb hlocal hcoarse (hWabs _ ht)
      ⟨hv.1.le,hv.2⟩).1
    have hp : 0 < |v-y|/2 := by linarith [hv.1]
    exact (sub_ne_zero.mp (abs_pos.mp (hp.trans_le h))).symm
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hψ t).continuousAt
  have hnear (t) (ht : t ∈ Icc (y-8*s) (y+8*s)) : |F t-t| ≤ Δ :=
    hlocal t ((abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans hsb)
  have hFD (t) (ht : |t-y| = D) : |F t-t| ≤ 2*δ := hcoarse' t (by rw [ht]; exact ⟨hbD,le_rfl⟩)
  have hφi : IntegrableOn φ W := hφc.continuousOn.integrableOn_Icc
  have heφ : ∀ᵐ t ∂volume.restrict W, ‖e t*φ t‖ ≤ Δ*φ t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hφpos t)]
      exact mul_le_mul_of_nonneg_right (hlocal t ((hWabs t ht).trans (by linarith))) (hφpos t)
  have hei : IntegrableOn (fun t => e t*φ t) W := (hφi.const_mul Δ).mono'
    ((hF.1.1.measurable.sub measurable_id).mul hφc.measurable).aestronglyMeasurable heφ
  have havg : |(∫ t in W, e t*φ t)/s| ≤ Δ := by
    have hh := norm_integral_le_of_norm_le (hφi.const_mul Δ) heφ
    rw [Real.norm_eq_abs,integral_const_mul,hφnorm] at hh
    rwa [abs_div,abs_of_pos hs,div_le_iff₀ hs]
  have hJclip (p : ℝ × ℝ) : (Real.toNNReal (J p) : ℝ) = J p := Real.coe_toNNReal _ (hJpos p)
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hfin : volume T < ⊤ := (measure_mono (show T ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 from
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1⟩)).trans_lt
      ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)
  have hi {f : ℝ × ℝ → ℝ} {N : ℝ} (hf : Measurable f) (hb : ∀ p ∈ T, |f p| ≤ N) :
      IntegrableOn f T :=
    (integrableOn_const.2 (Or.inr hfin) : IntegrableOn (fun _ => N) T volume).mono'
      hf.aestronglyMeasurable ((ae_restrict_mem hT).mono fun p hp => by simpa [Real.norm_eq_abs] using hb p hp)
  have herror (t) (ht : t ∈ Icc (0:ℝ) 1) : |e t| ≤ 1 := abs_le.2
    ⟨by dsimp [e]; linarith [(hunit t).1,ht.2],by dsimp [e]; linarith [(hunit t).2,ht.1]⟩
  have heM : Measurable e := hF.1.1.measurable.sub measurable_id
  have hF₁ := hF.1.1.measurable.comp (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
  have hF₂ := hF.1.1.measurable.comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
  have hscore (u v : ℝ) : |LEANTILT2.score ψ u v| ≤ K/s :=
    (LEANL6.near_weight_envelopes (x := u) (y := v) h₁ h₂ h₃).1
  have hiL : IntegrableOn (fun p => J p*(e p.1*LEANTILT2.score ψ 0 (F p.1))) T := by
    apply hi (N := C*(1*(K/s)))
      (hJm.mul ((heM.comp measurable_fst).mul (hS.comp (measurable_const.prodMk hF₁))))
    intro p hp
    rw [abs_mul,abs_mul,abs_of_nonneg (hJpos _)]
    exact mul_le_mul (hcapT p hp) (mul_le_mul (herror _ (Ioo_subset_Icc_self hp.1)) (hscore _ _)
      (abs_nonneg _) zero_le_one) (by positivity) hC
  have hiR : IntegrableOn (fun p => J p*(e p.2*LEANTILT2.score ψ (F p.2) 1)) T := by
    apply hi (N := C*(1*(K/s)))
      (hJm.mul ((heM.comp measurable_snd).mul (hS.comp (hF₂.prodMk measurable_const))))
    intro p hp
    rw [abs_mul,abs_mul,abs_of_nonneg (hJpos _)]
    exact mul_le_mul (hcapT p hp) (mul_le_mul (herror _ (Ioo_subset_Icc_self hp.2.1)) (hscore _ _)
      (abs_nonneg _) zero_le_one) (by positivity) hC
  have hiM : IntegrableOn (fun p => J p*(e p.2-e p.1)*LEANTILT2.score ψ (F p.1) (F p.2)) T := by
    apply hi (N := C*2*(K/s))
      ((hJm.mul ((heM.comp measurable_snd).sub (heM.comp measurable_fst))).mul
        (hS.comp (hF₁.prodMk hF₂)))
    intro p hp
    rw [abs_mul,abs_mul,abs_of_nonneg (hJpos _)]
    have hsub := (abs_sub (e p.2) (e p.1)).trans
      (add_le_add (herror _ (Ioo_subset_Icc_self hp.2.1)) (herror _ (Ioo_subset_Icc_self hp.1)))
    exact mul_le_mul (mul_le_mul (hcapT p hp) (by norm_num at hsub; exact hsub) (abs_nonneg _) hC)
      (hscore _ _) (abs_nonneg _) (by positivity)
  have hkub (k : ℝ → ℝ) (hk : ∀ d ∈ Icc s D, |k d| ≤ C)
      (q : ℝ → ℝ) (hq : ∀ d ∈ Icc s D, |q d| ≤ 1) (hk' : Measurable k) (hq' : Measurable q) :
      IntervalIntegrable (fun d => k d/d) volume (8*s) D ∧
      IntervalIntegrable (fun d => (k d/d)*q d) volume (8*s) D ∧
      ∀ d ∈ Icc s D, |k d/d*q d| ≤ C/s := by
    have h (d) (hd : d ∈ Icc s D) : |k d/d| ≤ C/s := by
      rw [abs_div,abs_of_pos (hs.trans_le hd.1)]
      exact (div_le_div_of_nonneg_right (hk d hd) (hs.trans_le hd.1).le).trans
        (div_le_div_of_nonneg_left hC hs hd.1)
    have hqB (d) (hd : d ∈ Icc s D) : |k d/d*q d| ≤ C/s := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (h d hd) (hq d hd) (abs_nonneg _) (show 0 ≤ C/s by positivity)
    exact ⟨intervalIntegrable_of_measurable_bound w.near_le_outer (by fun_prop)
      (fun d hd => h d ⟨h8s.trans hd.1,hd.2⟩),
      intervalIntegrable_of_measurable_bound w.near_le_outer (by fun_prop)
        (fun d hd => hqB d ⟨h8s.trans hd.1,hd.2⟩),hqB⟩
  have hkp (d) (hd : d ∈ Icc s D) : |kp d| ≤ C := by
    rw [show kp d = J (y,y+d) from rfl,abs_of_nonneg (hJpos _)]
    exact hcap _ ⟨hy,(hvisit _ hd).1⟩
  have hkm (d) (hd : d ∈ Icc s D) : |km d| ≤ C := by
    rw [show km d = J (y-d,y) from rfl,abs_of_nonneg (hJpos _)]
    exact hcap _ ⟨(hvisit _ hd).2,hy⟩
  have hkpM : Measurable kp := hJm.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  have hkmM : Measurable km := hJm.comp ((measurable_const.sub measurable_id).prodMk measurable_const)
  have hepM : Measurable ep := heM.comp (by fun_prop)
  have hemM : Measurable em := heM.comp (by fun_prop)
  obtain ⟨hip, hiep, hkpB⟩ := hkub kp hkp ep (fun d hd => herror _ (hvisit d hd).1) hkpM hepM
  obtain ⟨him, hiem, hkmB⟩ := hkub km hkm em (fun d hd => herror _ (hvisit d hd).2) hkmM hemM
  have hcut : IntervalIntegrable (fun d => (kp d*ep d+km d*em d)/d) volume s (8*s) := by
    apply intervalIntegrable_of_measurable_bound (K := C/s+C/s) h8s (by fun_prop)
    intro d hd
    have hd' : d ∈ Icc s D := ⟨hd.1,hd.2.trans w.near_le_outer⟩
    rw [show (kp d*ep d+km d*em d)/d = (kp d/d)*ep d+(km d/d)*em d by ring]
    exact (abs_add_le _ _).trans (add_le_add (hkpB d hd') (hkmB d hd'))
  have hcutB (d) (hd : d ∈ Icc s (8*s)) : |kp d*ep d+km d*em d| ≤ 2*C*Δ := by
    have hd' : d ∈ Icc s D := ⟨hd.1,hd.2.trans w.near_le_outer⟩
    have hp : |ep d| ≤ Δ := hnear _ ⟨by linarith [hd.1],by linarith [hd.2]⟩
    have hm' : |em d| ≤ Δ := hnear _ ⟨by linarith [hd.2],by linarith [hd.1]⟩
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    exact (add_le_add (mul_le_mul (hkp d hd') hp (abs_nonneg _) hC)
      (mul_le_mul (hkm d hd') hm' (abs_nonneg _) hC)).trans_eq (by ring)
  let U := 8+4/D
  let V := 972*K+18*(3*K/(D/4))+(1+U+U+U*U)*(3*K)/(D/4)
  let Bpop := (200*V*(Real.sqrt (4096*C)+1))*(7+6)
  let Bchart := 6*(C*(6*K+4*K*(1/2+1))+(5/4:ℝ)*(6*A+12*C)*K)
  have heq := equation10_of_compact_localized_bounds μ hJm hμ w hy₀ hy₁ hF.1.1 hΔ.le hΔs
    (show 2*δ ≤ D/8 by linarith) hC hH hK hA (j := j) (Bpop := Bpop) (Bchart := Bchart)
    (by dsimp [Bpop,V,U]; positivity) hnear
    (hFD _ (by rw [sub_sub_cancel_left,abs_neg,abs_of_pos hD]))
    (hFD _ (by rw [add_sub_cancel_left,abs_of_pos hD])) hφ hψ₀ hder hψc h₀ h₁ hL2 hE hwm hsep
  simp only [hJclip] at heq
  exact heq (fun p hp => by rw [abs_of_nonneg (hJpos p)]; exact hcapT p hp)
    (fun p hp => by rw [abs_of_nonneg (hJpos p)]; exact hJL p hp)
    (fun p hp => by rw [abs_of_nonneg (hJpos p)]; exact hJR p hp)
    hiL hiR hiM hφi hei hφnorm havg hip him hiep hiem hcut hcutB hrow hpop hright hleft

#print axioms equation10_from_fitting_balls

end GW.LEANANN3
