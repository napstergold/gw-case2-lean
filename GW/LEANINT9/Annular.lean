import GW.LEANINT9.Bump
import GW.LEANINT9.Scales

/-! Instantiate equation (10) on the compact sampling law. -/

open Set MeasureTheory Filter
open scoped ContDiff Topology
open private kernel_integrable from GW.LEANUNIF.Energy

namespace GW.LEANINT9

open LEANG1 LEANMIX LEANANN2 LEANANN3 LEANFBALL LEANJ4A LEANUNIF LEANQR LEANTILT

set_option maxHeartbeats 500000 in
/-- Positive diagonal density yields a pointwise lower bound on the visit
weight throughout the window used in the annular comparisons. -/
theorem visit_weight_lower {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {K y D κ : ℝ}
    (hK : 0 ≤ K) (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    (hD : 0 < D) (hlo : 0 < y-D) (hhi : y+2*D < 1)
    (hpos : ∀ p ∈ Icc (y-D) (y+2*D) ×ˢ Icc (y-D) (y+2*D), κ ≤ J p)
    {t : ℝ} (ht : t ∈ Icc (y-D) (y+D)) :
    κ*D ≤ visitWeight J t := by
  let U := Ioo (0:ℝ) 1
  let V := Ioo (y+D) (y+2*D)
  let g (v : ℝ) := max 0 (J (min t v,max t v))
  have ht₀ : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub : V ⊆ U := fun v hv => ⟨by linarith [hv.1], hv.2.trans hhi⟩
  have hgi : IntegrableOn g U := kernel_integrable hJ hK hcap ht₀
  have hci : IntegrableOn (fun _ : ℝ => κ) V :=
    integrableOn_const.2 (Or.inr (measure_Ioo_lt_top (μ := volume) (a := y+D) (b := y+2*D)))
  have hlen : 0 ≤ y+2*D-(y+D) := by linarith
  calc
    κ*D = ∫ _ in V, κ := by
      change κ*D = ∫ _ in Ioo (y+D) (y+2*D), κ
      rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hlen, smul_eq_mul]
      ring
    _ ≤ ∫ v in V, g v := by
      apply setIntegral_mono_on hci (hgi.mono_set hsub) measurableSet_Ioo
      intro v hv
      have ht' : t ≤ v := ht.2.trans hv.1.le
      change κ ≤ max 0 (J (min t v,max t v))
      rw [min_eq_left ht', max_eq_right ht']
      exact (hpos (t,v) ⟨⟨ht.1,by linarith [ht.2]⟩,
        ⟨by linarith [hv.1],hv.2.le⟩⟩).trans (le_max_right _ _)
    _ ≤ ∫ v in U, g v := setIntegral_mono_set hgi (ae_of_all _ fun _ => le_max_left _ _)
      (Eventually.of_forall hsub)
    _ = visitWeight J t := rfl

set_option maxHeartbeats 800000 in
/-- Equation (10) at every admissible radius on the same rectangle event.
Only the two fitting radii and the compact density bounds enter. -/
theorem score_boxes_of_fitting (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y D κ : ℝ} (hK : 0 < K) (hJ₀ : ∀ p, 0 ≤ J p) (hcap : ∀ p, |J p| ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y-D) (hhi : y+2*D < 1)
    (hpos : ∀ p ∈ Icc (y-D) (y+2*D) ×ˢ Icc (y-D) (y+2*D), κ ≤ J p) :
    ∃ φ : ℝ → ℝ, LEANANN.RadialBump φ ∧ ∃ C ≥ (0:ℝ), ∀ B A : ℝ, 1 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ row : Sample n, RectangleCounts μ row →
      ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) y D B A n F →
      let L := Real.log n
      let Δ := A*LEANANCH.fitScale n
      let E := max 1 (1/Real.sqrt (κ*D)) * preliminaryRadius B n
      ∀ s ∈ Icc (Δ*L^6) (LEANANCH.anchorScale n),
        |2*J (y,y)*Real.log (1/s)*((∫ v in Icc (y-3*s) (y+3*s), (F v-v)*φ (|v-y|/s))/s) -
          radialTilt (fun d => J (y,y+d)*(F (y+d)-(y+d)) +
            J (y-d,y)*(F (y-d)-(y-d))) D s| ≤ C*(Δ+E) := by
  obtain ⟨φ,hφ,hc,hmass⟩ := smooth_radial_bump
  let g (x : ℝ) := φ |x|
  have hg : ContDiff ℝ ∞ g := hc
  have hgs (x : ℝ) (hx : 2 < |x|) : g x = 0 := hφ.zero_off_band _ (Or.inr hx.le)
  have hg₀ : HasCompactSupport g := by
    change IsCompact (closure (Function.support g))
    refine (isCompact_Icc (a := (-2:ℝ)) (b := 2)).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ isClosed_Icc
    intro x hx
    exact abs_le.mp (le_of_not_gt fun h => hx (hgs x h))
  have hc₁ := (contDiff_infty_iff_deriv.mp hg).2
  have hc₂ := (contDiff_infty_iff_deriv.mp hc₁).2
  have hc₃ := (contDiff_infty_iff_deriv.mp hc₂).2
  obtain ⟨M₀,hM₀⟩ := hg.continuous.bounded_above_of_compact_support hg₀
  obtain ⟨M₁,hM₁⟩ := hc₁.continuous.bounded_above_of_compact_support hg₀.deriv
  obtain ⟨M₂,hM₂⟩ := hc₂.continuous.bounded_above_of_compact_support hg₀.deriv.deriv
  obtain ⟨M₃,hM₃⟩ := hc₃.continuous.bounded_above_of_compact_support hg₀.deriv.deriv.deriv
  let M := max (max 0 M₀) (max M₁ (max M₂ M₃))
  have hM : 0 ≤ M := by dsimp [M]; exact le_max_left 0 M₀ |>.trans (le_max_left _ _)
  have hm₀ (x) : |g x| ≤ M := le_trans (by simpa only [Real.norm_eq_abs] using hM₀ x : _)
    (le_max_of_le_left (le_max_right 0 M₀) : M₀ ≤ M)
  have hm₁ (x) : |deriv g x| ≤ M := le_trans (by simpa only [Real.norm_eq_abs] using hM₁ x : _)
    (le_max_of_le_right (le_max_left M₁ _) : M₁ ≤ M)
  have hm₂ (x) : |deriv (deriv g) x| ≤ M := le_trans (by simpa only [Real.norm_eq_abs] using hM₂ x : _)
    (le_max_of_le_right (le_max_of_le_right (le_max_left M₂ M₃)) : M₂ ≤ M)
  have hm₃ (x) : |deriv (deriv (deriv g)) x| ≤ M := le_trans (by simpa only [Real.norm_eq_abs] using hM₃ x : _)
    (le_max_of_le_right (le_max_of_le_right (le_max_right M₂ M₃)) : M₃ ≤ M)
  let H := Real.sqrt (4*K)
  let U := 8+4/D
  let V := 972*M + 18*(3*M/(D/4)) + (1+U+U+U*U)*(3*M)/(D/4)
  let Cpop := (200*V*(Real.sqrt (4096*K)+1))*(7+6)
  let Cchart := 6*(K*(6*M+4*M*(1/2+1))+(5/4:ℝ)*(6*(2*K)+12*K)*M)
  let C := Cpop+512*K*M+24*(M/(D/4))*K+12*(M/(D/4))*H+2*Cchart+2*K*D+
    |2*J (y,y)*Real.log (D/8)|+2*K*Real.log 8
  refine ⟨φ,hφ,C,?_,?_⟩
  · dsimp [C,Cpop,Cchart,V,U,H]
    positivity
  intro B A hA
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventual_volterra_scales hA hD,
    hnat.eventually (manuscript_annular_uniform_inputs (c := 1) (by norm_num) hD)]
    with n hscale hinputs
  dsimp only at hscale hinputs
  intro row hcount F hF hfit
  dsimp only
  intro s hs
  let L := Real.log n
  let b := 1/L
  let δ := (n:ℝ)^(-1/5:ℝ)
  let Δ := A*LEANANCH.fitScale n
  let E₀ := preliminaryRadius B n
  let W := max 1 (1/Real.sqrt (κ*D))
  let E := W*E₀
  obtain ⟨hn,hL,_,hΔ,hfΔ,hΔδ,_,_,_,_,hbD,_⟩ := hscale
  obtain ⟨_,_,_,hδ,hδb,hsdata⟩ := hinputs
  obtain ⟨hs₀,hsb,hΔs,hwide,hroot,houter⟩ := hsdata Δ s hfΔ hs.1 hs.2
  have hyhi : y+D < 1 := by linarith
  have hwindow (x : ℝ) (hx : |x-y| ≤ D) : x ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  let G (x : ℝ) := max 0 (min 1 (F x))
  obtain ⟨hG,hunit,hGF,_⟩ := clip_maximizer hF
  change ∀ x ∈ Ioo (0:ℝ) 1, G x = F x at hGF
  have hfit' (x : ℝ) (hx : |x-y| ≤ D) : |G x-x| ≤ Δ := by
    rw [hGF x (hwindow x hx)]
    simpa only [Δ, fittingFloor, LEANANCH.fitScale, neg_div] using
      hfit.2 x ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  have hcap' (p) (_ : p ∈ closedTriangle) := (le_abs_self _).trans (hcap p)
  obtain ⟨hLp,hE₀⟩ := remote_energy_of_weighted_ball μ hJ hμ hK.le hcap' hF.1 hfit.1
  have hGFae : (fun t => (F t-t)*Real.sqrt (visitWeight J t)) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      fun t => (G t-t)*Real.sqrt (visitWeight J t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with t ht
    rw [hGF t ht]
  have hmeas : (volume : Measure ℝ).restrict (Icc 0 1) = volume.restrict (Ioo 0 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hLpG : MemLp (fun t => (G t-t)*Real.sqrt (visitWeight J t)) 2
      (volume.restrict (Icc 0 1)) := by
    rw [hmeas]
    exact MemLp.ae_eq hGFae hLp
  have hEG : Real.sqrt (∫ t in Icc (0:ℝ) 1, ((G t-t)*Real.sqrt (visitWeight J t))^2) ≤ E₀ := by
    rw [hmeas, integral_congr_ae (hGFae.mono fun t ht => congrArg (fun x : ℝ => x^2) ht.symm)]
    exact hE₀
  have hΔδ' : Δ ≤ δ := by simpa only [δ, coarseRadius, neg_div] using hΔδ
  have hEpos : 0 ≤ E₀ := (Real.sqrt_nonneg _).trans hEG
  have hEle : E₀ ≤ E := le_mul_of_one_le_left hEpos (le_max_left _ _)
  obtain ⟨hEp,hEm⟩ := directional_energy_of_visit_lower_bound hG.1.1.measurable
    (mul_pos hκ hD) (show 0 ≤ b by positivity) hbD hlo.le hyhi.le
    (fun _ ht => visit_weight_lower hJ hK.le hcap' hD hlo hhi hpos ht) hLpG hEG
  have hEE : E₀/Real.sqrt (κ*D) ≤ E := by
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ hEpos
    simp only [W, one_div, le_max_iff, le_refl, or_true]
  let w : AnnularWindow y s D := ⟨hs₀,hsb.trans hbD,hlo.le,hyhi.le⟩
  let z (x : ℝ) := (x-y)/s
  let f (x : ℝ) := g (z x)
  let ψ (x : ℝ) := deriv g (z x)/s
  let ψ₁ (x : ℝ) := deriv (deriv g) (z x)/(s*s)
  let ψ₂ (x : ℝ) := deriv (deriv (deriv g)) (z x)/(s*s^2)
  obtain ⟨hd₀,hd₁,hd₂,hd₃,hd₄,hd₅⟩ :=
    scaled_bump_derivatives (y := y) hs₀
      (fun x => ((contDiff_infty_iff_deriv.mp hg).1 x).hasDerivAt)
      (fun x => ((contDiff_infty_iff_deriv.mp hc₁).1 x).hasDerivAt)
      (fun x => ((contDiff_infty_iff_deriv.mp hc₂).1 x).hasDerivAt) hm₁ hm₂ hm₃
  have hf0 (x : ℝ) (hx : 2*s < |x-y|) : f x = 0 := by
    apply hgs
    dsimp [z]
    rw [abs_div, abs_of_pos hs₀, lt_div_iff₀ hs₀]
    exact hx
  have hψ0 (x : ℝ) (hx : 2*s < |x-y|) : ψ x = 0 := by
    have hz₀ : ∀ᶠ t in 𝓝 x, f t = 0 := by
      have hcabs : ContinuousAt (fun t : ℝ => |t-y|) x := by fun_prop
      filter_upwards [hcabs.eventually_const_lt hx] with t ht
      exact hf0 t ht
    have h := (hd₀ x).congr_of_eventuallyEq (f₁ := fun _ => (0:ℝ)) (Filter.EventuallyEq.symm (show f =ᶠ[𝓝 x] (fun _ => (0:ℝ)) from hz₀))
    exact h.unique (hasDerivAt_const x (0:ℝ))
  obtain ⟨_,_,hnorm,_⟩ := scaled_bump_normalization (y := y) hs₀ hg.continuous
    (fun x => hφ.nonneg |x|) hgs hmass (e := fun t => G t-t)
    (hG.1.1.measurable.sub measurable_id) (fun x hx =>
      hfit' x ((abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩ : |x-y| ≤ 3*s).trans
        (by linarith [w.near_le_outer])))
  have hsym (d : ℝ) (hd : d ∈ Icc (8*s) D) :
      (y,y+d) ∈ closedTriangle ∧ (y-d,y) ∈ closedTriangle := by
    have hnon : 0 ≤ d := by linarith [hd.1]
    simp only [closedTriangle, mem_setOf_eq, Prod.fst, Prod.snd, mem_Icc]
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith [hd.2]⟩,by linarith⟩,
      ⟨⟨by linarith [hd.2],by linarith⟩,⟨by linarith,by linarith⟩,by linarith⟩⟩
  have hdiag : (y,y) ∈ closedTriangle := by
    change y ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ y ≤ y
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,le_rfl⟩
  have hdrow (d) (hd : d ∈ Icc (8*s) D) :
      |J (y,y+d)+J (y-d,y)-2*J (y,y)| ≤ (2*K)*d := by
    have h₁ := hLip _ (hsym d hd).1 _ hdiag
    have h₂ := hLip _ (hsym d hd).2 _ hdiag
    have hd₀ : 0 ≤ d := by linarith [hd.1]
    simp only [Prod.dist_eq, Prod.fst, Prod.snd, dist_self, Real.dist_eq, add_sub_cancel_left, sub_sub_cancel_left,
      abs_neg, abs_of_nonneg hd₀, max_eq_right hd₀, max_eq_left hd₀] at h₁ h₂
    calc
      _ = |(J (y,y+d)-J (y,y))+(J (y-d,y)-J (y,y))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hLipP (x) (hx : x ∈ Icc (y-3*s) (y+3*s)) d (hd : d ∈ Icc (8*s) D) :
      |J (x,y+d)-J (y,y+d)| ≤ (2*K)*|x-y| := by
    have hp : (x,y+d) ∈ closedTriangle := by
      change x ∈ Icc (0:ℝ) 1 ∧ y+d ∈ Icc (0:ℝ) 1 ∧ x ≤ y+d
      exact ⟨⟨by linarith [hx.1,w.near_le_outer],by linarith [hx.2,w.near_le_outer]⟩,
        (hsym d hd).1.2.1,by linarith [hx.2,hd.1]⟩
    have h := hLip _ hp _ (hsym d hd).1
    simp only [Prod.dist_eq, Prod.fst, Prod.snd, dist_self, Real.dist_eq, max_eq_left (abs_nonneg (x-y))] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hLipM (x) (hx : x ∈ Icc (y-3*s) (y+3*s)) d (hd : d ∈ Icc (8*s) D) :
      |J (y-d,x)-J (y-d,y)| ≤ (2*K)*|x-y| := by
    have hp : (y-d,x) ∈ closedTriangle := by
      change y-d ∈ Icc (0:ℝ) 1 ∧ x ∈ Icc (0:ℝ) 1 ∧ y-d ≤ x
      exact ⟨(hsym d hd).2.1,⟨by linarith [hx.1,w.near_le_outer],by linarith [hx.2,w.near_le_outer]⟩,
        by linarith [hx.1,hd.1]⟩
    have h := hLip _ hp _ (hsym d hd).2
    simp only [Prod.dist_eq, Prod.fst, Prod.snd, dist_self, Real.dist_eq, max_eq_right (abs_nonneg (x-y))] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hEq := equation10_from_fitting_balls row μ hJ hμ hJ₀
    (Δ := Δ) (δ := δ) (E := E) (K := M) (C := K) (A := 2*K) (b := b) (j := J (y,y))
    (H := H) (m := visitWeight J) (φ := f) (ψ := ψ) (ψ₁ := ψ₁) (ψ₂ := ψ₂)
    w hlo hyhi hsb hbD (by omega) hL hfΔ hs.1 hΔs hδ hδb (hΔδ'.trans (by linarith only [show 0 ≤ δ from hδ]))
    hroot houter hwide hK.le hM (by positivity) (by positivity) hG hunit
    (fun t ht => hfit' t (ht.trans hbD)) (fun t ht => (hfit' t ht.2).trans hΔδ')
    hf0 hψ0 hd₀ hd₁ hd₂ ((hc₃.continuous.comp (show Continuous z by dsimp [z]; fun_prop)).div_const _)
    (fun _ => hm₀ _) hd₃ hd₄ hd₅ (fun _ => hφ.nonneg _) hnorm
    (fun p _ => (le_abs_self _).trans (hcap p))
    (fun p hp => by
      simpa [H, LEANBRK.orient, Real.coe_toNNReal _ (hJ₀ p)] using row_domination hJ hK hcap' hLip true hp)
    (fun p hp => by
      simpa [H, LEANBRK.orient, Real.coe_toNNReal _ (hJ₀ p)] using row_domination hJ hK hcap' hLip false hp)
    hLpG (hEG.trans hEle) (hEp.trans hEE) (hEm.trans hEE) hLipP hLipM hdrow hcount
  have hfg (t : ℝ) : f t = φ (|t-y|/s) := by
    dsimp [f,g,z]
    rw [abs_div, abs_of_pos hs₀]
  have hbox :
      (∫ t in Icc (y-3*s) (y+3*s), (G t-t)*f t) =
      ∫ t in Icc (y-3*s) (y+3*s), (F t-t)*φ (|t-y|/s) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [hfg, hGF _ (hwindow _ ((abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩ :
      |t-y| ≤ 3*s).trans (by linarith [w.near_le_outer])))]
  have htilt :
      radialTilt (fun d => J (y,y+d)*(G (y+d)-(y+d)) + J (y-d,y)*(G (y-d)-(y-d))) D s =
      radialTilt (fun d => J (y,y+d)*(F (y+d)-(y+d)) + J (y-d,y)*(F (y-d)-(y-d))) D s := by
    unfold radialTilt
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [w.near_le_outer] : s ≤ D)]
    intro d hd
    have hd₀ : 0 ≤ d := hs₀.le.trans hd.1
    dsimp only
    rw [hGF _ (hwindow _ (by rw [add_sub_cancel_left,abs_of_nonneg hd₀]; exact hd.2)),
      hGF _ (hwindow _ (by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg hd₀]; exact hd.2))]
  dsimp only at hEq
  rw [hbox,htilt] at hEq
  simpa only [C,Cpop,Cchart,V,U,H,E,Δ, add_assoc] using hEq

#print axioms visit_weight_lower
#print axioms score_boxes_of_fitting

end GW.LEANINT9
