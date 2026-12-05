import GW.LEANPRE2.Volterra

/-! The compact finite-scale equation (10) on the halving buffer.
The bump and density estimates follow the LEANINT9 annular wrapper.
Here the centre and radius vary under a single uniform bound. -/

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace GW.LEANPRE2

open LEANG1 LEANMIX LEANANN2 LEANANN3 LEANFBALL LEANJ4A LEANUNIF LEANQR LEANTILT
open LEANINT9 (smooth_radial_bump visit_weight_lower)

set_option maxHeartbeats 850000 in
theorem score_boxes_on_halving_ball (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y₀ D κ : ℝ} (hK : 0 < K) (hJ₀ : ∀ p, 0 ≤ J p) (hcap : ∀ p, |J p| ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    (hD : 0 < D) (hκ : 0 < κ) (hlo₀ : 0 < y₀-18*D) (hhi₀ : y₀+18*D < 1)
    (hpositive : ∀ p ∈ Icc (y₀-18*D) (y₀+18*D) ×ˢ Icc (y₀-18*D) (y₀+18*D), κ ≤ J p) :
    ∃ φ : ℝ → ℝ, LEANANN.RadialBump φ ∧ ∃ C ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ y ∈ Icc (y₀-2*D) (y₀+2*D), ∀ row : Sample n, LEANINT9.RectangleCounts μ row →
      ∀ F ∈ fits row, ∀ Δ E₀ : ℝ, 0 ≤ E₀ → weightedError (twoVisitDesign μ) F ≤ E₀ →
        LEANANCH.fitScale n ≤ Δ → Δ ≤ coarseRadius n →
        (∀ v, |v-y| ≤ halvingBuffer (8*D) n → |F v-v| ≤ Δ) →
        (∀ v, |v-y| ≤ D → |F v-v| ≤ coarseRadius n) →
        ∀ s ∈ Icc (Δ*(Real.log n)^6) (LEANANCH.anchorScale n),
          |2*J (y,y)*Real.log (1/s)*((∫ v in Icc (y-3*s) (y+3*s), (F v-v)*φ (|v-y|/s))/s) -
            radialTilt (fun d => J (y,y+d)*(F (y+d)-(y+d)) +
              J (y-d,y)*(F (y-d)-(y-d))) D s| ≤
                C*(Δ+max 1 (1/Real.sqrt (κ*D))*E₀) := by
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
    2*K*|Real.log (D/8)|+2*K*Real.log 8
  refine ⟨φ,hφ,C,?_,?_⟩
  · dsimp [C,Cpop,Cchart,V,U,H]
    positivity
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    hnat.eventually (manuscript_annular_uniform_inputs (c := D/4) (by positivity) hD)]
    with n hn hinputs
  intro y hy row hcount F hF Δ E₀ hE₀ henergy hfΔ hΔδ hlocal hcoarse s hs
  let L := Real.log n
  let b := (D/4)/L
  let δ := (n:ℝ)^(-1/5:ℝ)
  let W := max 1 (1/Real.sqrt (κ*D))
  let E := W*E₀
  have hlo : 0 < y-D := by linarith [hy.1]
  have hhi : y+2*D < 1 := by linarith [hy.2]
  have hyhi : y+D < 1 := by linarith
  have hpos : ∀ p ∈ Icc (y-D) (y+2*D) ×ˢ Icc (y-D) (y+2*D), κ ≤ J p := by
    intro p hp
    exact hpositive p ⟨⟨by linarith [hp.1.1,hy.1],by linarith [hp.1.2,hy.2]⟩,
      ⟨by linarith [hp.2.1,hy.1],by linarith [hp.2.2,hy.2]⟩⟩
  have hbEq : b = halvingBuffer (8*D) n := by dsimp [b,L,halvingBuffer]; ring
  obtain ⟨_,hL,hbD,hδ,hδb,hsdata⟩ := hinputs
  obtain ⟨hs₀,hsb,hΔs,hwide,hroot,houter⟩ := hsdata Δ s hfΔ hs.1 hs.2
  have hwindow (x : ℝ) (hx : |x-y| ≤ D) : x ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  let G (x : ℝ) := max 0 (min 1 (F x))
  obtain ⟨hG,hunit,hGF,_⟩ := clip_maximizer hF
  change ∀ x ∈ Ioo (0:ℝ) 1, G x = F x at hGF
  have hfit' (x : ℝ) (hx : |x-y| ≤ b) : |G x-x| ≤ Δ := by
    rw [hGF x (hwindow x (hx.trans hbD))]
    exact hlocal x (hx.trans_eq hbEq)
  have hcoarse' (x : ℝ) (hx : |x-y| ∈ Ioc b D) : |G x-x| ≤ δ := by
    rw [hGF x (hwindow x hx.2)]
    simpa only [δ,coarseRadius,neg_div] using hcoarse x hx.2
  have hcap' (p) (_ : p ∈ closedTriangle) := (le_abs_self _).trans (hcap p)
  obtain ⟨hLp,hEnergy⟩ := remote_energy_of_weighted_ball μ hJ hμ hK.le hcap' hF.1 henergy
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
    exact hEnergy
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
        (by linarith only [hsb,hs₀])))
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
    w hlo hyhi hsb hbD hn hL hfΔ hs.1 hΔs hδ hδb (hΔδ'.trans (by linarith only [show 0 ≤ δ from hδ]))
    hroot houter hwide hK.le hM (by positivity) (by positivity) hG hunit
    hfit' hcoarse'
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
  have hlog : |2*J (y,y)*Real.log (D/8)| ≤ 2*K*|Real.log (D/8)| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
    exact hcap _
  have hsum : 0 ≤ Δ+E := by
    have hΔ : 0 ≤ Δ := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hfΔ
    dsimp [E,W]
    positivity
  refine hEq.trans (mul_le_mul_of_nonneg_right ?_ hsum)
  dsimp [C,Cpop,Cchart,V,U]
  linarith only [hlog]

#print axioms score_boxes_on_halving_ball

end GW.LEANPRE2
