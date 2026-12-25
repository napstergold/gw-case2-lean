import GW.LEANFULLC.CombPairingRate
import GW.LEANFULLC.CombInverseComparison

/-! Uniform control of the return-row forcings in (S10.8). -/

open Filter MeasureTheory Set

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANINT9

noncomputable section

def combReturnForcing (D : CombDesign) (i : Fin 3) (u y x : ℝ) : ℝ :=
  D.peakAt i x * (u-x) / (y-x)^2

private def combReturnForcingDerivative (D : CombDesign) (i : Fin 3)
    (u y x : ℝ) : ℝ :=
  (deriv D.peak (x-coreStart i)*(u-x)-D.peakAt i x)/(y-x)^2 +
    2*D.peakAt i x*(u-x)/(y-x)^3

private theorem comb_return_forcing_regular {D : CombDesign} (h : D.allowed) :
    ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧ ∀ (i : Fin 3) {u y : ℝ},
      u ∈ Icc (78/100:ℝ) (869/1000) → y ∈ Icc (79/100:ℝ) (87/100) →
      let g := combReturnForcing D i u y
      let dg := combReturnForcingDerivative D i u y
      ContinuousOn g (core i) ∧ ContinuousOn dg (core i) ∧
        (∀ x ∈ core i, HasDerivWithinAt g (dg x) (core i) x) ∧
        (∀ x ∈ core i, |g x| ≤ M) ∧ (∀ x ∈ core i, |dg x| ≤ N) := by
  obtain ⟨_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,_,hs,_,hp,_⟩ := h
  have hd : Continuous (deriv D.peak) := hs.continuous_deriv (by simp)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1/10)).exists_bound_of_continuousOn
    hd.continuousOn
  let P := 2 / D.peakWidth
  let Q := max K 0
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := le_max_right _ _
  refine ⟨36*P,36*(Q+P)+432*P,by positivity,by positivity,?_⟩
  intro i u y hu hy g dg
  have hxgap (x : ℝ) (hx : x ∈ core i) : (1/6:ℝ) ≤ y-x := by
    linarith only [hy.1,(comb_core_range hx).2]
  have hz (x : ℝ) (hx : x ∈ core i) : y-x ≠ 0 := by linarith only [hxgap x hx]
  have hq : Continuous (D.peakAt i) := hs.continuous.comp (continuous_id.sub continuous_const)
  have hq' : Continuous (fun x => deriv D.peak (x-coreStart i)) :=
    hd.comp (continuous_id.sub continuous_const)
  have hyx : Continuous (fun x : ℝ => y-x) := continuous_const.sub continuous_id
  have hux : Continuous (fun x : ℝ => u-x) := continuous_const.sub continuous_id
  refine ⟨(hq.mul hux).continuousOn.div (hyx.pow 2).continuousOn
      (fun x hx => pow_ne_zero _ (hz x hx)), ?_, ?_, ?_, ?_⟩
  · dsimp [dg,combReturnForcingDerivative]
    exact (((hq'.mul hux).sub hq).continuousOn.div (hyx.pow 2).continuousOn
        (fun x hx => pow_ne_zero _ (hz x hx))).add
      (((continuous_const.mul hq).mul hux).continuousOn.div (hyx.pow 3).continuousOn
        (fun x hx => pow_ne_zero _ (hz x hx)))
  · intro x hx
    have hqD : HasDerivAt (D.peakAt i) (deriv D.peak (x-coreStart i)) x := by
      have H := (hs.differentiable (by simp) (x-coreStart i)).hasDerivAt.comp x
        ((hasDerivAt_id x).sub_const (coreStart i))
      simpa only [CombDesign.peakAt, id_eq, mul_one] using H
    have hY : HasDerivAt (fun z : ℝ => y-z) (-1) x :=
      (hasDerivAt_id x).const_sub y
    have hU : HasDerivAt (fun z : ℝ => u-z) (-1) x :=
      (hasDerivAt_id x).const_sub u
    have H := ((hqD.mul hU).div (hY.pow 2) (pow_ne_zero _ (hz x hx))).hasDerivWithinAt
      (s := core i)
    convert H using 1
    dsimp [dg,combReturnForcingDerivative]
    field_simp [hz x hx]
    ring
  · intro x hx
    have huB : |u-x| ≤ 1 := abs_le.2
      ⟨by linarith only [hu.1,(comb_core_range hx).2],
        by linarith only [hu.2,(comb_core_range hx).1]⟩
    have hqB : |D.peakAt i x| ≤ P := by
      simpa only [CombDesign.peakAt, abs_of_nonneg (hp (x-coreStart i)).1] using
        (hp (x-coreStart i)).2
    have hsq : (1/36:ℝ) ≤ (y-x)^2 := by nlinarith only [hxgap x hx, sq_nonneg (y-x-1/6)]
    change |D.peakAt i x * (u-x) / (y-x)^2| ≤ 36*P
    rw [abs_div,abs_of_nonneg (sq_nonneg (y-x)),abs_mul]
    apply (div_le_iff₀ (sq_pos_of_ne_zero (hz x hx))).2
    calc
      _ ≤ P*1 := mul_le_mul hqB huB (abs_nonneg _) hP
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hsq hP]
  · intro x hx
    have hqB : |D.peakAt i x| ≤ P := by
      simpa only [CombDesign.peakAt, abs_of_nonneg (hp (x-coreStart i)).1] using
        (hp (x-coreStart i)).2
    have hx' : x-coreStart i ∈ Icc (0:ℝ) (1/10) :=
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hdB : |deriv D.peak (x-coreStart i)| ≤ Q := by
      rw [← Real.norm_eq_abs]
      exact (hK _ hx').trans (le_max_left _ _)
    have huB : |u-x| ≤ 1 := abs_le.2
      ⟨by linarith only [hu.1,(comb_core_range hx).2],
        by linarith only [hu.2,(comb_core_range hx).1]⟩
    have hg₀ : 0 < y-x := by linarith only [hxgap x hx]
    have hsq : (1/36:ℝ) ≤ (y-x)^2 := by nlinarith only [hxgap x hx, sq_nonneg (y-x-1/6)]
    have hcube : (1/216:ℝ) ≤ (y-x)^3 := by
      calc
        _ = (1/36:ℝ)*(1/6) := by norm_num
        _ ≤ (y-x)^2*(y-x) := mul_le_mul hsq (hxgap x hx) (by positivity) (sq_nonneg _)
        _ = _ := by ring
    have hnum₁ : |deriv D.peak (x-coreStart i)*(u-x)-D.peakAt i x| ≤ Q+P := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith only [mul_le_mul hdB huB (abs_nonneg _) hQ,hqB]
    have hnum₂ : |2*D.peakAt i x*(u-x)| ≤ 2*P := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      simpa using mul_le_mul (mul_le_mul_of_nonneg_left hqB (by norm_num : (0:ℝ) ≤ 2))
        huB (abs_nonneg _) (by positivity : 0 ≤ 2*P)
    dsimp [dg,combReturnForcingDerivative]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div,abs_of_pos (pow_pos hg₀ _)]
      apply (div_le_iff₀ (pow_pos hg₀ _)).2
      exact hnum₁.trans (by nlinarith only [mul_le_mul_of_nonneg_left hsq (add_nonneg hQ hP)])
    · rw [abs_div,abs_of_pos (pow_pos hg₀ _)]
      apply (div_le_iff₀ (pow_pos hg₀ _)).2
      exact hnum₂.trans (by nlinarith only [mul_le_mul_of_nonneg_left hcube hP])

private theorem comb_link_test_mass_bound {D : CombDesign} (h : D.allowed)
    (i : Fin 3) {v : ℝ → ℝ} (hv : Continuous v) {z : ℝ}
    (hz : z ∈ Icc (68/100:ℝ) (87/100)) :
    |combLinkTest (combCoreLaw i) (D.peakAt i) v z| ≤
      (25/2)*(2/D.peakWidth)*(∫ x, |v x| ∂combCoreLaw i) := by
  obtain ⟨_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := h
  let P := 2 / D.peakWidth
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hvI : Integrable (fun x => |v x|) (combCoreLaw i) := hv.abs.continuousOn.integrableOn_Icc
  unfold combLinkTest
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hvI.const_mul _)
  filter_upwards [comb_core_ae i] with x hx
  have hgap : (2/25:ℝ) ≤ z-x := by linarith only [hz.1,(comb_core_range hx).2]
  have hpos : 0 < z-x := by linarith only [hgap]
  have hq : |D.peakAt i x| ≤ P := by
    simpa only [CombDesign.peakAt, abs_of_nonneg (hp (x-coreStart i)).1] using
      (hp (x-coreStart i)).2
  rw [abs_div,abs_of_pos hpos,abs_mul]
  calc
    _ ≤ P*|v x|/(z-x) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq (abs_nonneg _)) hpos.le
    _ ≤ P*|v x|/(2/25) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hgap
    _ = _ := by dsimp [P]; ring

private theorem comb_core_mass (i : Fin 3) :
    (∫ _ : ℝ, (1:ℝ) ∂combCoreLaw i) = 1/10 := by
  rw [integral_const,smul_eq_mul,mul_one,combCoreLaw,measureReal_def,
    Measure.restrict_apply_univ, ← measureReal_def]
  unfold core
  rw [Real.volume_real_Icc_of_le (by linarith : coreStart i ≤ coreStart i+1/10)]
  ring

set_option maxHeartbeats 800000 in
/-- Equation (S10.8), in pointwise form over the ranges defining the
supremum. The second bound is the starting estimate on the fitting ball. -/
theorem comb_return_forcing_bound {D : CombDesign} (h : D.allowed)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let R := (n:ℝ)^(-1/3:ℝ)
      let b := B*R*(Real.log n)^(1/6:ℝ)
      ∀ j : ℕ, (∀ k < j, (D.n k : ℝ) ≤ (n:ℝ)^(6/1000:ℝ)) →
        let γ := fun i => (D.profileLink i).restrict (Icc (D.start j) (combReturnEnd D))
        ∀ (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ],
          μ.map visitPair = D.visitLaw → ∀ {row : Sample n}, RectangleCounts μ row →
          ∀ {F : ℝ → ℝ}, F ∈ fits row → weightedError (twoVisitDesign μ) F ≤ b →
            let e := fun x => F x-x
            let A := ∑ i : Fin 3, ∫ z, |e z| ∂γ i
            ∀ (i : Fin 3) {u y : ℝ},
              u ∈ Icc (78/100:ℝ) (869/1000) → y ∈ Icc (79/100:ℝ) (87/100) →
                |∫ x, e x*combReturnForcing D i u y x ∂combCoreLaw i| ≤
                  C*(A+R*(n:ℝ)^(-6/1000:ℝ)) ∧
                |∫ x, e x*combReturnForcing D i u y x ∂combCoreLaw i| ≤ C*b := by
  obtain ⟨M,N,hM,hN,hregular⟩ := comb_return_forcing_regular h
  choose P hP hpair using fun i : Fin 3 => comb_pairing_rate h i hB hM hN
  choose K hK hfitbound using fun i : Fin 3 => comb_fitting_integrals h i
  have hw : 0 < D.peakWidth := h.2.2.2.2.2.1
  let W := (25/2)*(2/D.peakWidth)*(5*M)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let C := W+(∑ i : Fin 3, P i)+M*(∑ i : Fin 3, K i)
  have hPsum : 0 ≤ ∑ i : Fin 3, P i := Finset.sum_nonneg fun k _ => hP k
  have hKsum : 0 ≤ ∑ i : Fin 3, K i := Finset.sum_nonneg fun k _ => hK k
  have hC : 0 ≤ C := add_nonneg (add_nonneg hW hPsum) (mul_nonneg hM hKsum)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_all.2 hpair,eventually_ge_atTop (2:ℕ)] with n hp hn
  intro R b j hj γ μ hprob hμ row hrect F hF hfit e A i u y hu hy
  let g := combReturnForcing D i u y
  let dg := combReturnForcingDerivative D i u y
  let removed := (Icc (D.start j) (combReturnEnd D))ᶜ
  let ε := (n:ℝ)^(-3/100:ℝ)
  let S := (n:ℝ)^(-1/1000:ℝ)
  obtain ⟨hg,hdg,hderiv,hgB,hdgB⟩ := hregular i hu hy
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn₁
  have hε : 0 < ε := Real.rpow_pos_of_pos hn₀ _
  have hS : 0 < S := Real.rpow_pos_of_pos hn₀ _
  have hS₁ : 1 ≤ S⁻¹ :=
    (one_le_inv₀ hS).2 (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num))
  have hS₂ : 1 ≤ S⁻¹^2 := one_le_pow₀ hS₁
  obtain ⟨v,hv,hEq,herr⟩ := hp i j hj (g := g) (dg := dg) hg hdg hderiv
    (fun x hx => (hgB x hx).trans (le_mul_of_one_le_right hM hS₁))
    (fun x hx => (hdgB x hx).trans (le_mul_of_one_le_right hN hS₂))
  have herror := herr μ hμ hrect hF hfit
  simp only [compl_compl] at herror
  have hvMass := comb_regularized_inverse_signed_mass h i removed hε hg hv hEq
  have hgMass : (∫ x, |g x| ∂combCoreLaw i) ≤ M/10 := by
    have H : (∫ x, |g x| ∂combCoreLaw i) ≤ ∫ _ : ℝ, M ∂combCoreLaw i :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const M)
        ((comb_core_ae i).mono hgB)
    refine H.trans_eq ?_
    calc
      _ = ∫ _ : ℝ, M*1 ∂combCoreLaw i := by simp
      _ = M/10 := by rw [integral_const_mul,comb_core_mass]; ring
  have hvB : (∫ x, |v x| ∂combCoreLaw i) ≤ 5*M :=
    hvMass.trans (by linarith only [hgMass])
  obtain ⟨heCore,heRet,heCoreB,_⟩ := hfitbound i μ hμ hF.1 hfit
    (Icc (D.start j) (combReturnEnd D))
  have hret₀ : ∀ᵐ z ∂γ i, z ∈ Icc (68/100:ℝ) (87/100) :=
    (comb_profile_ae h i).filter_mono (ae_mono Measure.restrict_le_self)
  have hret : |∫ z, e z*combLinkTest (combCoreLaw i) (D.peakAt i) v z ∂γ i| ≤
      W*(∫ z, |e z| ∂γ i) := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (heRet.const_mul W)
    filter_upwards [hret₀] with z hz
    have H := (comb_link_test_mass_bound h i hv hz).trans
      (mul_le_mul_of_nonneg_left hvB (by positivity : 0 ≤ (25/2)*(2/D.peakWidth)))
    rw [abs_mul,mul_comm W]
    exact mul_le_mul_of_nonneg_left H (abs_nonneg _)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  have hAi : (∫ z, |e z| ∂γ i) ≤ A :=
    Finset.single_le_sum (f := fun l => ∫ z, |e z| ∂γ l)
      (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ i)
  have hCi : P i ≤ C := (Finset.single_le_sum (fun k _ => hP k) (Finset.mem_univ i)).trans
    (by dsimp [C]; linarith only [hW,mul_nonneg hM hKsum])
  have hWC : W ≤ C := by dsimp [C]; linarith only [hPsum,mul_nonneg hM hKsum]
  have hd₀ : 0 ≤ R*(n:ℝ)^(-6/1000:ℝ) := by dsimp [R]; positivity
  have hb₀ : 0 ≤ b := by dsimp [b,R]; positivity
  constructor
  · calc
      _ ≤ |(∫ x, e x*g x ∂combCoreLaw i) -
             (∫ z, e z*combLinkTest (combCoreLaw i) (D.peakAt i) v z ∂γ i)| +
            |∫ z, e z*combLinkTest (combCoreLaw i) (D.peakAt i) v z ∂γ i| := by
                let X := ∫ x, e x*g x ∂combCoreLaw i
                let Y := ∫ z, e z*combLinkTest (combCoreLaw i) (D.peakAt i) v z ∂γ i
                change |X| ≤ |X-Y|+|Y|
                simpa only [sub_add_cancel] using abs_add_le (X-Y) Y
      _ ≤ P i*(R*(n:ℝ)^(-6/1000:ℝ))+W*A := add_le_add herror
        (hret.trans (mul_le_mul_of_nonneg_left hAi hW))
      _ ≤ _ := by
        rw [mul_add,add_comm (C*A)]
        exact add_le_add (mul_le_mul_of_nonneg_right hCi hd₀) (mul_le_mul_of_nonneg_right hWC hA)
  · have h0 : |∫ x, e x*g x ∂combCoreLaw i| ≤ M*(∫ x, |e x| ∂combCoreLaw i) := by
      refine abs_integral_le_integral_abs.trans ?_
      rw [← integral_const_mul]
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (heCore.const_mul M)
      filter_upwards [comb_core_ae i] with x hx
      rw [abs_mul,mul_comm M]
      exact mul_le_mul_of_nonneg_left (hgB x hx) (abs_nonneg _)
    calc
      _ ≤ M*(K i*b) := h0.trans (mul_le_mul_of_nonneg_left heCoreB hM)
      _ = (M*K i)*b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have H := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ => hK k) (Finset.mem_univ i)) hM
        dsimp [C]
        linarith only [H,hW,hPsum]) hb₀

#print axioms comb_return_forcing_bound

end

end GW.LEANFULLC
