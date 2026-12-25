import GW.LEANFULLC.CombSeparatedDerivative

/-! The derivative of the multiplication coefficient in (S10.4). -/

open MeasureTheory Set
open scoped Interval ContDiff

namespace GW.LEANFULLC

noncomputable section

open private separated_derivative hasDerivAt_of_smooth
  from GW.LEANFULLC.CombSeparatedDerivative
open private core_value_bound from GW.LEANFULLC.CombRegularizedBounds
open private link_row_split from GW.LEANFULLC.CombRowBounds

private theorem link_row_derivative (i : Fin 3) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100 : ℝ) (87/100))
    {p dp : ℝ → ℝ} {P : ℝ} (hpB : ∀ x ∈ core i, p x ∈ Icc 0 P)
    (hdp : ∀ x ∈ core i, HasDerivAt p (dp x) x) (hdc : ContinuousOn dp (core i)) :
    ∃ d : ℝ → ℝ, ContinuousOn d (core i) ∧ ∀ x ∈ core i,
      HasDerivWithinAt (combLinkRow p μ) (d x) (core i) x := by
  obtain ⟨hJ',hJd⟩ := separated_derivative i (integrable_const (1 : ℝ)) (hμ.mono fun _ hu => hu.1)
  let J := fun x => ∫ u, (1 : ℝ)/(u-x) ∂μ
  have hJ : ContinuousOn J (core i) := fun x hx => (hJd x hx).1.continuousAt.continuousWithinAt
  have hp : ContinuousOn p (core i) := fun x hx => (hdp x hx).continuousAt.continuousWithinAt
  have hn (x : ℝ) (hx : x ∈ core i) : x ≠ 0 := by linarith only [(comb_core_range hx).1]
  let G := fun x => μ.real univ * (p x/x) + p x * J x
  have hG (x : ℝ) (hx : x ∈ core i) : G x = combLinkRow p μ x := by
    rw [link_row_split hμ hpB hx]
    dsimp [G, J]
    rw [← integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun u => by ring
  refine ⟨_, (((continuousOn_const (c := μ.real univ)).mul (((hdc.mul continuousOn_id).sub hp).div
      (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hn x hx)))).add
      ((hdc.mul hJ).add (hp.mul hJ'))), ?_⟩
  intro x hx
  simpa only [mul_one,zero_mul,sub_zero,id_eq,Pi.add_apply,Pi.div_apply,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply] using
    ((((hdp x hx).div (hasDerivAt_id x) (hn x hx)).const_mul (μ.real univ)).add
    ((hdp x hx).mul (hJd x hx).1)).hasDerivWithinAt.congr_of_mem (fun y hy => (hG y hy).symm) hx

private theorem internal_row_derivative {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    let M := fun x => D.kappa * D.bumpAt i x *
      ((∫ y in core i ∩ Ioi x, D.bumpAt i y) / x +
        (∫ y in core i ∩ Iio x, D.bumpAt i y) / (1-x))
    ∃ d : ℝ → ℝ, ContinuousOn d (core i) ∧ ∀ x ∈ core i,
      HasDerivWithinAt M (d x) (core i) x := by
  intro M
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hb,_,_,_,_,_,_,_⟩ := h
  let b := D.bumpAt i
  have hbs : ContDiff ℝ ∞ b := hb.comp (contDiff_id.sub contDiff_const)
  have hbc := hbs.continuous
  let a := coreStart i
  let c := a+1/10
  let L := fun x => ∫ y in a..x, b y
  let R := fun x => ∫ y in x..c, b y
  have hL (x : ℝ) : HasDerivAt L (b x) x :=
    (hbc.integral_hasStrictDerivAt a x).hasDerivAt
  have hR (x : ℝ) : HasDerivAt R (-b x) x := by
    simpa only [R, intervalIntegral.integral_symm c] using (hbc.integral_hasStrictDerivAt c x).hasDerivAt.neg
  have hLc : Continuous L := continuous_iff_continuousAt.mpr fun x => (hL x).continuousAt
  have hRc : Continuous R := continuous_iff_continuousAt.mpr fun x => (hR x).continuousAt
  let J := fun x => R x / x + L x / (1-x)
  have h₀ (x : ℝ) (hx : x ∈ core i) : x ≠ 0 := by linarith only [(comb_core_range hx).1]
  have h₁ (x : ℝ) (hx : x ∈ core i) : 1-x ≠ 0 := by linarith only [(comb_core_range hx).2]
  have hJ (x : ℝ) (hx : x ∈ core i) :
      HasDerivAt J ((-b x * x - R x * 1)/x^2 +
        (b x * (1-x) - L x * (0-1))/(1-x)^2) x :=
    ((hR x).div (hasDerivAt_id x) (h₀ x hx)).add
      ((hL x).div ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) (h₁ x hx))
  have hJc : ContinuousOn J (core i) := fun x hx => (hJ x hx).continuousAt.continuousWithinAt
  have hsub : Continuous (fun x : ℝ => 1-x) := continuous_const.sub continuous_id
  have hJdc : ContinuousOn (fun x => (-b x * x - R x * 1)/x^2 +
        (b x * (1-x) - L x * (0-1))/(1-x)^2) (core i) :=
    (((hbc.neg.mul continuous_id).sub (hRc.mul (show Continuous (fun _ : ℝ => (1 : ℝ)) from continuous_const))).continuousOn.div
      (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (h₀ x hx))).add
      ((((hbc.mul hsub).sub (hLc.mul (show Continuous (fun _ : ℝ => (0-1 : ℝ)) from continuous_const))).continuousOn).div
        (hsub.continuousOn.pow 2) (fun x hx => pow_ne_zero 2 (h₁ x hx)))
  refine ⟨_, (((continuousOn_const (c := D.kappa)).mul ((hbs.continuous_deriv (by simp)).continuousOn)).mul hJc).add
    (((continuousOn_const (c := D.kappa)).mul hbc.continuousOn).mul hJdc), ?_⟩
  intro x hx
  apply (((hasDerivAt_of_smooth hbs x).const_mul D.kappa).mul
    (hJ x hx)).hasDerivWithinAt.congr_of_mem (fun y hy => ?_) hx
  have hyl : a ≤ y := hy.1
  have hyr : y ≤ c := hy.2
  have hsr : core i ∩ Ioi y = Ioc y c := by
    ext z
    change ((a ≤ z ∧ z ≤ c) ∧ y < z) ↔ y < z ∧ z ≤ c
    exact ⟨fun hz => ⟨hz.2,hz.1.2⟩,fun hz => ⟨⟨hyl.trans hz.1.le,hz.2⟩,hz.1⟩⟩
  have hsl : core i ∩ Iio y = Ico a y := by
    ext z
    change ((a ≤ z ∧ z ≤ c) ∧ z < y) ↔ a ≤ z ∧ z < y
    exact ⟨fun hz => ⟨hz.1.1,hz.2⟩,fun hz => ⟨⟨hz.1,hz.2.le.trans hyr⟩,hz.2⟩⟩
  dsimp [M,J,R,L,b]
  have hI : (∫ z in Ico a y, D.bumpAt i z) = ∫ z in Ioc a y, D.bumpAt i z := by
    rw [← integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc]
  rw [hsr,hsl,intervalIntegral.integral_of_le hyl,intervalIntegral.integral_of_le hyr,hI]

/-- The full diagonal in (S10.4) has a bounded continuous derivative
on the closed core, including the endpoint derivatives from within. -/
theorem comb_core_diagonal_derivative {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ d : ℝ → ℝ, ∃ C ≥ 0, ContinuousOn d (core i) ∧ ∀ x ∈ core i,
      HasDerivWithinAt (combCoreDiagonal D i) (d x) (core i) x ∧ |d x| ≤ C := by
  haveI := comb_profile_finite h i
  obtain ⟨dc,hcc,hdc⟩ := internal_row_derivative h i
  have hcopy := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_,hpB,_⟩ := hcopy
  have hps : ContDiff ℝ ∞ (D.peakAt i) := hp.comp (contDiff_id.sub contDiff_const)
  obtain ⟨dp,hpc,hdp⟩ := link_row_derivative i (comb_profile_ae h i)
    (p := D.peakAt i) (P := 2/D.peakWidth) (fun x _ => hpB (x-coreStart i))
    (fun x _ => hasDerivAt_of_smooth hps x) (hps.continuous_deriv (by simp)).continuousOn
  obtain ⟨dr,hrc,hdr⟩ := link_row_derivative i (comb_rectangle_ae i)
    (p := fun _ => 10) (dp := fun _ => 0) (P := 10)
    (by norm_num) (fun x _ => hasDerivAt_const x 10) continuousOn_const
  have hcont := (hcc.add hpc).add hrc
  obtain ⟨C,hC,hbound⟩ := core_value_bound i hcont
  exact ⟨_,C,hC,hcont,fun x hx => ⟨((hdc x hx).add (hdp x hx)).add (hdr x hx),hbound x hx⟩⟩

#print axioms comb_core_diagonal_derivative

end

end GW.LEANFULLC
