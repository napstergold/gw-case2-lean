import GW.LEANFULLC.CombInverseBounds

/-! The actual coefficients of the regularized operator in (S10.4). -/

open MeasureTheory Set Filter
open scoped Interval

namespace GW.LEANFULLC

noncomputable section

open private link_quotient_bounds link_row_split schur_integrand_bounds from GW.LEANFULLC.CombRowBounds

def combCoreWeight (D : CombDesign) (i : Fin 3) (x y : ℝ) : ℝ :=
  D.kappa * D.bumpAt i x * D.bumpAt i y

def combCoreMargin (D : CombDesign) (i : Fin 3) (removed : Set ℝ) (x : ℝ) : ℝ :=
  combCoreDiagonal D i x - ∫ y, combEliminatedKernel D i removed x y ∂combCoreLaw i

def combRegularizedKernel (D : CombDesign) (i : Fin 3) (removed : Set ℝ)
    (ε x y : ℝ) : ℝ :=
  combEliminatedKernel D i removed x y + combCoreWeight D i x y / (|x-y|+ε)

def combRegularizedApply (D : CombDesign) (i : Fin 3) (removed : Set ℝ)
    (ε : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  combCoreMargin D i removed x * v x +
    ∫ y, combRegularizedKernel D i removed ε x y * (v x - v y) ∂combCoreLaw i

private theorem schur_measurable (i : Fin 3) {p : ℝ → ℝ} (hp : Measurable p)
    (μ : Measure ℝ) [SFinite μ] :
    Measurable (fun z : ℝ × ℝ => combSchurKernel i p μ z.1 z.2) := by
  have hf : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      (p z.1.1/(z.2-z.1.1)) * (p z.1.2/(z.2-z.1.2)) / combLinkDiagonal i p z.2) :=
    (((hp.comp measurable_fst.fst).div (measurable_snd.sub measurable_fst.fst)).mul
      ((hp.comp measurable_fst.snd).div (measurable_snd.sub measurable_fst.snd))).div
        ((comb_link_diagonal_measurable i hp).comp measurable_snd)
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

private theorem actual_schur_measurable {D : CombDesign} (h : D.allowed) (i : Fin 3)
    (removed : Set ℝ) :
    Measurable (fun z : ℝ × ℝ => combEliminatedKernel D i removed z.1 z.2) := by
  haveI := comb_profile_finite h i
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hq,_,_,_⟩ := h
  have hp : Measurable (D.peakAt i) := hq.continuous.measurable.comp (measurable_id.sub measurable_const)
  exact (schur_measurable i hp _).add (schur_measurable i measurable_const _)

private theorem schur_upper {i : Fin 3} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100:ℝ) (87/100))
    {p : ℝ → ℝ} {P x y : ℝ} (hp : ∀ x ∈ core i, p x ∈ Icc 0 P)
    (hx : x ∈ core i) (hy : y ∈ core i) :
    combSchurKernel i p μ x y ≤ (P/(2/25))^2 * μ.real univ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hμ] with u hu
  have hb := schur_integrand_bounds hp hx hy hu
  exact (Real.norm_of_nonneg hb.1).trans_le hb.2

private theorem actual_schur_upper {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ K₀ : ℝ, ∀ (removed : Set ℝ) (x y : ℝ), x ∈ core i → y ∈ core i →
      combEliminatedKernel D i removed x y ≤ K₀ := by
  haveI := comb_profile_finite h i
  have hcopy := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hq,_⟩ := hcopy
  refine ⟨((2/D.peakWidth)/(2/25))^2 * (D.profileLink i).real univ +
    (10/(2/25))^2 * (combRectangleLink i).real univ,?_⟩
  intro removed x y hx hy
  have hμ := (comb_profile_ae h i).filter_mono (ae_mono (Measure.restrict_le_self (s := removed)))
  have hmass : ((D.profileLink i).restrict removed).real univ ≤ (D.profileLink i).real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
  unfold combEliminatedKernel
  exact add_le_add ((schur_upper hμ (fun z _ => hq (z-coreStart i)) hx hy).trans
    (mul_le_mul_of_nonneg_left hmass (sq_nonneg _)))
    (schur_upper (comb_rectangle_ae i) (P := 10) (by norm_num) hx hy)

private theorem comb_link_row_continuous {i : Fin 3} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100:ℝ) (87/100)) {p : ℝ → ℝ} {P : ℝ}
    (hpc : ContinuousOn p (core i)) (hp : ∀ x ∈ core i, p x ∈ Icc 0 P) :
    ContinuousOn (combLinkRow p μ) (core i) := by
  have hx₀ (x : ℝ) (hx : x ∈ core i) : 0 < x :=
    lt_of_lt_of_le (by norm_num) (comb_core_range hx).1
  have hrow : ContinuousOn (fun x => ∫ u, p x/(u-x) ∂μ) (core i) := by
    intro x hx
    have hnear : ∀ᶠ z in nhdsWithin x (core i), z ∈ core i := self_mem_nhdsWithin
    apply continuousWithinAt_of_dominated (bound := fun _ => P/(2/25))
    · exact Eventually.of_forall fun _ =>
        (measurable_const.div (measurable_id.sub measurable_const)).aestronglyMeasurable
    · exact hnear.mono fun z hz => hμ.mono fun u hu =>
        let hb := link_quotient_bounds hp hz hu
        (Real.norm_of_nonneg hb.1).trans_le hb.2
    · exact integrable_const _
    · filter_upwards [hμ] with u hu
      exact (hpc.div (continuous_const.sub continuous_id).continuousOn
        (fun z hz => (show 0 < u-z by linarith only [hu.1,(comb_core_range hz).2]).ne')) x hx
  apply ((continuousOn_const.mul (hpc.div continuousOn_id (fun x hx => (hx₀ x hx).ne'))).add hrow).congr
  exact fun x hx => link_row_split hμ hp hx

private theorem internal_diagonal_continuous {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ContinuousOn (fun x => D.kappa * D.bumpAt i x *
      ((∫ y in core i ∩ Ioi x, D.bumpAt i y) / x +
        (∫ y in core i ∩ Iio x, D.bumpAt i y) / (1-x))) (core i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hb,_,_,_,_,_,_,_⟩ := h
  have hb' : Continuous (D.bumpAt i) := hb.continuous.comp (continuous_id.sub continuous_const)
  let a := coreStart i
  let b := a+1/10
  have hab : a ≤ b := by dsimp [b]; linarith
  change ContinuousOn _ (Icc a b)
  have hi : IntegrableOn (D.bumpAt i) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hb'.continuousOn.integrableOn_Icc
  have hright : ContinuousOn (fun x => ∫ y in core i ∩ Ioi x, D.bumpAt i y) (Icc a b) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left hi
    rw [uIcc_of_le hab] at hc
    apply hc.congr
    intro x hx
    have hs : core i ∩ Ioi x = Ioc x b := by
      ext y
      change ((a ≤ y ∧ y ≤ b) ∧ x < y) ↔ x < y ∧ y ≤ b
      exact ⟨fun hy => ⟨hy.2,hy.1.2⟩,fun hy => ⟨⟨hx.1.trans hy.1.le,hy.2⟩,hy.1⟩⟩
    change (∫ y in core i ∩ Ioi x, D.bumpAt i y) = ∫ y in x..b, D.bumpAt i y
    rw [hs,intervalIntegral.integral_of_le hx.2]
  have hleft : ContinuousOn (fun x => ∫ y in core i ∩ Iio x, D.bumpAt i y) (Icc a b) := by
    have hc := intervalIntegral.continuousOn_primitive_interval hi
    rw [uIcc_of_le hab] at hc
    apply hc.congr
    intro x hx
    have hs : core i ∩ Iio x = Ico a x := by
      ext y
      change ((a ≤ y ∧ y ≤ b) ∧ y < x) ↔ a ≤ y ∧ y < x
      exact ⟨fun hy => ⟨hy.1.1,hy.2⟩,fun hy => ⟨⟨hy.1,hy.2.le.trans hx.2⟩,hy.2⟩⟩
    change (∫ y in core i ∩ Iio x, D.bumpAt i y) = ∫ y in a..x, D.bumpAt i y
    rw [hs,intervalIntegral.integral_of_le hx.1,← integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ico]
  refine (continuousOn_const.mul hb'.continuousOn).mul
    ((hright.div continuousOn_id ?_).add
      (hleft.div (continuous_const.sub continuous_id).continuousOn ?_))
  · exact fun x hx => (show 0 < x by linarith only [(comb_core_range (i := i) hx).1]).ne'
  · exact fun x hx => (show 0 < 1-x by linarith only [(comb_core_range (i := i) hx).2]).ne'

theorem comb_core_diagonal_continuous {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ContinuousOn (combCoreDiagonal D i) (core i) := by
  haveI := comb_profile_finite h i
  have hcopy := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hq,_,hqB,_⟩ := hcopy
  have hp : Continuous (D.peakAt i) := hq.continuous.comp (continuous_id.sub continuous_const)
  exact ((internal_diagonal_continuous h i).add
    (comb_link_row_continuous (comb_profile_ae h i) hp.continuousOn
      (fun z _ => hqB (z-coreStart i)))).add
    (comb_link_row_continuous (comb_rectangle_ae i) continuousOn_const (P := 10) (by norm_num))

theorem comb_core_margin_continuous {D : CombDesign} (h : D.allowed) (i : Fin 3)
    (removed : Set ℝ) : ContinuousOn (combCoreMargin D i removed) (core i) := by
  apply (comb_core_diagonal_continuous h i).sub
  obtain ⟨K₀,hK₀⟩ := actual_schur_upper h i
  intro x hx
  have hnear : ∀ᶠ z in nhdsWithin x (core i), z ∈ core i := self_mem_nhdsWithin
  apply continuousWithinAt_of_dominated (bound := fun _ => K₀)
  · exact Eventually.of_forall fun z => ((actual_schur_measurable h i removed).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact hnear.mono fun z hz => (comb_core_ae i).mono fun y hy =>
      (Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/105).trans
        (comb_actual_core_kernel_floor h i removed hz hy))).trans_le
          (hK₀ removed z y hz hy)
  · exact integrable_const _
  · exact (comb_core_ae i).mono fun y hy => comb_actual_kernel_continuous h i removed hy x hx

/-- The upper bound for the multiplication coefficient is independent
of the eliminated set and the regularization. -/
theorem comb_core_margin_bounds {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ R : ℝ, ∀ removed (x : ℝ), x ∈ core i →
      combCoreMargin D i removed x ∈ Icc (1/50:ℝ) R := by
  have hn : (core i).Nonempty := nonempty_Icc.mpr (by linarith)
  obtain ⟨p,_,hmax⟩ := isCompact_Icc.exists_isMaxOn hn (comb_core_diagonal_continuous h i)
  refine ⟨combCoreDiagonal D i p,fun removed x hx => ⟨comb_actual_core_row_margin h i removed hx,?_⟩⟩
  have hrow : 0 ≤ ∫ y, combEliminatedKernel D i removed x y ∂combCoreLaw i :=
    integral_nonneg_of_ae ((comb_core_ae i).mono fun y hy =>
      (by norm_num : (0:ℝ) ≤ 1/105).trans (comb_actual_core_kernel_floor h i removed hx hy))
  exact (sub_le_self _ hrow).trans (hmax hx)

private theorem comb_weight_continuous {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    Continuous (fun z : ℝ × ℝ => combCoreWeight D i z.1 z.2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hb,_,_,_,_,_,_,_⟩ := h
  have cb : Continuous (D.bumpAt i) := hb.continuous.comp (continuous_id.sub continuous_const)
  exact (continuous_const.mul (cb.comp continuous_fst)).mul (cb.comp continuous_snd)

private theorem comb_weight_bounds {D : CombDesign} (h : D.allowed) (i : Fin 3) (x y : ℝ) :
    combCoreWeight D i x y ∈ Icc 0 D.kappa := by
  have hk := (comb_kappa_pos h).le
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_,_,_,_,_⟩ := h
  have hL := hb (x-coreStart i)
  have hR := hb (y-coreStart i)
  exact ⟨mul_nonneg (mul_nonneg hk hL.1) hR.1,
    (mul_le_of_le_one_right (mul_nonneg hk hL.1) hR.2).trans (mul_le_of_le_one_right hk hL.2)⟩

theorem comb_regularized_kernel_measurable {D : CombDesign} (h : D.allowed)
    (i : Fin 3) (removed : Set ℝ) (ε : ℝ) :
    Measurable (fun z : ℝ × ℝ => combRegularizedKernel D i removed ε z.1 z.2) :=
  (actual_schur_measurable h i removed).add ((comb_weight_continuous h i).measurable.div
    ((measurable_fst.sub measurable_snd).abs.add measurable_const))

theorem comb_regularized_kernel_continuous {D : CombDesign} (h : D.allowed)
    (i : Fin 3) (removed : Set ℝ) {ε y : ℝ} (hε : 0 < ε) (hy : y ∈ core i) :
    ContinuousOn (fun x => combRegularizedKernel D i removed ε x y) (core i) :=
  (comb_actual_kernel_continuous h i removed hy).add
    (((comb_weight_continuous h i).comp (continuous_id.prodMk continuous_const)).div
      ((continuous_id.sub continuous_const).abs.add continuous_const)
      (fun _ => (add_pos_of_nonneg_of_pos (abs_nonneg _) hε).ne')).continuousOn

theorem comb_regularized_kernel_bounds {D : CombDesign} (h : D.allowed)
    (i : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ removed (x y : ℝ), x ∈ core i → y ∈ core i →
      combRegularizedKernel D i removed ε x y ∈ Icc (1/105:ℝ) M := by
  obtain ⟨K₀,hK₀⟩ := actual_schur_upper h i
  refine ⟨K₀ + D.kappa/ε,fun removed x y hx hy => ?_⟩
  have hw := comb_weight_bounds h i x y
  have hd : 0 < |x-y|+ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  exact ⟨(comb_actual_core_kernel_floor h i removed hx hy).trans
    (le_add_of_nonneg_right (div_nonneg hw.1 hd.le)),
    add_le_add (hK₀ removed x y hx hy)
      ((div_le_div_of_nonneg_right hw.2 hd.le).trans
        (div_le_div_of_nonneg_left (comb_kappa_pos h).le hε
          (le_add_of_nonneg_left (abs_nonneg _))))⟩

theorem comb_regularized_kernel_symmetric (D : CombDesign) (i : Fin 3)
    (removed : Set ℝ) (ε x y : ℝ) :
    combRegularizedKernel D i removed ε x y = combRegularizedKernel D i removed ε y x := by
  unfold combRegularizedKernel combEliminatedKernel combCoreWeight
  rw [comb_schur_symmetric i _ _ x y,comb_schur_symmetric i _ _ x y,abs_sub_comm x y]
  congr 2
  ring

end

end GW.LEANFULLC
