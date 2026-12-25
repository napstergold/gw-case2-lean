import GW.LEANFULLC.CombLinkIntegrals

/-! The fixed rectangle supplies both positive constants used in (S10.6).
The eliminated profile law may be restricted to any measurable set. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

def combSchurKernel (i : Fin 3) (p : ℝ → ℝ) (removed : Measure ℝ) (x y : ℝ) : ℝ :=
  ∫ u, (p x/(u-x)) * (p y/(u-y)) / combLinkDiagonal i p u ∂removed

def combLinkRow (p : ℝ → ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ u, p x * (1/x + 1/(u-x)) ∂μ

def combEliminatedKernel (D : CombDesign) (i : Fin 3) (removed : Set ℝ) (x y : ℝ) : ℝ :=
  combSchurKernel i (D.peakAt i) ((D.profileLink i).restrict removed) x y +
    combSchurKernel i (fun _ => 10) (combRectangleLink i) x y

def combCoreDiagonal (D : CombDesign) (i : Fin 3) (x : ℝ) : ℝ :=
  D.kappa * D.bumpAt i x * ((∫ y in core i ∩ Ioi x, D.bumpAt i y) / x +
      (∫ y in core i ∩ Iio x, D.bumpAt i y) / (1-x)) +
    combLinkRow (D.peakAt i) (D.profileLink i) x +
    combLinkRow (fun _ => 10) (combRectangleLink i) x

private theorem link_gap {i : Fin 3} {x u : ℝ} (hx : x ∈ core i)
    (hu : u ∈ Icc (68/100:ℝ) (87/100)) :
    (2/25:ℝ) ≤ u-x ∧ u-x ≤ 1 := by
  obtain ⟨hx₀,hx₁⟩ := comb_core_range hx
  exact ⟨by linarith only [hx₁,hu.1],by linarith only [hx₀,hu.2]⟩

private theorem link_quotient_bounds {i : Fin 3} {p : ℝ → ℝ} {P x u : ℝ}
    (hp : ∀ x ∈ core i, p x ∈ Icc 0 P) (hx : x ∈ core i)
    (hu : u ∈ Icc (68/100:ℝ) (87/100)) :
    p x/(u-x) ∈ Icc 0 (P/(2/25)) := by
  have hgap := (link_gap hx hu).1
  have hpos : 0 < u-x := lt_of_lt_of_le (by norm_num) hgap
  exact ⟨div_nonneg (hp x hx).1 hpos.le,
    (div_le_div_of_nonneg_right (hp x hx).2 hpos.le).trans
      (div_le_div_of_nonneg_left ((hp x hx).1.trans (hp x hx).2) (by norm_num) hgap)⟩

private theorem link_diagonal_ge_one (i : Fin 3) {p : ℝ → ℝ}
    (hp : ∀ x ∈ core i, 0 ≤ p x) {u : ℝ} (hu : u ∈ Icc (68/100:ℝ) (87/100)) :
    1 ≤ combLinkDiagonal i p u := by
  have hright : 1 ≤ (1-u)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by linarith only [hu.2])]
    linarith only [hu.1]
  apply hright.trans (le_add_of_nonneg_right _)
  exact integral_nonneg_of_ae ((comb_core_ae i).mono fun x hx =>
    div_nonneg (by simpa using hp x hx) (by linarith only [(link_gap hx hu).1]))

private theorem schur_integrand_bounds {i : Fin 3} {p : ℝ → ℝ} {P x y u : ℝ}
    (hp : ∀ x ∈ core i, p x ∈ Icc 0 P) (hx : x ∈ core i) (hy : y ∈ core i)
    (hu : u ∈ Icc (68/100:ℝ) (87/100)) :
    (p x/(u-x)) * (p y/(u-y)) / combLinkDiagonal i p u ∈ Icc 0 ((P/(2/25))^2) := by
  have hx' := link_quotient_bounds hp hx hu
  have hy' := link_quotient_bounds hp hy hu
  have hH := link_diagonal_ge_one i (fun z hz => (hp z hz).1) hu
  have hxy := mul_nonneg hx'.1 hy'.1
  refine ⟨div_nonneg hxy (by linarith),?_⟩
  calc
    _ ≤ (p x/(u-x)) * (p y/(u-y)) / 1 :=
      div_le_div_of_nonneg_left hxy (by norm_num) hH
    _ ≤ (P/(2/25))^2 := by
      rw [div_one,pow_two]
      exact mul_le_mul hx'.2 hy'.2 hy'.1 (hx'.1.trans hx'.2)

private theorem schur_integrand_measurable (i : Fin 3) {p : ℝ → ℝ} (hp : Measurable p) (x : ℝ) :
    Measurable (fun z : ℝ × ℝ =>
      (p x/(z.2-x)) * (p z.1/(z.2-z.1)) / combLinkDiagonal i p z.2) :=
  (((measurable_const.div (measurable_snd.sub measurable_const)).mul
    ((hp.comp measurable_fst).div (measurable_snd.sub measurable_fst))).div
      ((comb_link_diagonal_measurable i hp).comp measurable_snd))

theorem comb_schur_slice_integrable (i : Fin 3) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100:ℝ) (87/100))
    {p : ℝ → ℝ} {P x y : ℝ} (hpm : Measurable p) (hp : ∀ x ∈ core i, p x ∈ Icc 0 P)
    (hx : x ∈ core i) (hy : y ∈ core i) :
    Integrable (fun u => (p x/(u-x)) * (p y/(u-y)) / combLinkDiagonal i p u) μ := by
  refine (integrable_const ((P/(2/25))^2)).mono'
    (((schur_integrand_measurable i hpm x).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
  filter_upwards [hμ] with u hu
  have hr := schur_integrand_bounds hp hx hy hu
  rw [Real.norm_of_nonneg hr.1]
  exact hr.2

/-- The separated kernel is symmetric and its row coefficient is
continuous even when the eliminated second-visit law has discontinuities. -/
theorem comb_schur_symmetric (i : Fin 3) (p : ℝ → ℝ) (μ : Measure ℝ) (x y : ℝ) :
    combSchurKernel i p μ x y = combSchurKernel i p μ y x := by
  unfold combSchurKernel
  apply integral_congr_ae
  filter_upwards with u
  rw [mul_comm (p x/(u-x))]

theorem comb_schur_continuous_left (i : Fin 3) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100:ℝ) (87/100))
    {p : ℝ → ℝ} {P y : ℝ} (hpm : Measurable p) (hpc : ContinuousOn p (core i))
    (hp : ∀ x ∈ core i, p x ∈ Icc 0 P) (hy : y ∈ core i) :
    ContinuousOn (fun x => combSchurKernel i p μ x y) (core i) := by
  intro x hx
  unfold combSchurKernel
  have hnear : ∀ᶠ z in nhdsWithin x (core i), z ∈ core i := self_mem_nhdsWithin
  apply continuousWithinAt_of_dominated (bound := fun _ => (P/(2/25))^2)
  · exact hnear.mono fun z hz => (comb_schur_slice_integrable i hμ hpm hp hz hy).aestronglyMeasurable
  · exact hnear.mono fun z hz => hμ.mono fun u hu =>
      let hb := schur_integrand_bounds hp hz hy hu
      (Real.norm_of_nonneg hb.1).trans_le hb.2
  · exact integrable_const _
  · filter_upwards [hμ] with u hu
    have hn (z : ℝ) (hz : z ∈ core i) : u-z ≠ 0 :=
      (show 0 < u-z by linarith only [(link_gap hz hu).1]).ne'
    exact (((hpc.div (continuous_const.sub continuous_id).continuousOn hn) x hx).mul_const _).div_const _

theorem comb_actual_kernel_continuous {D : CombDesign} (h : D.allowed) (i : Fin 3)
    (removed : Set ℝ) {y : ℝ} (hy : y ∈ core i) :
    ContinuousOn (fun x => combEliminatedKernel D i removed x y) (core i) := by
  haveI := comb_profile_finite h i
  have hcopy := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hpc,_,hp,_⟩ := hcopy
  have hpCont : Continuous (D.peakAt i) := hpc.continuous.comp (continuous_id.sub continuous_const)
  exact (comb_schur_continuous_left i ((comb_profile_ae h i).filter_mono
      (ae_mono (Measure.restrict_le_self (s := removed)))) hpCont.measurable hpCont.continuousOn
      (P := 2/D.peakWidth) (fun x _ => hp (x-coreStart i)) hy).add
    (comb_schur_continuous_left i (comb_rectangle_ae i) measurable_const continuousOn_const
      (P := 10) (by norm_num) hy)

/-- Fubini identifies the eliminated row with the remaining fraction
of the middle-mark coefficient. -/
theorem comb_schur_row (i : Fin 3) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100:ℝ) (87/100))
    {p : ℝ → ℝ} {P x : ℝ} (hpm : Measurable p) (hp : ∀ x ∈ core i, p x ∈ Icc 0 P)
    (hx : x ∈ core i) :
    Integrable (combSchurKernel i p μ x) (combCoreLaw i) ∧
    (∫ y, combSchurKernel i p μ x y ∂combCoreLaw i) =
      ∫ u, (p x/(u-x)) * (combLinkTest (combCoreLaw i) p 1 u / combLinkDiagonal i p u) ∂μ := by
  have hF : Integrable (fun z : ℝ × ℝ =>
      (p x/(z.2-x)) * (p z.1/(z.2-z.1)) / combLinkDiagonal i p z.2) ((combCoreLaw i).prod μ) := by
    refine (integrable_const ((P/(2/25))^2)).mono'
      (schur_integrand_measurable i hpm x).aestronglyMeasurable ?_
    have hA : ∀ᵐ z ∂(combCoreLaw i).prod μ, z ∈ core i ×ˢ Icc (68/100:ℝ) (87/100) :=
      (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
        ((comb_core_ae i).mono fun _ hy => hμ.mono fun _ hu => ⟨hy,hu⟩)
    filter_upwards [hA] with z hz
    have hr := schur_integrand_bounds hp hx hz.1 hz.2
    exact (Real.norm_of_nonneg hr.1).trans_le hr.2
  refine ⟨hF.integral_prod_left,?_⟩
  unfold combSchurKernel
  rw [integral_integral_swap hF]
  apply integral_congr_ae
  filter_upwards with u
  simp only [combLinkTest, Pi.one_apply, mul_one, integral_div, integral_const_mul]
  ring

private theorem link_middle_integrable {i : Fin 3} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100:ℝ) (87/100))
    {p : ℝ → ℝ} {P x : ℝ} (hp : ∀ x ∈ core i, p x ∈ Icc 0 P) (hx : x ∈ core i) :
    Integrable (fun u : ℝ => p x/(u-x)) μ := by
  refine (integrable_const (P/(2/25))).mono'
    (measurable_const.div (measurable_id.sub measurable_const)).aestronglyMeasurable ?_
  filter_upwards [hμ] with u hu
  have hh := link_quotient_bounds hp hx hu
  exact (Real.norm_of_nonneg hh.1).trans_le hh.2

private theorem link_row_split {i : Fin 3} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100:ℝ) (87/100))
    {p : ℝ → ℝ} {P x : ℝ} (hp : ∀ x ∈ core i, p x ∈ Icc 0 P) (hx : x ∈ core i) :
    combLinkRow p μ x = μ.real univ * (p x/x) + ∫ u, p x/(u-x) ∂μ := by
  unfold combLinkRow
  simp_rw [mul_add,mul_one_div]
  rw [integral_add (integrable_const _) (link_middle_integrable hμ hp hx),integral_const,smul_eq_mul]

private theorem schur_row_le (i : Fin 3) {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≤ ν)
    (hν : ∀ᵐ u ∂ν, u ∈ Icc (68/100:ℝ) (87/100))
    {p : ℝ → ℝ} {P x : ℝ} (hpm : Measurable p) (hp : ∀ x ∈ core i, p x ∈ Icc 0 P)
    (hx : x ∈ core i) :
    (∫ y, combSchurKernel i p μ x y ∂combCoreLaw i) ≤ ∫ u, p x/(u-x) ∂ν := by
  have hμ := hν.filter_mono (ae_mono hμν)
  rw [(comb_schur_row i hμ hpm hp hx).2]
  have hInt := link_middle_integrable hν hp hx
  have hmono := integral_mono_measure hμν
    (hν.mono fun u hu => (link_quotient_bounds hp hx hu).1) hInt
  refine le_trans (integral_mono_of_nonneg ?_ (hInt.mono_measure hμν) ?_) hmono
  · filter_upwards [hμ] with u hu
    have hψ : 0 ≤ combLinkTest (combCoreLaw i) p 1 u :=
      integral_nonneg_of_ae ((comb_core_ae i).mono fun y hy => by
        simpa using (link_quotient_bounds hp hy hu).1)
    exact mul_nonneg (link_quotient_bounds hp hx hu).1
      (div_nonneg hψ (comb_link_diagonal_pos i (fun y hy => (hp y hy).1) hu).le)
  · filter_upwards [hμ] with u hu
    apply mul_le_of_le_one_right (link_quotient_bounds hp hx hu).1
    apply (div_le_one (comb_link_diagonal_pos i (fun y hy => (hp y hy).1) hu)).2
    exact le_add_of_nonneg_left (inv_nonneg.mpr (by linarith only [hu.2]))

theorem comb_rectangle_link_mass (i : Fin 3) :
    (combRectangleLink i).real univ = 1/500 := by
  unfold combRectangleLink
  rw [measureReal_def,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,ENNReal.toReal_mul,
    ← measureReal_def]
  have hlen : (70:ℝ)/100+(i:ℕ)/50 - (68/100+(i:ℕ)/50) = 1/50 := by ring
  unfold returnBand
  rw [Real.volume_real_Icc_of_le (by linarith : (68:ℝ)/100+(i:ℕ)/50 ≤ 70/100+(i:ℕ)/50),hlen]
  norm_num

private theorem rectangle_diagonal_upper (i : Fin 3) {u : ℝ}
    (hu : u ∈ Icc (68/100:ℝ) (87/100)) :
    combLinkDiagonal i (fun _ => 10) u ≤ 21 := by
  have hcore : (combCoreLaw i).real univ = 1/10 := by
    rw [combCoreLaw,measureReal_def,Measure.restrict_apply_univ,← measureReal_def]
    unfold core
    rw [Real.volume_real_Icc_of_le (by linarith : coreStart i ≤ coreStart i+1/10)]
    ring
  have hor : (1-u)⁻¹ ≤ (100/13:ℝ) := by
    rw [← one_div, show (100/13:ℝ) = 1/(13/100) by norm_num]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hu.2])
  have hψ : combLinkTest (combCoreLaw i) (fun _ => 10) 1 u ≤ 125*(combCoreLaw i).real univ := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [comb_core_ae i] with x hx
    have hq := link_quotient_bounds (p := fun _ => 10) (P := 10) (by norm_num) hx hu
    change ‖10 * 1 / (u-x)‖ ≤ 125
    rw [mul_one,Real.norm_of_nonneg hq.1]
    exact hq.2.trans_eq (by norm_num)
  rw [hcore] at hψ
  unfold combLinkDiagonal
  linarith only [hψ,hor]

/-- The rectangle itself gives a positive lower bound for the full
eliminated kernel, including at the endpoints of the core. -/
theorem comb_actual_core_kernel_floor {D : CombDesign} (h : D.allowed)
    (i : Fin 3) (removed : Set ℝ) {x y : ℝ} (hx : x ∈ core i) (hy : y ∈ core i) :
    (1/105:ℝ) ≤ combEliminatedKernel D i removed x y := by
  haveI := comb_profile_finite h i
  have h10 : ∀ z ∈ core i, (10:ℝ) ∈ Icc 0 10 := by norm_num
  have hrect := comb_rectangle_ae i
  have hconst : ∀ᵐ u ∂combRectangleLink i,
      (100/21:ℝ) ≤ (10/(u-x))*(10/(u-y))/combLinkDiagonal i (fun _ => 10) u := by
    filter_upwards [hrect] with u hu
    have hg (z : ℝ) (hz : z ∈ core i) : (10:ℝ) ≤ 10/(u-z) :=
      (le_div_iff₀ (by linarith only [(link_gap hz hu).1])).2
        (by linarith only [(link_gap hz hu).2])
    apply (le_div_iff₀ (comb_link_diagonal_pos i (fun _ _ => by norm_num) hu)).2
    calc
      _ ≤ (100/21:ℝ)*21 :=
        mul_le_mul_of_nonneg_left (rectangle_diagonal_upper i hu) (by norm_num)
      _ = 10*10 := by norm_num
      _ ≤ _ := mul_le_mul (hg x hx) (hg y hy) (by norm_num) (by linarith only [hg x hx])
  have hlower := integral_mono_ae (integrable_const (100/21:ℝ))
    (comb_schur_slice_integrable i hrect measurable_const h10 hx hy) hconst
  rw [integral_const,smul_eq_mul,comb_rectangle_link_mass] at hlower
  have hn : 0 ≤ combSchurKernel i (D.peakAt i) ((D.profileLink i).restrict removed) x y := by
    unfold combSchurKernel
    apply integral_nonneg_of_ae
    filter_upwards [(comb_profile_ae h i).filter_mono (ae_mono
      (Measure.restrict_le_self (s := removed)))] with u hu
    have hp' (z : ℝ) (_ : z ∈ core i) : D.peakAt i z ∈ Icc 0 (2/D.peakWidth) :=
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (z-coreStart i)
    exact (schur_integrand_bounds hp' hx hy hu).1
  unfold combEliminatedKernel
  exact (by norm_num : (1/105:ℝ) = 1/500*(100/21)).le.trans
    (hlower.trans (le_add_of_nonneg_left hn))

/-- Subtracting the row of the eliminated kernel leaves at least the
fixed rectangle's first-mark coefficient, uniformly across the core. -/
theorem comb_actual_core_row_margin {D : CombDesign} (h : D.allowed)
    (i : Fin 3) (removed : Set ℝ) {x : ℝ} (hx : x ∈ core i) :
    (1/50 : ℝ) ≤ combCoreDiagonal D i x -
      ∫ y, combEliminatedKernel D i removed x y ∂combCoreLaw i := by
  haveI := comb_profile_finite h i
  have hcopy := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_,hpm,_,hp,_⟩ := hcopy
  have hm : Measurable (D.peakAt i) :=
    hpm.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hp' : ∀ y ∈ core i, D.peakAt i y ∈ Icc 0 (2/D.peakWidth) :=
    fun y _ => hp (y-coreStart i)
  have h10 : ∀ y ∈ core i, (10:ℝ) ∈ Icc 0 10 := by norm_num
  have ha := comb_profile_ae h i
  have hr := comb_rectangle_ae i
  have h₁ := schur_row_le i (Measure.restrict_le_self (s := removed)) ha hm hp' hx
  have h₂ := schur_row_le i le_rfl hr measurable_const h10 hx
  have hint₁ := (comb_schur_row i (ha.filter_mono (ae_mono (Measure.restrict_le_self (s := removed))))
    hm hp' hx).1
  have hint₂ := (comb_schur_row i hr measurable_const h10 hx).1
  have hx₀ : 0 < x := lt_of_lt_of_le (by norm_num) (comb_core_range hx).1
  have hx₁ : x ≤ 1 := (comb_core_range hx).2.trans (by norm_num)
  have hnon : 0 ≤ D.kappa * D.bumpAt i x * ((∫ y in core i ∩ Ioi x, D.bumpAt i y) / x +
      (∫ y in core i ∩ Iio x, D.bumpAt i y) / (1-x)) := by
    have hf (y : ℝ) : 0 ≤ D.bumpAt i y := (hb (y-coreStart i)).1
    exact mul_nonneg (mul_nonneg (comb_kappa_pos h).le (hf x))
      (add_nonneg (div_nonneg (integral_nonneg hf) hx₀.le)
        (div_nonneg (integral_nonneg hf) (sub_nonneg.mpr hx₁)))
  have hprofile : 0 ≤ (D.profileLink i).real univ * (D.peakAt i x/x) :=
    mul_nonneg ENNReal.toReal_nonneg (div_nonneg (hp' x hx).1 hx₀.le)
  have hrect : (1/50 : ℝ) ≤ (1/500 : ℝ) * (10/x) := by
    rw [← mul_div_assoc,le_div_iff₀ hx₀]
    linarith only [hx₁]
  unfold combCoreDiagonal combEliminatedKernel
  rw [integral_add hint₁ hint₂, link_row_split ha hp' hx,
    link_row_split hr h10 hx, comb_rectangle_link_mass]
  linarith only [h₁,h₂,hprofile,hrect,hnon]

#print axioms comb_schur_row
#print axioms comb_actual_kernel_continuous
#print axioms comb_actual_core_kernel_floor
#print axioms comb_actual_core_row_margin

end

end GW.LEANFULLC
