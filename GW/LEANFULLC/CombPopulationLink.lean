import GW.LEANFULLC.CombPairing
import GW.LEANFULLC.CombRowBounds

/-! Integrate the population score over a separated visit law in S10.2. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

open private schur_integrand_bounds schur_integrand_measurable from GW.LEANFULLC.CombRowBounds

def combVisitScore (e φ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  combLinearLinkScore z.1 z.2 (e z.1) (e z.2) (φ z.1) (φ z.2)

private theorem comb_visit_score_measurable {e φ : ℝ → ℝ}
    (he : Measurable e) (hφ : Measurable φ) : Measurable (combVisitScore e φ) := by
  unfold combVisitScore combLinearLinkScore
  fun_prop

private theorem separated_ae (i : Fin 3) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100 : ℝ) (87/100)) :
    ∀ᵐ z ∂(combCoreLaw i).prod μ, z ∈ core i ×ˢ Icc (68/100 : ℝ) (87/100) :=
  (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
    ((comb_core_ae i).mono fun _ hx => hμ.mono fun _ hu => ⟨hx,hu⟩)

private theorem comb_link_test_bound (i : Fin 3) {p v : ℝ → ℝ} {P V u : ℝ}
    (hP : 0 ≤ P)
    (hpB : ∀ x ∈ core i, |p x| ≤ P) (hvB : ∀ x ∈ core i, |v x| ≤ V)
    (hu : u ∈ Icc (68/100:ℝ) (87/100)) :
    |combLinkTest (combCoreLaw i) p v u| ≤ P*V/(2/25) * (combCoreLaw i).real univ := by
  rw [← Real.norm_eq_abs, combLinkTest]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [comb_core_ae i] with x hx
  have hgap : (2/25 : ℝ) ≤ u-x := by linarith only [hu.1,(comb_core_range hx).2]
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by linarith only [hgap] : 0 < u-x)]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul (hpB x hx) (hvB x hx) (abs_nonneg _) hP) (by linarith only [hgap])).trans
      (div_le_div_of_nonneg_left (mul_nonneg hP ((abs_nonneg _).trans (hvB x hx))) (by norm_num) hgap)

private theorem comb_link_extension_bound (i : Fin 3) {p v : ℝ → ℝ} {P V u : ℝ}
    (hp : Measurable p) (hv : Measurable v) (hP : 0 ≤ P) (hV : 0 ≤ V)
    (hp₀ : ∀ x ∈ core i, 0 ≤ p x) (hpB : ∀ x ∈ core i, |p x| ≤ P)
    (hvB : ∀ x ∈ core i, |v x| ≤ V)
    (hu : u ∈ Icc (68/100:ℝ) (87/100)) :
    |combLinkTest (combCoreLaw i) p v u / combLinkDiagonal i p u| ≤ V := by
  rw [abs_div, abs_of_pos (comb_link_diagonal_pos i hp₀ hu),
    div_le_iff₀ (comb_link_diagonal_pos i hp₀ hu)]
  have hvInt := comb_link_slice_integrable i hp hv hP hpB hvB hu
  have h1Int := comb_link_slice_integrable i hp (v := 1) (V := 1)
    measurable_const hP hpB (by simp) hu
  calc
    _ ≤ combLinkTest (combCoreLaw i) p 1 u * V := by
      rw [← Real.norm_eq_abs, combLinkTest, combLinkTest, ← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_ae hvInt.norm (h1Int.mul_const V) ?_)
      filter_upwards [comb_core_ae i] with x hx
      have hd : 0 < u-x := by linarith only [hu.1,(comb_core_range hx).2]
      rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (hp₀ x hx),abs_of_pos hd,
        Pi.one_apply,mul_one,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hvB x hx) (hp₀ x hx)) hd.le
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (inv_nonneg.mpr (by linarith only [hu.2]))) hV).trans_eq (mul_comm _ _)

private theorem comb_weighted_score_integrable (i : Fin 3) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100 : ℝ) (87/100))
    {p e φ : ℝ → ℝ} {P E V : ℝ} (hp : Measurable p) (he : Measurable e)
    (hφ : Measurable φ) (hP : 0 ≤ P) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hpB : ∀ x ∈ core i, |p x| ≤ P)
    (heC : ∀ x ∈ core i, |e x| ≤ E) (hφC : ∀ x ∈ core i, |φ x| ≤ V)
    (heU : ∀ u ∈ Icc (68/100:ℝ) (87/100), |e u| ≤ E)
    (hφU : ∀ᵐ u ∂μ, |φ u| ≤ V) :
    Integrable (fun z : ℝ × ℝ => p z.1 * combVisitScore e φ z) ((combCoreLaw i).prod μ) := by
  refine (integrable_const (P*(E*V/(1/10) + (E+E)*(V+V)/(2/25) + E*V/(13/100)))).mono'
    (((hp.comp measurable_fst).mul (comb_visit_score_measurable he hφ)).aestronglyMeasurable) ?_
  have hU : ∀ᵐ z ∂(combCoreLaw i).prod μ, |φ z.2| ≤ V :=
    (Measure.ae_prod_mem_iff_ae_ae_mem
      (measurable_snd (measurableSet_le hφ.abs measurable_const))).2
        (ae_of_all _ fun _ => hφU)
  filter_upwards [separated_ae i hμ,hU] with z hz hzφ
  obtain ⟨hx,hu⟩ := hz
  have hgap : (2/25 : ℝ) ≤ z.2-z.1 := by linarith only [hu.1,(comb_core_range hx).2]
  have hlast : (13/100 : ℝ) ≤ 1-z.2 := by linarith only [hu.2]
  have hx₀ := (comb_core_range hx).1
  rw [Real.norm_eq_abs, abs_mul]
  apply mul_le_mul (hpB _ hx) _ (abs_nonneg _) hP
  unfold combVisitScore combLinearLinkScore
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_div,abs_mul,abs_of_pos (by linarith only [hx₀] : 0 < z.1)]
    gcongr
    · exact heC _ hx
    · exact hφC _ hx
  · rw [abs_div,abs_mul,abs_of_pos (by linarith only [hgap] : 0 < z.2-z.1)]
    gcongr
    · exact (abs_sub _ _).trans (add_le_add (heU _ hu) (heC _ hx))
    · exact (abs_sub _ _).trans (add_le_add hzφ (hφC _ hx))
  · rw [abs_div,abs_mul,abs_of_pos (by linarith only [hlast] : 0 < 1-z.2)]
    gcongr
    exact heU _ hu

private theorem comb_link_diagonal_integral (i : Fin 3) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100 : ℝ) (87/100)) {p e v : ℝ → ℝ} {P E V : ℝ}
    (hp : Measurable p) (he : Measurable e) (hv : Measurable v)
    (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hpB : ∀ x ∈ core i, |p x| ≤ P) (heB : ∀ x ∈ core i, |e x| ≤ E)
    (hvB : ∀ x ∈ core i, |v x| ≤ V) :
    let row := fun (z : ℝ × ℝ) => p z.1 * (1/z.1+1/(z.2-z.1)) * e z.1 * v z.1
    Integrable row ((combCoreLaw i).prod μ) ∧
      (∫ u, (∫ x, row (x,u) ∂combCoreLaw i) ∂μ) =
        ∫ x, e x * combLinkRow p μ x * v x ∂combCoreLaw i := by
  intro row
  have hm : Measurable row := by dsimp [row]; fun_prop
  have hi : Integrable row ((combCoreLaw i).prod μ) := by
    refine (integrable_const (P*(10+25/2)*E*V)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [separated_ae i hμ] with z hz
    obtain ⟨hx,hu⟩ := hz
    have hx₀ := (comb_core_range hx).1
    have hgap : (2/25 : ℝ) ≤ z.2-z.1 := by linarith only [hu.1,(comb_core_range hx).2]
    have hl := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/10) hx₀
    have hr := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2/25) hgap
    have hpos : 0 ≤ 1/z.1+1/(z.2-z.1) :=
      add_nonneg (one_div_nonneg.mpr (by linarith only [hx₀]))
        (one_div_nonneg.mpr (by linarith only [hgap]))
    dsimp [row]
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hpos]
    have hd : 1/z.1+1/(z.2-z.1) ≤ 10+25/2 := by
      norm_num [one_div] at hl hr ⊢
      linarith only [hl,hr]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hpB _ hx) hd hpos hP) (heB _ hx)
      (abs_nonneg _) (by positivity)) (hvB _ hx) (abs_nonneg _) (by positivity)
  refine ⟨hi, (integral_integral_swap hi).symm.trans ?_⟩
  apply integral_congr_ae
  filter_upwards with x
  dsimp [row,combLinkRow]
  simp only [integral_mul_const]
  ring

private theorem comb_schur_pairing (i : Fin 3) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100 : ℝ) (87/100)) {p v : ℝ → ℝ} {P V x : ℝ}
    (hp : Measurable p) (hv : Measurable v)
    (hpB : ∀ y ∈ core i, p y ∈ Icc 0 P) (hvB : ∀ y ∈ core i, |v y| ≤ V)
    (hx : x ∈ core i) :
    (∫ y, combSchurKernel i p μ x y * v y ∂combCoreLaw i) =
      ∫ u, (p x/(u-x)) * (combLinkTest (combCoreLaw i) p v u / combLinkDiagonal i p u) ∂μ := by
  let f := fun z : ℝ × ℝ =>
    ((p x/(z.2-x)) * (p z.1/(z.2-z.1)) / combLinkDiagonal i p z.2) * v z.1
  have hf : Integrable f ((combCoreLaw i).prod μ) := by
    refine (integrable_const ((P/(2/25))^2*V)).mono'
      (((schur_integrand_measurable i hp x).mul (hv.comp measurable_fst)).aestronglyMeasurable) ?_
    filter_upwards [separated_ae i hμ] with z hz
    have hb := schur_integrand_bounds hpB hx hz.1 hz.2
    dsimp [f]
    rw [abs_mul,abs_of_nonneg hb.1]
    exact mul_le_mul hb.2 (hvB _ hz.1) (abs_nonneg _) (sq_nonneg _)
  calc
    _ = ∫ y, (∫ u, f (y,u) ∂μ) ∂combCoreLaw i := by
      simp only [f, combSchurKernel, integral_mul_const]
    _ = ∫ u, (∫ y, f (y,u) ∂combCoreLaw i) ∂μ := integral_integral_swap hf
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with u
      unfold combLinkTest
      have heq : (fun y => f (y,u)) = fun y =>
          (p x/(u-x)) * (p y*v y/(u-y)) / combLinkDiagonal i p u := by
        funext y
        dsimp [f]
        ring
      rw [heq,integral_div,integral_const_mul]
      ring

/-- Integrate the separated part of (S10.5), with any measurable set
of eliminated second visits. The test on the remaining visits is zero. -/
theorem comb_population_link (i : Fin 3) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100 : ℝ) (87/100))
    {removed : Set ℝ} (hs : MeasurableSet removed)
    {p e v φ : ℝ → ℝ} {P E V : ℝ} (hp : Measurable p) (he : Measurable e)
    (hv : Measurable v) (hφ : Measurable φ) (hP : 0 ≤ P) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hpB : ∀ x ∈ core i, p x ∈ Icc 0 P)
    (hpunit : (∫ x, p x ∂combCoreLaw i) = 1)
    (heC : ∀ x ∈ core i, |e x| ≤ E) (hvC : ∀ x ∈ core i, |v x| ≤ V)
    (heU : ∀ u ∈ Icc (68/100:ℝ) (87/100), |e u| ≤ E)
    (hφC : ∀ x ∈ core i, φ x = v x)
    (hφU : ∀ᵐ u ∂μ, φ u = removed.indicator
      (fun u => combLinkTest (combCoreLaw i) p v u / combLinkDiagonal i p u) u) :
    let law := ((combCoreLaw i).withDensity (ENNReal.ofReal ∘ p)).prod μ
    Integrable (combVisitScore e φ) law ∧
      (∫ z, combVisitScore e φ z ∂law) =
        (∫ x, e x * combLinkRow p μ x * v x ∂combCoreLaw i) -
        (∫ x, e x * (∫ y, combSchurKernel i p (μ.restrict removed) x y * v y
          ∂combCoreLaw i) ∂combCoreLaw i) -
        (∫ u, e u * combLinkTest (combCoreLaw i) p v u ∂μ.restrict removedᶜ) := by
  intro law
  have hp₀ (x) (hx : x ∈ core i) := (hpB x hx).1
  have hpabs (x) (hx : x ∈ core i) : |p x| ≤ P := (abs_of_nonneg (hp₀ x hx)).trans_le (hpB x hx).2
  have hφbound : ∀ᵐ u ∂μ, |φ u| ≤ V := by
    filter_upwards [hμ,hφU] with u hu htest
    rw [htest]
    by_cases hmem : u ∈ removed
    · rw [indicator_of_mem hmem]
      exact comb_link_extension_bound i hp hv hP hV hp₀ hpabs hvC hu
    · simpa [indicator_of_not_mem hmem] using hV
  have hscore := comb_weighted_score_integrable i hμ hp he hφ hP hE hV hpabs heC
    (fun x hx => hφC x hx ▸ hvC x hx) heU hφbound
  let F := fun z : ℝ × ℝ => p z.1 * combVisitScore e φ z
  have hwM : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (p z.1)) :=
    ENNReal.measurable_ofReal.comp (hp.comp measurable_fst)
  have hwtop : ∀ᵐ z ∂(combCoreLaw i).prod μ, ENNReal.ofReal (p z.1) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hweight : (fun z : ℝ × ℝ => (ENNReal.ofReal (p z.1)).toReal • combVisitScore e φ z)
      =ᵐ[(combCoreLaw i).prod μ] F := by
    filter_upwards [separated_ae i hμ] with z hz
    simp [F,smul_eq_mul, ENNReal.toReal_ofReal (hp₀ _ hz.1)]
  have hlaw : law = ((combCoreLaw i).prod μ).withDensity (fun z => ENNReal.ofReal (p z.1)) :=
    prod_withDensity_left (ENNReal.measurable_ofReal.comp hp)
  refine ⟨hlaw ▸ (integrable_withDensity_iff_integrable_smul' hwM hwtop).2
    (hscore.congr hweight.symm), ?_⟩
  rw [hlaw,integral_withDensity_eq_integral_toReal_smul hwM hwtop,integral_congr_ae hweight,
    integral_prod_symm F hscore]
  let row := fun z : ℝ × ℝ => p z.1 * (1/z.1+1/(z.2-z.1)) * e z.1 * v z.1
  let vΨ := combLinkTest (combCoreLaw i) p v
  let eΨ := combLinkTest (combCoreLaw i) p e
  let H := combLinkDiagonal i p
  obtain ⟨hrow,hrowEq⟩ := comb_link_diagonal_integral i hμ hp he hv hP hE hpabs heC hvC
  have hμs := hμ.filter_mono (ae_mono (Measure.restrict_le_self (s := removed)))
  have helim := comb_link_eliminated_integrable i hμs hp he hv hP hE hV hp₀ hpabs heC hvC
  have hc : Integrable (fun u => eΨ u * vΨ u / H u) (μ.restrict removed) := by
    refine helim.integral_prod_right.congr (ae_of_all _ fun u => ?_)
    change (∫ x, (p x * e x / (u-x)) * (vΨ u / H u) ∂combCoreLaw i) = _
    rw [integral_mul_const]
    exact (mul_div_assoc _ _ _).symm
  have hr : Integrable (fun u => e u * vΨ u) μ := by
    refine (integrable_const (E*(P*V/(2/25)*(combCoreLaw i).real univ))).mono'
      (he.mul (comb_link_test_measurable i hp hv)).aestronglyMeasurable ?_
    filter_upwards [hμ] with u hu
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (heU _ hu) (comb_link_test_bound i hP hpabs hvC hu) (abs_nonneg _) hE
  have hsplit : (fun u => ∫ x, F (x,u) ∂combCoreLaw i) =ᵐ[μ]
      fun u => (∫ x, row (x,u) ∂combCoreLaw i) -
        removed.indicator (fun u => eΨ u * vΨ u / H u) u -
        removedᶜ.indicator (fun u => e u * vΨ u) u := by
    filter_upwards [hμ,hφU] with u hu htest
    have hfirst : (∫ x, F (x,u) ∂combCoreLaw i) =
        ∫ x, p x * combLinearLinkScore x u (e x) (e u) (v x) (φ u) ∂combCoreLaw i := by
      apply integral_congr_ae
      exact (comb_core_ae i).mono fun x hx => by simp [F,combVisitScore,hφC x hx]
    rw [hfirst]
    rw [htest]
    by_cases hmem : u ∈ removed
    · rw [indicator_of_mem hmem,indicator_of_mem hmem,indicator_of_not_mem (show u ∉ removedᶜ from by simpa using hmem),sub_zero]
      exact comb_integrated_eliminated_score i hp he hv hP hE hp₀ hpabs heC hvC hpunit hu
    · rw [indicator_of_not_mem hmem,indicator_of_not_mem hmem,indicator_of_mem (show u ∈ removedᶜ from hmem),sub_zero]
      rw [comb_integrated_link_score i hp he hv hP hE hpabs heC hvC hpunit hu,zero_mul,add_zero]
  have hrowI : Integrable (fun u => ∫ x, row (x,u) ∂combCoreLaw i) μ :=
    hrow.integral_prod_right
  have hcI := (integrable_indicator_iff hs).2 hc
  have hsubtract := integral_sub (hrowI.sub hcI) (hr.indicator hs.compl)
  have hsubtract' := integral_sub hrowI hcI
  simp only [Pi.sub_apply] at hsubtract hsubtract'
  rw [integral_congr_ae hsplit,hsubtract,hsubtract',
    integral_indicator hs,integral_indicator hs.compl,hrowEq]
  congr 1
  congr 1
  rw [← comb_eliminated_fubini p e v H (hint := helim)]
  apply integral_congr_ae
  filter_upwards [comb_core_ae i] with x hx
  rw [comb_schur_pairing i hμs hp hv hpB hvC hx, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  dsimp [vΨ,H]
  ring

end

end GW.LEANFULLC
