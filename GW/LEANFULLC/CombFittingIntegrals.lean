import GW.LEANFULLC.CombMarginals
import GW.LEANFULLC.CombLinkIntegrals
import GW.LEANFULLC.DistantRows
import GW.LEANANCH2.Rows

/-! Core and retained-profile integrals on the ordinary fitting ball. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANJ4A LEANMIX LEANFBALL LEANQR LEANUNIF
open private mul_integral_l2 from GW.LEANFULLC.DistantRows

private theorem comb_weight_eq_marginals {D : CombDesign} (h : D.allowed) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    visitWeight D.density x = firstVisitDensity 1 D.density x + secondVisitDensity 0 D.density x := by
  obtain ⟨K,hK,hKB⟩ := comb_density_bounds h
  let f := symmetricRow D.density x
  have hJ := comb_density_measurable h
  have hf : Measurable f :=
    hJ.comp ((measurable_const.min measurable_id).prodMk (measurable_const.max measurable_id))
  have hfI : IntegrableOn f (Ioo (0 : ℝ) 1) :=
    (integrable_const K).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun y => (Real.norm_of_nonneg (hKB (min x y,max x y)).1).trans_le
        (hKB (min x y,max x y)).2)
  have hre : (volume : Measure ℝ).restrict (Ioo 0 1) = LEANANC.rowMeasure :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [LEANANCH2.visit_weight_eq_mass (fun z => (hKB z).1), ← hre]
  change (∫ y in Ioo (0 : ℝ) 1, f y) = _
  have hsplit : Ioo x 1 ∪ Ioo 0 x = Ioo 0 1 \ {x} := by
    ext y
    simp only [mem_union,mem_Ioo,mem_diff,mem_singleton_iff]
    constructor
    · rintro (hy | hy)
      · exact ⟨⟨hx.1.trans hy.1,hy.2⟩,hy.1.ne'⟩
      · exact ⟨⟨hy.1,hy.2.trans hx.2⟩,hy.2.ne⟩
    · rintro ⟨hy,hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hy.1,hlt⟩
      · exact Or.inl ⟨hgt,hy.2⟩
  have hcongr : (Ioo x 1 ∪ Ioo 0 x : Set ℝ) =ᵐ[volume] (Ioo (0 : ℝ) 1 : Set ℝ) := by
    rw [hsplit]
    have ha : ∀ᵐ y : ℝ ∂volume, y ∉ ({x} : Set ℝ) := by
      change volume {y : ℝ | ¬ y ∉ ({x} : Set ℝ)} = 0
      simpa only [not_not, setOf_mem_eq] using (measure_singleton x : volume {x} = 0)
    exact ha.mono fun y hy => propext ⟨fun hh => hh.1,fun hh => ⟨hh,hy⟩⟩
  rw [← setIntegral_congr_set hcongr, setIntegral_union
    (Set.disjoint_left.mpr fun _ ha hb => (ha.1.trans hb.2).false) measurableSet_Ioo
    (hfI.mono_set (fun _ hy => ⟨hx.1.trans hy.1,hy.2⟩))
    (hfI.mono_set (fun _ hy => ⟨hy.1,hy.2.trans hx.2⟩))]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    simp [f,symmetricRow,min_eq_left hy.1.le,max_eq_right hy.1.le]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    simp [f,symmetricRow,min_eq_right hy.2.le,max_eq_left hy.2.le]

private theorem comb_fitting_global_l1 {D : CombDesign} (h : D.allowed) :
    ∃ C > (0:ℝ), ∀ (μ : Measure (Schedule 1)), μ.map visitPair = D.visitLaw →
      ∀ {F : ℝ → ℝ} {E : ℝ}, ValidCDF F → weightedError (twoVisitDesign μ) F ≤ E →
      let e := fun x => |F x-x|
      Integrable e LEANANC.rowMeasure ∧
        (∫ x, e x ∂LEANANC.rowMeasure) ≤ C*E := by
  obtain ⟨c,hc,hfloor⟩ := comb_pooled_floor h
  obtain ⟨K,hK,hKB⟩ := comb_density_bounds h
  have hre : (volume : Measure ℝ).restrict (Ioo 0 1) = LEANANC.rowMeasure :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have ha : ∀ᵐ x ∂LEANANC.rowMeasure, x ∈ Ioo (0:ℝ) 1 := hre ▸ ae_restrict_mem measurableSet_Ioo
  have hwfloor : ∀ᵐ x ∂LEANANC.rowMeasure, c ≤ visitWeight D.density x := by
    rw [hre] at hfloor
    filter_upwards [ha,hfloor] with x hx hf
    simpa only [comb_weight_eq_marginals h hx] using hf
  have hc' : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  refine ⟨(Real.sqrt c)⁻¹,inv_pos.mpr hc',?_⟩
  intro μ hμ F E hF hE e
  let b := fun x => (F x-x) * Real.sqrt (visitWeight D.density x)
  obtain ⟨hb,hbB⟩ := remote_energy_of_weighted_ball μ (comb_density_measurable h)
    hμ hK.le (fun z _ => (hKB z).2) hF hE
  change MemLp b 2 ((volume : Measure ℝ).restrict (Ioo 0 1)) at hb
  change Real.sqrt (∫ x in Ioo (0:ℝ) 1, b x^2) ≤ E at hbB
  rw [hre] at hb hbB
  have heM : Measurable e := (hF.1.measurable.sub measurable_id).abs
  have h₁ : MemLp (fun _ : ℝ => (1:ℝ)) 2 LEANANC.rowMeasure := memLp_const 1
  have hbound : ∀ᵐ x ∂LEANANC.rowMeasure, ‖e x‖ ≤ ‖b x‖ * (Real.sqrt c)⁻¹ := by
    filter_upwards [hwfloor] with x hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _)]
    change |F x-x| ≤ |(F x-x)*Real.sqrt (visitWeight D.density x)| * (Real.sqrt c)⁻¹
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← div_eq_mul_inv, le_div_iff₀ hc']
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (abs_nonneg _)
  have heLp : MemLp e 2 LEANANC.rowMeasure :=
    (hb.norm.const_mul (Real.sqrt c)⁻¹).mono' heM.aestronglyMeasurable
      (hbound.mono fun x hx => by simpa only [mul_comm] using hx)
  have he₂ := (memLp_two_iff_integrable_sq heLp.aestronglyMeasurable).1 heLp
  have hb₂ := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).1 hb
  have hs : (∫ x, c*e x^2 ∂LEANANC.rowMeasure) ≤ ∫ x, b x^2 ∂LEANANC.rowMeasure := by
    apply integral_mono_ae (he₂.const_mul c) hb₂
    filter_upwards [hwfloor] with x hx
    simpa only [e,b,mul_pow,sq_abs,Real.sq_sqrt (hc.le.trans hx),mul_comm] using
      (mul_le_mul_of_nonneg_right hx (sq_nonneg (F x-x)))
  rw [integral_const_mul] at hs
  have hs' := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul hc.le] at hs'
  obtain ⟨heI,he⟩ := mul_integral_l2 h₁ heLp (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun _ => abs_nonneg _)
  have hunit : (∫ _ : ℝ, (1:ℝ) ∂LEANANC.rowMeasure) = 1 := by
    simp [LEANANC.rowMeasure,LEANANC.unitInterval,Real.volume_Icc]
  simp only [one_mul,one_pow,hunit,Real.sqrt_one] at heI he
  exact ⟨heI,he.trans (by
    rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hc', mul_comm]
    exact hs'.trans hbB)⟩

/-- These two absolute integrals absorb the operator and numerator
approximation errors in (S10.7). -/
theorem comb_fitting_integrals {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ K ≥ (0:ℝ), ∀ (μ : Measure (Schedule 1)), μ.map visitPair = D.visitLaw →
      ∀ {F : ℝ → ℝ} {E : ℝ}, ValidCDF F → weightedError (twoVisitDesign μ) F ≤ E →
      ∀ (R : Set ℝ),
      let e := fun x => |F x-x|
      Integrable e (combCoreLaw i) ∧ Integrable e ((D.profileLink i).restrict R) ∧
        (∫ x, e x ∂combCoreLaw i) ≤ K*E ∧
        (∫ x, e x ∂(D.profileLink i).restrict R) ≤ K*E := by
  obtain ⟨C,hC,hbound⟩ := comb_fitting_global_l1 h
  have hd : 0 ≤ D.profileHeight i := by
    have hf : 0 < D.filler := h.2.2.2.2.2.2.2.2.1
    have hθ : 0 < D.theta := h.2.2.1
    unfold CombDesign.profileHeight
    split_ifs <;> positivity
  let K := max 1 (D.profileHeight i)*C
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro μ hμ F E hF hE R e
  obtain ⟨heI,heB⟩ := hbound μ hμ hF hE
  have hE₀ : 0 ≤ E := (by unfold weightedError; positivity : 0 ≤ weightedError (twoVisitDesign μ) F).trans hE
  have hcoreSub : core i ⊆ Icc (0:ℝ) 1 := fun _ hx =>
    ⟨by linarith only [(comb_core_range hx).1],by linarith only [(comb_core_range hx).2]⟩
  have hcore : combCoreLaw i ≤ LEANANC.rowMeasure := Measure.restrict_mono hcoreSub le_rfl
  let U := (volume : Measure ℝ).restrict (D.profileRegion i)
  have hU : U ≤ LEANANC.rowMeasure := Measure.restrict_mono
    ((comb_profile_region h i).2.trans (Icc_subset_Icc (by norm_num) (by norm_num))) le_rfl
  have heU := heI.mono_measure hU
  have heP : Integrable e (D.profileLink i) := heU.smul_measure ENNReal.ofReal_ne_top
  have hpos : ∀ᵐ x ∂LEANANC.rowMeasure, 0 ≤ e x := Eventually.of_forall fun _ => abs_nonneg _
  refine ⟨heI.mono_measure hcore,heP.mono_measure Measure.restrict_le_self,?_,?_⟩
  · refine (integral_mono_measure hcore hpos heI).trans (heB.trans ?_)
    dsimp [K]
    exact le_mul_of_one_le_left (mul_nonneg hC.le hE₀) (le_max_left _ _) |>.trans_eq (by ring)
  · refine (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => abs_nonneg _) heP).trans ?_
    rw [CombDesign.profileLink, integral_smul_measure, ENNReal.toReal_ofReal hd, smul_eq_mul]
    have htail := (integral_mono_measure hU hpos heI).trans heB
    calc
      _ ≤ D.profileHeight i*(C*E) := mul_le_mul_of_nonneg_left htail hd
      _ ≤ _ := by dsimp [K]; rw [mul_assoc]; gcongr; exact le_max_right _ _

#print axioms comb_fitting_integrals

end GW.LEANFULLC
