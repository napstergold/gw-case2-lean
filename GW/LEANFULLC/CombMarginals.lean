import GW.LEANFULLC.CombNormalization

/-! The first and second visit marginals have a uniform pooled floor. -/

open MeasureTheory Set
open scoped ENNReal BigOperators ContDiff

namespace GW.LEANFULLC

private abbrev outsideFirst :=
  (Icc (0 : ℝ) (68/100) \ ⋃ i : Fin 3, core i) ∪ Icc (74/100) (75/100)

private abbrev fillerReturns (D : CombDesign) :=
  Icc (75/100 : ℝ) (87/100) \ (D.earlyReturns ∪ D.lateReturns)

private theorem row_integrable {D : CombDesign} (h : D.allowed) (x a b : ℝ) :
    IntegrableOn (fun u => D.density (x,u)) (Ioo a b) ∧
      IntegrableOn (fun t => D.density (t,x)) (Ioo a b) := by
  obtain ⟨K,_,hK⟩ := comb_density_bounds h
  have hInt {f : ℝ → ℝ × ℝ} (hf : Measurable f) :
      IntegrableOn (D.density ∘ f) (Ioo a b) :=
    Measure.integrableOn_of_bounded measure_Ioo_lt_top.ne
      ((comb_density_measurable h).comp hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hK (f u)).1]
        exact (hK (f u)).2)
  exact ⟨hInt (measurable_const.prodMk measurable_id), hInt (measurable_id.prodMk measurable_const)⟩

private theorem first_lower {D : CombDesign} (h : D.allowed) {x a b q : ℝ}
    (hsub : Ioo a b ⊆ Ioo x 1) (hab : a ≤ b) (hq : ∀ y ∈ Ioo a b, q ≤ D.density (x,y)) :
    q * (b-a) ≤ firstVisitDensity 1 D.density x := by
  have hpos := (comb_density_bounds h).choose_spec.2
  have hi := (row_integrable h x x 1).1
  have hl := setIntegral_ge_of_const_le measurableSet_Ioo measure_Ioo_lt_top.ne hq (hi.mono_set hsub)
  rw [Real.volume_real_Ioo_of_le hab] at hl
  exact hl.trans (setIntegral_mono_set hi (Filter.Eventually.of_forall fun y => (hpos (x,y)).1)
    (Filter.Eventually.of_forall fun _ hy => hsub hy))

private theorem second_lower {D : CombDesign} (h : D.allowed) {x a b q : ℝ}
    (hsub : Ioo a b ⊆ Ioo 0 x) (hab : a ≤ b) (hq : ∀ y ∈ Ioo a b, q ≤ D.density (y,x)) :
    q * (b-a) ≤ secondVisitDensity 0 D.density x := by
  have hpos := (comb_density_bounds h).choose_spec.2
  have hi := (row_integrable h x 0 x).2
  have hl := setIntegral_ge_of_const_le measurableSet_Ioo measure_Ioo_lt_top.ne hq (hi.mono_set hsub)
  rw [Real.volume_real_Ioo_of_le hab] at hl
  exact hl.trans (setIntegral_mono_set hi (Filter.Eventually.of_forall fun y => (hpos (y,x)).1)
    (Filter.Eventually.of_forall fun _ hy => hsub hy))

private theorem comb_components_lower {D : CombDesign} (h : D.allowed) {p : ℝ × ℝ}
    (hp : p ∈ closedOrdered 0 1) :
    (∀ i : Fin 3, (core i ×ˢ returnBand i).indicator (fun _ => (1 : ℝ)) p ≤ D.density p) ∧
    D.earlyReturns.indicator (fun _ => (8/D.theta)*D.peakAt 1 p.1) p.2 ≤ D.density p ∧
    D.lateReturns.indicator (fun _ => (8/D.theta)*D.peakAt 2 p.1) p.2 ≤ D.density p ∧
    (fillerReturns D).indicator (fun _ => D.filler*D.peakAt 0 p.1) p.2 ≤ D.density p ∧
    (outsideFirst ×ˢ Icc (87/100:ℝ) 1).indicator (fun _ => (1 : ℝ)) p ≤ D.density p := by
  classical
  have hκ := (comb_kappa_pos h).le
  obtain ⟨_,_,hθ,_,_,_,_,_,hfill,_,_,_,_,_,hb,_,_,_,hq,_⟩ := h
  have hcore : 0 ≤ D.kappa*(∑ i : Fin 3, D.bumpAt i p.1 * D.bumpAt i p.2) :=
    mul_nonneg hκ (Finset.sum_nonneg fun i _ => mul_nonneg (hb _).1 (hb _).1)
  have hind (S : Set (ℝ × ℝ)) : 0 ≤ S.indicator (fun _ => (1:ℝ)) p := by
    rw [indicator_apply]
    split_ifs <;> norm_num
  have hR : 0 ≤ (∑ i : Fin 3, (core i ×ˢ returnBand i).indicator (fun _ => (1 : ℝ)) p) :=
    Finset.sum_nonneg fun _ _ => hind _
  have hlink (S : Set ℝ) (i : Fin 3) {q : ℝ} (hn : 0 ≤ q) :
      0 ≤ S.indicator (fun _ => q*D.peakAt i p.1) p.2 := by
    rw [indicator_apply]
    split_ifs
    · exact mul_nonneg hn (hq _).1
    · exact le_rfl
  have hE := hlink D.earlyReturns 1 (show 0 ≤ 8/D.theta by positivity)
  have hL := hlink D.lateReturns 2 (show 0 ≤ 8/D.theta by positivity)
  have hF := hlink (fillerReturns D) 0 hfill.le
  have hO := hind (outsideFirst ×ˢ Icc (87/100:ℝ) 1)
  unfold CombDesign.density
  rw [indicator_of_mem hp]
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [fillerReturns, outsideFirst] at hF hO ⊢
  · have hi := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
      hind (core j ×ˢ returnBand j)) (Finset.mem_univ i)
    linarith only [hcore,hi,hE,hL,hF,hO]
  all_goals linarith only [hcore,hR,hE,hL,hF,hO]

private theorem core_bounds (i : Fin 3) :
    (0 : ℝ) ≤ coreStart i ∧ coreStart i + 1/10 ≤ 68/100 := by
  have hi : ((i:ℕ):ℝ) ≤ 2 := by
    have := i.isLt
    exact_mod_cast (by omega : (i:ℕ) ≤ 2)
  have hi₀ : (0 : ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  constructor <;> unfold coreStart <;> linarith

private theorem band_bounds (i : Fin 3) :
    (68/100:ℝ) ≤ 68/100+(i:ℕ)/50 ∧ (70:ℝ)/100+(i:ℕ)/50 ≤ 74/100 := by
  have hi : ((i:ℕ):ℝ) ≤ 2 := by
    have := i.isLt
    exact_mod_cast (by omega : (i:ℕ) ≤ 2)
  have hi₀ : (0 : ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  constructor <;> linarith

private theorem comb_first_core_floor {D : CombDesign} (h : D.allowed)
    {x : ℝ} {i : Fin 3} (hx : x ∈ core i) :
    (2/100 : ℝ) ≤ firstVisitDensity 1 D.density x := by
  have hx' := (le_trans (core_bounds i).1 hx.1)
  have hx'' := hx.2.trans (core_bounds i).2
  have hb := band_bounds i
  have hrow := first_lower h (a := 68/100+(i:ℕ)/50) (b := 70/100+(i:ℕ)/50) (q := 1)
    (fun y hy => ⟨hx''.trans_lt (hb.1.trans_lt hy.1), hy.2.trans_le (hb.2.trans (by norm_num))⟩)
    (by linarith)
    (fun y hy => by
      have hxy : (x,y) ∈ closedOrdered 0 1 :=
        ⟨⟨hx',hx''.trans (by norm_num)⟩,
          ⟨by linarith [hb.1,hy.1],hy.2.le.trans (hb.2.trans (by norm_num))⟩,
          hx''.trans (hb.1.trans hy.1.le)⟩
      have h := (comb_components_lower h hxy).1 i
      rwa [indicator_of_mem (show (x,y) ∈ core i ×ˢ returnBand i from
        ⟨hx,Ioo_subset_Icc_self hy⟩)] at h)
  linarith only [hrow]

private theorem comb_second_band_floor {D : CombDesign} (h : D.allowed)
    {x : ℝ} {i : Fin 3} (hx : x ∈ returnBand i) :
    (1/10 : ℝ) ≤ secondVisitDensity 0 D.density x := by
  have hx' := (band_bounds i).1.trans hx.1
  have hx'' := hx.2.trans (band_bounds i).2
  have hc := core_bounds i
  have hrow := second_lower h (a := coreStart i) (b := coreStart i+1/10) (q := 1)
    (fun y hy => ⟨hc.1.trans_lt hy.1, hy.2.trans_le (hc.2.trans hx')⟩) (by linarith)
    (fun y hy => by
      have hy' : y ∈ Icc (0:ℝ) 1 :=
        ⟨hc.1.trans hy.1.le,hy.2.le.trans (hc.2.trans (by norm_num))⟩
      have hyx : (y,x) ∈ closedOrdered 0 1 :=
        ⟨hy',⟨(by norm_num : (0:ℝ) ≤ 68/100).trans hx',hx''.trans (by norm_num)⟩,
          hy.2.le.trans (hc.2.trans hx')⟩
      have h := (comb_components_lower h hyx).1 i
      rwa [indicator_of_mem (show (y,x) ∈ core i ×ˢ returnBand i from
        ⟨Ioo_subset_Icc_self hy,hx⟩)] at h)
  linarith only [hrow]

private theorem outside_bounds {x : ℝ} (hx : x ∈ outsideFirst) :
    x ∈ Icc (0:ℝ) (3/4) := by
  rcases hx with hx | hx
  · exact ⟨hx.1.1, hx.1.2.trans (by norm_num)⟩
  · exact ⟨(by norm_num : (0:ℝ) ≤ 74/100).trans hx.1, by linarith [hx.2]⟩

private theorem comb_first_outside_floor {D : CombDesign} (h : D.allowed) {x : ℝ}
    (hx : x ∈ outsideFirst) : (13/100 : ℝ) ≤ firstVisitDensity 1 D.density x := by
  have hx' := outside_bounds hx
  have hrow := first_lower h (a := 87/100) (b := 1) (q := 1)
    (fun y hy => ⟨by linarith [hx'.2,hy.1],hy.2⟩) (by norm_num) (fun y hy => by
      have hxy : (x,y) ∈ closedOrdered 0 1 :=
        ⟨⟨hx'.1,by linarith [hx'.2]⟩,⟨by linarith [hy.1],hy.2.le⟩,by linarith [hx'.2,hy.1]⟩
      have h := (comb_components_lower h hxy).2.2.2.2
      rwa [indicator_of_mem (show (x,y) ∈ outsideFirst ×ˢ Icc (87/100:ℝ) 1 from
        ⟨hx, Ioo_subset_Icc_self hy⟩)] at h)
  linarith only [hrow]

private theorem comb_second_outside_floor {D : CombDesign} (h : D.allowed) {x : ℝ}
    (hx : x ∈ Icc (87/100:ℝ) 1) : (1/10 : ℝ) ≤ secondVisitDensity 0 D.density x := by
  have hrow := second_lower h (a := 0) (b := 1/10) (q := 1)
    (fun y hy => ⟨hy.1,by linarith [hy.2,hx.1]⟩) (by norm_num) (fun y hy => by
      have hyx : (y,x) ∈ closedOrdered 0 1 :=
        ⟨⟨hy.1.le,by linarith [hy.2]⟩,⟨by linarith [hx.1],hx.2⟩,by linarith [hy.2,hx.1]⟩
      have hyo : y ∈ outsideFirst := by
        apply Or.inl
        refine ⟨⟨hy.1.le,by linarith [hy.2]⟩,?_⟩
        rintro hyc
        obtain ⟨i,hi⟩ := mem_iUnion.mp hyc
        have hic : (1/10 : ℝ) ≤ coreStart i := by
          dsimp [coreStart]
          linarith [Nat.cast_nonneg (α := ℝ) (i:ℕ)]
        exact (not_le_of_gt hy.2) (hic.trans hi.1)
      have h := (comb_components_lower h hyx).2.2.2.2
      rwa [indicator_of_mem (show (y,x) ∈ outsideFirst ×ˢ Icc (87/100:ℝ) 1 from ⟨hyo,hx⟩)] at h)
  linarith only [hrow]

private theorem peakAt_support {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {x : ℝ} (hx : D.peakAt i x ≠ 0) : x ∈ Ioo (0:ℝ) (3/5) := by
  obtain ⟨_,_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,_,hs,_,_⟩ := h
  have hs' := hs (subset_closure (Function.mem_support.mpr hx))
  have hi : ((i:ℕ):ℝ) ≤ 2 := by
    have := i.isLt
    exact_mod_cast (by omega : (i:ℕ) ≤ 2)
  have hi₀ : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  unfold coreStart at hs'
  exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩

private theorem comb_second_peak_floor {D : CombDesign} (h : D.allowed) {x : ℝ}
    (hx : x ∈ Icc (3/4:ℝ) (87/100)) (i : Fin 3) (q : ℝ)
    (hpoint : ∀ y ∈ Ioo (0:ℝ) (3/5), q*D.peakAt i y ≤ D.density (y,x)) :
    q ≤ secondVisitDensity 0 D.density x := by
  have hpos := (comb_density_bounds h).choose_spec.2
  have hi := (row_integrable h x 0 x).2
  have hsub : Ioo (0:ℝ) (3/5) ⊆ Ioo 0 x :=
    fun _ hy => ⟨hy.1,hy.2.trans_le ((by norm_num : (3/5:ℝ) ≤ 3/4).trans hx.1)⟩
  have hq := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpeak := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcont : Continuous (D.peakAt i) := hq.continuous.comp (continuous_id.sub continuous_const)
  have hwhole : (∫ y in Ioo (0:ℝ) (3/5), D.peakAt i y) = 1 := by
    rw [← integral_indicator measurableSet_Ioo, indicator_eq_self.2
      (fun _ hy => peakAt_support h i hy)]
    exact (integral_sub_right_eq_self _ _).trans hpeak
  have hbound := setIntegral_mono_on
    ((continuous_const.mul hcont : Continuous (fun y => q * D.peakAt i y)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hi.mono_set hsub) measurableSet_Ioo hpoint
  rw [integral_const_mul, hwhole, mul_one] at hbound
  exact hbound.trans (setIntegral_mono_set hi (Filter.Eventually.of_forall fun y => (hpos (y,x)).1)
    (Filter.Eventually.of_forall fun _ hy => hsub hy))

private theorem comb_second_return_floor {D : CombDesign} (h : D.allowed) {x : ℝ}
    (hx : x ∈ Icc (3/4:ℝ) (87/100)) : D.filler ≤ secondVisitDensity 0 D.density x := by
  have hθ : 0 < D.theta := h.2.2.1
  have hθ' : D.theta ≤ 1/8 := h.2.2.2.1
  have hf : D.filler ≤ 1/100 := h.2.2.2.2.2.2.2.2.2.1
  have hc : D.filler ≤ 8/D.theta := by
    rw [le_div_iff₀ hθ]
    nlinarith [mul_le_mul_of_nonneg_right hf hθ.le]
  have hmem (y : ℝ) (hy : y ∈ Ioo (0:ℝ) (3/5)) : (y,x) ∈ closedOrdered 0 1 :=
    ⟨⟨hy.1.le,by linarith [hy.2]⟩,⟨by linarith [hx.1],by linarith [hx.2]⟩,
      by linarith [hy.2,hx.1]⟩
  by_cases hE : x ∈ D.earlyReturns
  · refine hc.trans (comb_second_peak_floor h hx 1 _ (fun y hy => ?_))
    simpa only [indicator_of_mem hE] using (comb_components_lower h (hmem y hy)).2.1
  by_cases hL : x ∈ D.lateReturns
  · refine hc.trans (comb_second_peak_floor h hx 2 _ (fun y hy => ?_))
    simpa only [indicator_of_mem hL] using (comb_components_lower h (hmem y hy)).2.2.1
  have hF : x ∈ fillerReturns D := ⟨⟨by linarith [hx.1],hx.2⟩, fun hu => hu.elim hE hL⟩
  refine comb_second_peak_floor h hx 0 _ (fun y hy => ?_)
  simpa only [indicator_of_mem hF] using (comb_components_lower h (hmem y hy)).2.2.2.1

/-- The pooled lower bound holds pointwise on the open unit interval. -/
theorem comb_pooled_floor {D : CombDesign} (h : D.allowed) : pooledFloor 0 1 D.density := by
  have hf : 0 < D.filler := h.2.2.2.2.2.2.2.2.1
  have hf' : D.filler ≤ 1/100 := h.2.2.2.2.2.2.2.2.2.1
  have hpos := (comb_density_bounds h).choose_spec.2
  refine ⟨D.filler,hf,(ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall ?_)⟩
  intro x hx
  have hfirst : 0 ≤ firstVisitDensity 1 D.density x :=
    integral_nonneg fun u => (hpos (x,u)).1
  have hsecond : 0 ≤ secondVisitDensity 0 D.density x :=
    integral_nonneg fun t => (hpos (t,x)).1
  have hl (h' : D.filler ≤ firstVisitDensity 1 D.density x) :
      D.filler ≤ firstVisitDensity 1 D.density x + secondVisitDensity 0 D.density x :=
    h'.trans (le_add_of_nonneg_right hsecond)
  have hr (h' : D.filler ≤ secondVisitDensity 0 D.density x) :
      D.filler ≤ firstVisitDensity 1 D.density x + secondVisitDensity 0 D.density x :=
    h'.trans (le_add_of_nonneg_left hfirst)
  by_cases h68 : x ≤ 68/100
  · by_cases hC : x ∈ ⋃ i : Fin 3, core i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hC
      exact hl (hf'.trans ((by norm_num : (1/100:ℝ) ≤ 2/100).trans (comb_first_core_floor h hi)))
    · exact hl (hf'.trans ((by norm_num : (1/100:ℝ) ≤ 13/100).trans
        (comb_first_outside_floor h (Or.inl ⟨⟨hx.1.le,h68⟩,hC⟩))))
  have hband (i : Fin 3) (hi : x ∈ returnBand i) :
      D.filler ≤ firstVisitDensity 1 D.density x + secondVisitDensity 0 D.density x :=
    hr (hf'.trans ((by norm_num : (1/100:ℝ) ≤ 1/10).trans (comb_second_band_floor h hi)))
  by_cases h70 : x ≤ 70/100
  · apply hband 0
    constructor <;> norm_num [returnBand] <;> linarith
  by_cases h72 : x ≤ 72/100
  · apply hband 1
    constructor <;> norm_num [returnBand] <;> linarith
  by_cases h74 : x ≤ 74/100
  · apply hband 2
    constructor <;> norm_num [returnBand] <;> linarith
  by_cases h75 : x ≤ 75/100
  · exact hl (hf'.trans ((by norm_num : (1/100:ℝ) ≤ 13/100).trans
      (comb_first_outside_floor h (Or.inr ⟨le_of_not_ge h74,h75⟩))))
  by_cases h87 : x ≤ 87/100
  · exact hr (comb_second_return_floor h ⟨by linarith [le_of_not_ge h75],h87⟩)
  · exact hr (hf'.trans ((by norm_num : (1/100:ℝ) ≤ 1/10).trans
      (comb_second_outside_floor h ⟨le_of_not_ge h87,hx.2.le⟩)))


private abbrev middleHalf := Ioo (325/1000 : ℝ) (375/1000)

private theorem middle_core_values {D : CombDesign} (h : D.allowed) {x : ℝ}
    (hx : x ∈ middleHalf) :
    (D.bumpAt 0 x = 0 ∧ D.bumpAt 1 x = 1 ∧ D.bumpAt 2 x = 0) ∧
    (D.peakAt 0 x = 0 ∧ D.peakAt 2 x = 0) ∧
    (x ∉ core 0 ∧ x ∈ core 1 ∧ x ∉ core 2) := by
  obtain ⟨_,_,_,_,_,_,hw,_,_,_,_,_,_,hb,_,hf,_,hp,_,_⟩ := h
  have hX := hx.1
  have hY := hx.2
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · by_contra hn
    have hi := (hb (subset_closure (Function.mem_support.mpr hn))).2
    norm_num [coreStart] at hi
    linarith only [hX,hi]
  · apply hf
    constructor <;> norm_num [coreStart] <;> linarith only [hX,hY]
  · by_contra hn
    have hi := (hb (subset_closure (Function.mem_support.mpr hn))).1
    norm_num [coreStart] at hi
    linarith only [hY,hi]
  · by_contra hn
    have hi := (hp (subset_closure (Function.mem_support.mpr hn))).2
    norm_num [coreStart] at hi
    linarith only [hX,hi,hw]
  · by_contra hn
    have hi := (hp (subset_closure (Function.mem_support.mpr hn))).1
    norm_num [coreStart] at hi
    linarith only [hY,hi,hw]
  · intro hh
    have hi := hh.2
    norm_num [coreStart] at hi
    linarith only [hX,hi]
  · constructor <;> norm_num [coreStart] <;> linarith only [hX,hY]
  · intro hh
    have hi := hh.1
    norm_num [coreStart] at hi
    linarith only [hY,hi]

private theorem middle_first_profile {D : CombDesign} (h : D.allowed) {x y : ℝ}
    (hx : x ∈ middleHalf) (hy : y ∈ Ioo x 1) :
    D.density (x,y) = D.kappa * D.bumpAt 1 y +
      (returnBand 1).indicator (fun _ => (1:ℝ)) y +
      D.earlyReturns.indicator (fun _ => (8/D.theta)*D.peakAt 1 x) y := by
  classical
  obtain ⟨⟨hb₀,hb₁,hb₂⟩,⟨hq₀,hq₂⟩,⟨hx₀,hx₁,hx₂⟩⟩ := middle_core_values h hx
  have hX := hx.1
  have hY := hx.2
  have hxy : (x,y) ∈ closedOrdered 0 1 :=
    ⟨⟨by linarith only [hX],by linarith only [hY]⟩,
      ⟨by linarith only [hy.1,hX],hy.2.le⟩,hy.1.le⟩
  have hr₀ : (x,y) ∉ core 0 ×ˢ returnBand 0 := fun hh => hx₀ hh.1
  have hr₂ : (x,y) ∉ core 2 ×ˢ returnBand 2 := fun hh => hx₂ hh.1
  have hout : (x,y) ∉ outsideFirst ×ˢ Icc (87/100:ℝ) 1 := by
    rintro ⟨ho,_⟩
    rcases ho with ho | ho
    · exact ho.2 (mem_iUnion.mpr ⟨1,hx₁⟩)
    · linarith only [ho.1,hY]
  unfold CombDesign.density
  rw [indicator_of_mem hxy, Fin.sum_univ_three, Fin.sum_univ_three,
    indicator_of_not_mem hr₀, indicator_of_not_mem hr₂, indicator_of_not_mem hout]
  have hL : D.lateReturns.indicator (fun _ => (8/D.theta)*D.peakAt 2 x) y = 0 := by
    simp [indicator_apply,hq₂]
  have hF : (fillerReturns D).indicator (fun _ => D.filler*D.peakAt 0 x) y = 0 := by
    simp [indicator_apply,hq₀]
  rw [hL,hF]
  simp only [hb₀,hb₁,hb₂,zero_mul,one_mul,zero_add,add_zero]
  have hr : (core 1 ×ˢ returnBand 1).indicator (fun _ => (1:ℝ)) (x,y) =
      (returnBand 1).indicator (fun _ => (1:ℝ)) y := by
    simp [indicator_apply, hx₁]
  rw [hr]

private theorem middle_second_profile {D : CombDesign} (h : D.allowed) {x y : ℝ}
    (hx : x ∈ middleHalf) (hy : y ∈ Ioo 0 x) :
    D.density (y,x) = D.kappa * D.bumpAt 1 y := by
  obtain ⟨⟨hb₀,hb₁,hb₂⟩,_,_⟩ := middle_core_values h hx
  have hX := hx.1
  have hY := hx.2
  have hyx : (y,x) ∈ closedOrdered 0 1 :=
    ⟨⟨hy.1.le,by linarith only [hy.2,hY]⟩,⟨by linarith only [hX],by linarith only [hY]⟩,hy.2.le⟩
  have hr (i : Fin 3) : (y,x) ∉ core i ×ˢ returnBand i := fun hh =>
    (by linarith only [(band_bounds i).1,hh.2.1,hY])
  have hE : x ∉ D.earlyReturns := fun hh =>
    (by linarith only [((comb_return_sets h).2.2 (Or.inl hh)).1,hY])
  have hL : x ∉ D.lateReturns := fun hh =>
    (by linarith only [((comb_return_sets h).2.2 (Or.inr hh)).1,hY])
  have hF : x ∉ fillerReturns D := fun hh => (by linarith only [hh.1.1,hY])
  have hO : (y,x) ∉ outsideFirst ×ˢ Icc (87/100:ℝ) 1 := fun hh =>
    (by linarith only [hh.2.1,hY])
  unfold CombDesign.density
  rw [indicator_of_mem hyx, Finset.sum_eq_zero (fun i _ => indicator_of_not_mem (hr i) _),
    indicator_of_not_mem hE, indicator_of_not_mem hL, indicator_of_not_mem hF,
    indicator_of_not_mem hO, Fin.sum_univ_three]
  simp [hb₀,hb₁,hb₂]

private theorem integral_const_indicator_subset {S T : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ T) (c : ℝ) :
    (∫ y in T, S.indicator (fun _ => c) y) = c * volume.real S := by
  rw [setIntegral_indicator hS, inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, mul_comm]

private theorem middle_marginal_formulas {D : CombDesign} (h : D.allowed) {x : ℝ}
    (hx : x ∈ middleHalf) :
    firstVisitDensity 1 D.density x =
      D.kappa*(∫ y in Ioo x 1, D.bumpAt 1 y) + 2/100 +
      ((8/D.theta)*D.peakAt 1 x) * volume.real D.earlyReturns ∧
    secondVisitDensity 0 D.density x = D.kappa*(∫ y in Ioo 0 x, D.bumpAt 1 y) := by
  have hb := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc : Continuous (D.bumpAt 1) := hb.continuous.comp (continuous_id.sub continuous_const)
  let B := Ioo x (1:ℝ)
  let kB : ℝ → ℝ := fun y => D.kappa * D.bumpAt 1 y
  let kR := (returnBand 1).indicator (fun _ => (1:ℝ))
  let kE := D.earlyReturns.indicator (fun _ => (8/D.theta)*D.peakAt 1 x)
  have hX := hx.1
  have hY := hx.2
  have hRsub : returnBand 1 ⊆ B := fun _ hy =>
    ⟨by linarith only [(band_bounds 1).1,hy.1,hY],by linarith only [(band_bounds 1).2,hy.2]⟩
  have hEsub : D.earlyReturns ⊆ B := fun _ hy => by
    have hh := (comb_return_sets h).2.2 (Or.inl hy)
    exact ⟨by linarith only [hh.1,hY],by linarith only [hh.2]⟩
  have hR : MeasurableSet (returnBand 1) := measurableSet_Icc
  have hE := (comb_return_sets h).1
  have hBi : IntegrableOn kB B := (continuous_const.mul hc : Continuous kB).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hRi : IntegrableOn kR B :=
    ((integrableOn_const.2 (Or.inr measure_Icc_lt_top)).integrable_indicator hR).integrableOn
  have hEi : IntegrableOn kE B :=
    ((integrableOn_const.2 (Or.inr (measure_lt_top_of_subset
      (subset_union_left.trans (comb_return_sets h).2.2) measure_Icc_lt_top.ne))).integrable_indicator hE).integrableOn
  constructor
  · calc
      firstVisitDensity 1 D.density x = ∫ y in B, (kB+kR+kE) y :=
        setIntegral_congr_fun measurableSet_Ioo (fun y hy => middle_first_profile h hx hy)
      _ = _ := by
        rw [integral_add' (μ := volume.restrict B) (hBi.add hRi) hEi,
          integral_add' (μ := volume.restrict B) hBi hRi]
        dsimp [kB,kR,kE]
        rw [integral_const_mul, integral_const_indicator_subset hR hRsub,
          integral_const_indicator_subset hE hEsub]
        unfold returnBand
        rw [Real.volume_real_Icc_of_le (by norm_num)]
        ring
  · exact (setIntegral_congr_fun measurableSet_Ioo (fun y hy =>
      middle_second_profile h hx hy)).trans (integral_const_mul _ _)

private theorem middle_integrals_affine {D : CombDesign} (h : D.allowed) {x : ℝ}
    (hx : x ∈ middleHalf) :
    (∫ y in Ioo x 1, D.bumpAt 1 y) = 375/1000-x + (∫ y in Ioo (375/1000 : ℝ) 1, D.bumpAt 1 y) ∧
    (∫ y in Ioo 0 x, D.bumpAt 1 y) = (∫ y in Ioo (0 : ℝ) (325/1000), D.bumpAt 1 y) +
      (x-325/1000) := by
  have hc : Continuous (D.bumpAt 1) :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.1.continuous.comp (continuous_id.sub continuous_const)
  have hsplit {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
      (∫ y in Ioo a b, D.bumpAt 1 y) + (∫ y in Ioo b c, D.bumpAt 1 y) =
        ∫ y in Ioo a c, D.bumpAt 1 y := by
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) a b) (hc.intervalIntegrable (μ := volume) b c)
    rwa [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hbc,
      intervalIntegral.integral_of_le (hab.trans hbc), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hh
  have hflat {a b : ℝ} (hab : a ≤ b) (hsub : Ioo a b ⊆ middleHalf) :
      (∫ y in Ioo a b, D.bumpAt 1 y) = b-a := by
    rw [setIntegral_congr_fun measurableSet_Ioo
      (fun y hy => (middle_core_values h (hsub hy)).1.2.1), setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le hab]
  have hleft := hsplit hx.2.le (by norm_num : (375/1000:ℝ) ≤ 1)
  have hright := hsplit (by norm_num : (0:ℝ) ≤ 325/1000) hx.1.le
  rw [hflat hx.2.le (Ioo_subset_Ioo_left hx.1.le)] at hleft
  rw [hflat hx.1.le (Ioo_subset_Ioo_right hx.2.le)] at hright
  exact ⟨hleft.symm,hright.symm⟩

/-- Each target is in an open interval with positive smooth first and second densities. -/
theorem comb_marginals_smooth_positive {D : CombDesign} (h : D.allowed) {target : ℝ}
    (ht : target ∈ middleHalf) :
    ∃ s : Set ℝ, IsOpen s ∧ target ∈ s ∧
      ContDiffOn ℝ ∞ (firstVisitDensity 1 D.density) s ∧
      ContDiffOn ℝ ∞ (secondVisitDensity 0 D.density) s ∧
      (∀ x ∈ s, 0 < firstVisitDensity 1 D.density x ∧
        0 < secondVisitDensity 0 D.density x) := by
  let A := ∫ y in Ioo (375/1000 : ℝ) 1, D.bumpAt 1 y
  let B := ∫ y in Ioo (0 : ℝ) (325/1000), D.bumpAt 1 y
  let gT (x : ℝ) :=
    D.kappa*(375/1000-x+A) + 2/100 + ((8/D.theta)*D.peakAt 1 x)*volume.real D.earlyReturns
  let gU (x : ℝ) := D.kappa*(B+(x-325/1000))
  have hg (x : ℝ) (hx : x ∈ middleHalf) :
      firstVisitDensity 1 D.density x = gT x ∧ secondVisitDensity 0 D.density x = gU x := by
    obtain ⟨h₁,h₂⟩ := middle_marginal_formulas h hx
    obtain ⟨h₃,h₄⟩ := middle_integrals_affine h hx
    dsimp [gT,gU,A,B]
    rw [h₁,h₂,h₃,h₄]
    exact ⟨rfl,rfl⟩
  have hpeak := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpeak' : ContDiff ℝ ∞ (D.peakAt 1) :=
    hpeak.comp (contDiff_id.sub contDiff_const)
  have hT : ContDiff ℝ ∞ gT :=
    ((contDiff_const.mul ((contDiff_const.sub contDiff_id).add contDiff_const)).add
      contDiff_const).add ((contDiff_const.mul hpeak').mul contDiff_const)
  have hU : ContDiff ℝ ∞ gU :=
    contDiff_const.mul (contDiff_const.add (contDiff_id.sub contDiff_const))
  refine ⟨middleHalf,isOpen_Ioo,ht,hT.contDiffOn.congr (fun x hx => (hg x hx).1),
    hU.contDiffOn.congr (fun x hx => (hg x hx).2),fun x hx => ?_⟩
  have hκ := comb_kappa_pos h
  have hb := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB : 0 ≤ B := integral_nonneg fun u => (hb (u-coreStart 1)).1
  exact ⟨(by norm_num : (0:ℝ) < 2/100).trans_le
    (comb_first_core_floor h (middle_core_values h hx).2.2.2.1),
    (hg x hx).2.symm ▸ mul_pos hκ (add_pos_of_nonneg_of_pos hB (sub_pos.mpr hx.1))⟩

/-- The design assertions of Theorem 8, including its original visit law. -/
theorem comb_design_properties {D : CombDesign} (h : D.allowed) :
    (∃ strip > (0 : ℝ), ContDiffOn ℝ ∞ D.density (orderedStrip 0 1 strip)) ∧
    boundedOn D.density (closedOrdered 0 1) ∧ pooledFloor 0 1 D.density ∧
    IsProbabilityMeasure D.visitLaw ∧
    ∀ target ∈ Ioo (325/1000 : ℝ) (375/1000),
      0 < D.kappa ∧ D.density (target,target) = D.kappa ∧
      (∃ s : Set ℝ, IsOpen s ∧ target ∈ s ∧
        ContDiffOn ℝ ∞ (firstVisitDensity 1 D.density) s ∧
        ContDiffOn ℝ ∞ (secondVisitDensity 0 D.density) s ∧
        (∀ x ∈ s, 0 < firstVisitDensity 1 D.density x ∧
          0 < secondVisitDensity 0 D.density x)) := by
  obtain ⟨K,_,hK⟩ := comb_density_bounds h
  exact ⟨⟨7/100,by norm_num,comb_density_smooth_on_strip h⟩,
    ⟨K,fun p _ => (abs_of_nonneg (hK p).1).trans_le (hK p).2⟩,
    comb_pooled_floor h,comb_probability_design h,fun _ ht =>
      ⟨comb_kappa_pos h,comb_target_diagonal h ht,comb_marginals_smooth_positive h ht⟩⟩

#print axioms comb_pooled_floor
#print axioms comb_marginals_smooth_positive
#print axioms comb_design_properties

end GW.LEANFULLC
