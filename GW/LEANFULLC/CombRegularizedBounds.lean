import GW.LEANFULLC.CombResolvent

/-! The inverse of (S10.4) has the bounds in (S10.6) on the actual core. -/

open MeasureTheory Set

namespace GW.LEANFULLC

noncomputable section

private theorem core_value_bound (i : Fin 3) {v : ℝ → ℝ}
    (hv : ContinuousOn v (core i)) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ x ∈ core i, |v x| ≤ V := by
  have hn : (core i).Nonempty := nonempty_Icc.mpr (by linarith)
  obtain ⟨x,_,hm⟩ := isCompact_Icc.exists_isMaxOn hn hv.abs
  exact ⟨|v x|,abs_nonneg _,fun _ hx => hm hx⟩

private theorem comb_regularized_difference_integrable {D : CombDesign} (h : D.allowed)
    (i : Fin 3) (removed : Set ℝ) {ε : ℝ} (hε : 0 < ε) {v : ℝ → ℝ} (hv : Continuous v) :
    Integrable (fun z : ℝ × ℝ => combRegularizedKernel D i removed ε z.1 z.2 *
      (v z.1-v z.2)) ((combCoreLaw i).prod (combCoreLaw i)) ∧
    ∀ x ∈ core i, Integrable (fun y => combRegularizedKernel D i removed ε x y *
      (v x-v y)) (combCoreLaw i) := by
  obtain ⟨M,hM⟩ := comb_regularized_kernel_bounds h i hε
  obtain ⟨V,_,hV⟩ := core_value_bound i hv.continuousOn
  have hm : Measurable (fun z : ℝ × ℝ =>
      combRegularizedKernel D i removed ε z.1 z.2 * (v z.1-v z.2)) :=
    (comb_regularized_kernel_measurable h i removed ε).mul
      ((hv.measurable.comp measurable_fst).sub (hv.measurable.comp measurable_snd))
  have hpair : ∀ᵐ z ∂(combCoreLaw i).prod (combCoreLaw i), z ∈ core i ×ˢ core i :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
      ((comb_core_ae i).mono fun _ hx => (comb_core_ae i).mono fun _ hy => ⟨hx,hy⟩)
  have hb (x y : ℝ) (hx : x ∈ core i) (hy : y ∈ core i) :
      ‖combRegularizedKernel D i removed ε x y * (v x-v y)‖ ≤ M*(V+V) := by
    have hK := hM removed x y hx hy
    have hK₀ := (by norm_num : (0:ℝ) ≤ 1/105).trans hK.1
    rw [norm_mul,Real.norm_of_nonneg hK₀,Real.norm_eq_abs]
    have hd : |v x-v y| ≤ |v x|+|v y| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (v x) 0 (v y)
    exact mul_le_mul hK.2 (hd.trans (add_le_add (hV x hx) (hV y hy)))
      (abs_nonneg _) (hK₀.trans hK.2)
  exact ⟨(integrable_const _).mono' hm.aestronglyMeasurable
    (hpair.mono fun _ hz => hb _ _ hz.1 hz.2),
      fun x hx => (integrable_const _).mono'
        (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((comb_core_ae i).mono fun y hy => hb x y hx hy)⟩

/-- The signed supremum bound has no integrated-score or smoothness
premise. It applies to every continuous solution of the actual
regularized equation. -/
theorem comb_regularized_inverse_maximum {D : CombDesign} (h : D.allowed) (i : Fin 3)
    (removed : Set ℝ) {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    {g v : ℝ → ℝ} (hg : ∀ x ∈ core i, |g x| ≤ A) (hv : ContinuousOn v (core i))
    (heq : ∀ x ∈ core i, g x = combRegularizedApply D i removed ε v x) :
    ∀ x ∈ core i, |v x| ≤ 50*A := by
  obtain ⟨M,hM⟩ := comb_regularized_kernel_bounds h i hε
  have hnon : ∀ x ∈ core i, ∀ y ∈ core i, 0 ≤ combRegularizedKernel D i removed ε x y :=
    fun x hx y hy => (by norm_num : (0:ℝ) ≤ 1/105).trans (hM removed x y hx hy).1
  have hn : (core i).Nonempty := nonempty_Icc.mpr (by linarith)
  have hbound := comb_inverse_maximum isCompact_Icc hn (comb_core_ae i)
    (by norm_num : (0:ℝ) < 1/50) hA (fun _ hx => comb_actual_core_row_margin h i removed hx)
    hg hv hnon heq
  exact fun x hx => (hbound x hx).trans_eq (by ring)

/-- The two constants in (S10.6) can be chosen independently of the
cutoff and of the positive regularization. -/
theorem comb_regularized_inverse_mass_minimum {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ c₂ > (0:ℝ), ∀ removed {ε : ℝ}, 0 < ε → ∀ {g v : ℝ → ℝ},
      (∀ x ∈ core i, 0 ≤ g x) → Continuous v →
      (∀ x ∈ core i, g x = combRegularizedApply D i removed ε v x) →
      (∀ x ∈ core i, 0 ≤ v x) ∧
      (∫ x, v x ∂combCoreLaw i) ≤ 50*(∫ x, g x ∂combCoreLaw i) ∧
      ∀ x ∈ core i, c₂*(∫ x, g x ∂combCoreLaw i) ≤ v x := by
  obtain ⟨R,hR⟩ := comb_core_margin_bounds h i
  have hn : (core i).Nonempty := nonempty_Icc.mpr (by linarith)
  obtain ⟨x,hx⟩ := hn
  have hR₀ : 0 < R := (by norm_num : (0:ℝ) < 1/50).trans_le
    ((hR ∅ x hx).1.trans (hR ∅ x hx).2)
  refine ⟨(1/105)/(R*(R+(1/105)*(combCoreLaw i).real univ)),by positivity,?_⟩
  intro removed ε hε g v hg hv heq
  have hvi : Integrable v (combCoreLaw i) := hv.continuousOn.integrableOn_Icc
  have hβvi : Integrable (fun x => combCoreMargin D i removed x*v x) (combCoreLaw i) :=
    ((comb_core_margin_continuous h i removed).mul hv.continuousOn).integrableOn_Icc
  obtain ⟨M,hM⟩ := comb_regularized_kernel_bounds h i hε
  obtain ⟨hprod,hrow⟩ := comb_regularized_difference_integrable h i removed hε hv
  obtain ⟨hnon,hmass,hmin⟩ := comb_inverse_mass_minimum isCompact_Icc
    (nonempty_Icc.mpr (by linarith)) (comb_core_ae i)
      (by norm_num : (0:ℝ) < 1/50) (by norm_num : (0:ℝ) < 1/105)
      (hR removed) hg hv.continuousOn hvi hβvi (fun x hx y hy => (hM removed x y hx hy).1)
      (fun x _ y _ => comb_regularized_kernel_symmetric D i removed ε x y)
      hprod hrow heq
  exact ⟨hnon,hmass.trans_eq (by ring),hmin⟩

open private actual_schur_measurable actual_schur_upper comb_weight_continuous
  comb_weight_bounds from GW.LEANFULLC.CombRegularized

/-- The difference form of the operator is exactly the three terms
displayed in (S10.4) at positive regularization. -/
theorem comb_regularized_row_form {D : CombDesign} (h : D.allowed) (i : Fin 3)
    (removed : Set ℝ) {ε : ℝ} (hε : 0 < ε) {v : ℝ → ℝ} (hv : Continuous v)
    {x : ℝ} (hx : x ∈ core i) :
    combRegularizedApply D i removed ε v x =
      combCoreDiagonal D i x*v x -
        (∫ y, combEliminatedKernel D i removed x y*v y ∂combCoreLaw i) +
        ∫ y, combCoreWeight D i x y*((v x-v y)/(|x-y|+ε)) ∂combCoreLaw i := by
  let K := combEliminatedKernel D i removed x
  let W := fun y => combCoreWeight D i x y*((v x-v y)/(|x-y|+ε))
  obtain ⟨M,hM⟩ := actual_schur_upper h i
  obtain ⟨A,_,hA⟩ := core_value_bound i hv.continuousOn
  have hm : Measurable K := (actual_schur_measurable h i removed).comp
    (measurable_const.prodMk measurable_id)
  have hKB (y : ℝ) (hy : y ∈ core i) : K y ∈ Icc 0 M :=
    ⟨(by norm_num : (0:ℝ) ≤ 1/105).trans (comb_actual_core_kernel_floor h i removed hx hy),
      hM removed x y hx hy⟩
  have hKi : Integrable K (combCoreLaw i) := (integrable_const M).mono'
    hm.aestronglyMeasurable ((comb_core_ae i).mono fun y hy =>
      (Real.norm_of_nonneg (hKB y hy).1).trans_le (hKB y hy).2)
  have hKvi : Integrable (fun y => K y*v y) (combCoreLaw i) := by
    refine (integrable_const (M*A)).mono' (hm.mul hv.measurable).aestronglyMeasurable ?_
    filter_upwards [comb_core_ae i] with y hy
    rw [norm_mul,Real.norm_of_nonneg (hKB y hy).1,Real.norm_eq_abs]
    exact mul_le_mul (hKB y hy).2 (hA y hy) (abs_nonneg _) ((hKB y hy).1.trans (hKB y hy).2)
  have hWi : Integrable W (combCoreLaw i) := by
    have hWm : Measurable W :=
      ((comb_weight_continuous h i).measurable.comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_const.sub hv.measurable).div
          ((measurable_const.sub measurable_id).abs.add measurable_const))
    refine (integrable_const (D.kappa*((A+A)/ε))).mono' hWm.aestronglyMeasurable ?_
    filter_upwards [comb_core_ae i] with y hy
    have hd : 0 < |x-y|+ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
    have hdiff : |v x-v y| ≤ A+A := by
      have ht : |v x-v y| ≤ |v x|+|v y| := by
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (v x) 0 (v y)
      exact ht.trans (add_le_add (hA x hx) (hA y hy))
    have hw := comb_weight_bounds h i x y
    change ‖combCoreWeight D i x y*((v x-v y)/(|x-y|+ε))‖ ≤ D.kappa*((A+A)/ε)
    rw [norm_mul,Real.norm_of_nonneg hw.1,Real.norm_eq_abs,abs_div,abs_of_pos hd]
    exact mul_le_mul hw.2
      ((div_le_div_of_nonneg_right hdiff hd.le).trans
        (div_le_div_of_nonneg_left ((abs_nonneg _).trans hdiff) hε
          (le_add_of_nonneg_left (abs_nonneg _))))
      (div_nonneg (abs_nonneg _) hd.le) (comb_kappa_pos h).le
  let ridge := fun y => combCoreWeight D i x y / (|x-y|+ε)
  have hridge : (fun y => ridge y*(v x-v y)) = W := by
    funext y
    dsimp [ridge,W]
    ring
  have hridgeInt : Integrable (fun y => ridge y*(v x-v y)) (combCoreLaw i) :=
    hridge.symm ▸ hWi
  have hrow := comb_core_row_form (combCoreDiagonal D i x) (v x) K ridge v hKi hKvi hridgeInt
  rw [hridge] at hrow
  exact hrow.symm

end

end GW.LEANFULLC
