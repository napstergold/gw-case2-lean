import GW.LEANFULLB.RemainingPrefix

/-! The variance bound for the remaining marks at a window away from
the two ends of the quantile interval. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)

noncomputable section

private theorem remaining_tail_square {s q : ℝ → ℝ} {a h d C : ℝ}
    (hqMeas : Measurable q)
    (hw : AEMeasurable (ENNReal.ofReal ∘ fun x => s x*q x) (volume.restrict (Ioo 0 1)))
    (hd : 0 < d) (hC : 0 ≤ C)
    (hq : ∀ t ∈ Ioc (a-2*h) (a+2*h), d ≤ q t)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, s t ≤ C) :
    (∫⁻ t, ENNReal.ofReal ((Ioc (a-2*h) (a+2*h)).indicator (fun x => 1/q x) t ^ 2)
      ∂densityOn (Ioo 0 1) (fun x => s x*q x)) ≤ ENNReal.ofReal (4*h*(C/d)) := by
  let I := Ioc (a-2*h) (a+2*h)
  let f := I.indicator (fun x => 1/q x)
  let g := I.indicator (fun _ => ENNReal.ofReal (C/d))
  change (∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂(volume.restrict (Ioo 0 1)).withDensity
    (ENNReal.ofReal ∘ fun x => s x*q x)) ≤ _
  have hpoint (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal (f t ^ 2) * ENNReal.ofReal (s t*q t) ≤ g t := by
    by_cases hi : t ∈ I
    · have hqt := hq t hi
      have hqpos := hd.trans_le hqt
      rw [show f t = 1/q t from indicator_of_mem hi _, show g t = ENNReal.ofReal (C/d) from indicator_of_mem hi _,
        ← ENNReal.ofReal_mul (sq_nonneg (1/q t))]
      apply ENNReal.ofReal_le_ofReal
      have heq : (1/q t)^2*(s t*q t) = s t/q t := by
        field_simp [hqpos.ne']
        ring
      rw [heq]
      exact (div_le_div_of_nonneg_right (hs t ht) hqpos.le).trans (div_le_div_of_nonneg_left hC hd hqt)
    · simp [f, g, indicator_of_not_mem hi]
  have hdom : Measurable fun t => ENNReal.ofReal (f t ^ 2) :=
    (((measurable_const.div hqMeas).indicator measurableSet_Ioc).pow_const 2).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw hdom.aemeasurable]
  calc
    _ ≤ ∫⁻ t, g t ∂volume.restrict (Ioo 0 1) := lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := volume)] with t ht
      change ENNReal.ofReal (s t*q t) * ENNReal.ofReal (f t ^ 2) ≤ g t
      rw [mul_comm]
      exact hpoint t ht)
    _ ≤ ∫⁻ t, g t ∂volume := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (4*h*(C/d)) := by
      rw [show g = I.indicator (fun _ => ENNReal.ofReal (C/d)) from rfl,
        lintegral_indicator measurableSet_Ioc, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Ioc, ← ENNReal.ofReal_mul (div_nonneg hC hd.le)]
      congr 1
      ring

/-- The tails cost order `n h` away from the endpoints. For the middle
marks the integral of the inverse gap costs `n h log (1/D)`. -/
theorem mixed_remaining_variance {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {a h D d C : ℝ} (hh : 0 ≤ h) (hD : 0 < D)
    (hD₁ : D ≤ 1) (hd : 0 < d) (hl : d ≤ a-2*h) (hu : a+2*h ≤ 1-d) (hC : 0 ≤ C)
    (hc₀ : ∀ t ∈ Ioo (0 : ℝ) 1, s₀ t ≤ C) (hc₁ : ∀ t ∈ Ioo (0 : ℝ) 1, s₁ t ≤ C)
    (hJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ C) (n : ℕ) :
    let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
    let ρ := (n : ℝ≥0∞) • P
    (∫ c in retainedCellEndpoint a h ⁻¹' Icc (a-2*h) (a+2*h),
      remainingCellWeight a h D c ^ 2 ∂ρ) ≤ n * (8*h*(C/d) + 8*C*h*Real.log (1/D)) := by
  dsimp only
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  let ρ := (n : ℝ≥0∞) • P
  let I := Ioc (a-2*h) (a+2*h)
  let f (x : Cell) := ENNReal.ofReal (remainingCellWeight a h D x ^ 2)
  let fmid (p : ℝ × ℝ) := ENNReal.ofReal (retainedWeight a h D 1 p ^ 2)
  let p₀ := densityOn (Ioo 0 1) (fun x => s₀ x*x)
  let p₁ := densityOn (Ioo 0 1) (fun x => s₁ x*(1-x))
  let pm := (volume.restrict (orderedTriangle 0 1)).withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (J p * (p.2-p.1)))
  let tag₀ : ℝ → Cell := Sum.inl
  let tag₁ : ℝ → Cell := fun x => Sum.inr (Sum.inr x)
  let tagm : ℝ × ℝ → Cell := fun p => Sum.inr (Sum.inl p)
  have hg := measurable_remainingCellWeight a h D
  have hf : Measurable f := (hg.pow_const 2).ennreal_ofReal
  have htag₀ : Measurable tag₀ := measurable_inl
  have htag₁ : Measurable tag₁ := measurable_inr.comp measurable_inr
  have htagm : Measurable tagm := measurable_inr.comp measurable_inl
  have h₀ (t : ℝ) (ht : t ∈ I) : d ≤ t := hl.trans ht.1.le
  have h₁ (t : ℝ) (ht : t ∈ I) : d ≤ 1-t := by linarith [hu, ht.2]
  have hs₀ := hμ.2.1.continuousOn.mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
  have hs₁ := hμ.2.2.1.continuousOn.mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
  have hw₀ : AEMeasurable (ENNReal.ofReal ∘ fun x => s₀ x*x) (volume.restrict (Ioo 0 1)) :=
    ((ENNReal.continuous_ofReal.continuousOn).comp (hs₀.mul continuous_id.continuousOn)
      (fun _ _ => mem_univ _)).aemeasurable measurableSet_Ioo
  have hw₁ : AEMeasurable (ENNReal.ofReal ∘ fun x => s₁ x*(1-x)) (volume.restrict (Ioo 0 1)) :=
    ((ENNReal.continuous_ofReal.continuousOn).comp
      (hs₁.mul (continuous_const.sub continuous_id).continuousOn)
      (fun _ _ => mem_univ _)).aemeasurable measurableSet_Ioo
  have hleft : (∫⁻ x, f (tag₀ x) ∂p₀) ≤ ENNReal.ofReal (4*h*(C/d)) :=
    remaining_tail_square measurable_id hw₀ hd hC h₀ hc₀
  have hright : (∫⁻ x, f (tag₁ x) ∂p₁) ≤ ENNReal.ofReal (4*h*(C/d)) := by
    have heq (x : ℝ) : f (tag₁ x) = ENNReal.ofReal ((I.indicator (fun t => 1/(1-t)) x)^2) := by
      change ENNReal.ofReal ((I.indicator (fun t => -(1/(1-t))) x)^2) = _
      by_cases hx : x ∈ I <;> simp [hx, indicator_of_mem, indicator_of_not_mem]
    simp_rw [heq]
    exact remaining_tail_square (measurable_const.sub measurable_id) hw₁ hd hC h₁ hc₁
  have hmiddle : (∫⁻ p, f (tagm p) ∂pm) ≤ ENNReal.ofReal (8*C*h*Real.log (1/D)) := by
    have hm := mixed_retained_square_budget hμ (a := a) (h := h) hD hD₁ hC (fun p hp _ => hJ p hp)
    have hscore (x : Cell) : ENNReal.ofReal (retainedCellWeight a h D 1 x ^ 2) =
        Sum.elim (fun _ => 0) (Sum.elim fmid (fun _ => 0)) x := by
      rcases x with t | p | t <;> simp [retainedCellWeight, fmid]
    simp_rw [hscore] at hm
    rw [mixed_middle_lintegral hμ ((measurable_retainedWeight a h D 1).pow_const 2).ennreal_ofReal] at hm
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (show 0 ≤ 4*h by positivity),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hm
    have hsize : 2*((4*h)*(C*Real.log (1/D))) = 8*C*h*Real.log (1/D) := by ring
    rw [hsize] at hm
    refine (lintegral_mono (fun p => ?_)).trans hm
    change ENNReal.ofReal (({p : ℝ × ℝ | D < p.2-p.1}.indicator (retainedWeight a h D 1) p)^2) ≤ fmid p
    by_cases hp : p ∈ {p : ℝ × ℝ | D < p.2-p.1}
    · simp only [indicator_of_mem hp, fmid, le_refl]
    · simp only [indicator_of_not_mem hp, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero, zero_le]
  have hlog : 0 ≤ Real.log (1/D) := Real.log_nonneg ((le_div_iff₀ hD).mpr (by simpa))
  have htot : (∫⁻ x, f x ∂P) ≤ ENNReal.ofReal (8*h*(C/d) + 8*C*h*Real.log (1/D)) := by
    have hsplit : P = p₀.map tag₀ + pm.map tagm + p₁.map tag₁ := mixed_marked_law hμ
    rw [hsplit, lintegral_add_measure, lintegral_add_measure, lintegral_map hf htag₀,
      lintegral_map hf htagm, lintegral_map hf htag₁]
    refine (add_le_add (add_le_add hleft hmiddle) hright).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  change (∫ x in retainedCellEndpoint a h ⁻¹' Icc (a-2*h) (a+2*h),
    remainingCellWeight a h D x ^ 2 ∂ρ) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (hg.pow_const 2).aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (show 0 ≤ (n : ℝ)*(8*h*(C/d) + 8*C*h*Real.log (1/D)) by positivity)]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
  change (∫⁻ x, f x ∂((n : ℝ≥0∞) • P)) ≤ _
  rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  exact mul_le_mul_left' htot _

#print axioms mixed_remaining_variance

end
end GW.LEANFULLB
