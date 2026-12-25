import GW.LEANANN.Annular

/-! A true pin can exclude one band of annular scales. The band has
uniformly bounded length after changing to logarithmic radius. -/

open MeasureTheory Set

namespace GW.LEANFULLA

/-- In logarithmic radius the possible pin-crossing region is an
interval of length `log 2`. At the pin itself the region is empty. -/
theorem pinned_annular_band_eq (d : ℝ) (hd : 0 < d) :
    {t : ℝ | Real.exp (-t) ≤ d ∧ d ≤ 2 * Real.exp (-t)} =
      Icc (-Real.log d) (Real.log 2 - Real.log d) := by
  ext t
  have he := Real.exp_pos (-t)
  have hl := Real.log_le_log_iff he hd
  have hr := Real.log_le_log_iff hd (mul_pos (by norm_num : (0 : ℝ) < 2) he)
  rw [Real.log_exp] at hl
  rw [Real.log_mul (by norm_num) he.ne', Real.log_exp] at hr
  simp only [mem_setOf_eq, mem_Icc, ← hl, ← hr]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

/-- A bounded average contributes at most its bound times `log 2`
on the excluded radii of any logarithmic integration window. -/
theorem pinned_annular_band_bound {a b d K : ℝ} {f : ℝ → ℝ}
    (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc a b, |f t| ≤ K) :
    let bad := {t : ℝ | Real.exp (-t) ≤ d ∧ d ≤ 2 * Real.exp (-t)}
    |∫ t in Icc a b, bad.indicator f t| ≤ K * Real.log 2 := by
  dsimp only
  by_cases hd : 0 < d
  · rw [pinned_annular_band_eq d hd]
    let band := Icc (-Real.log d) (Real.log 2 - Real.log d)
    have hband : MeasurableSet band := measurableSet_Icc
    rw [integral_indicator hband, Measure.restrict_restrict hband]
    have hsub : band ∩ Icc a b ⊆ band := inter_subset_left
    have hfinite : volume (band ∩ Icc a b) ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top.ne) (measure_mono hsub)
    letI : IsFiniteMeasure (volume.restrict (band ∩ Icc a b)) :=
      ⟨by simpa using hfinite.lt_top⟩
    have hbound' : ∀ᵐ t ∂volume.restrict (band ∩ Icc a b), ‖f t‖ ≤ K :=
      (ae_restrict_mem (hband.inter measurableSet_Icc)).mono fun t ht => by
        simpa only [Real.norm_eq_abs] using hbound t ht.2
    have h := norm_integral_le_of_norm_le (integrable_const K) hbound'
    have hv : volume.real band = Real.log 2 := by
      dsimp [band]
      rw [Real.volume_real_Icc, sub_neg_eq_add, sub_add_cancel]
      exact max_eq_left (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    rw [Real.norm_eq_abs, integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
      mul_comm] at h
    exact h.trans (hv ▸ mul_le_mul_of_nonneg_left (measureReal_mono hsub measure_Icc_lt_top.ne) hK)
  · have he : {t : ℝ | Real.exp (-t) ≤ d ∧ d ≤ 2 * Real.exp (-t)} = ∅ := by
      ext t
      simp [not_le_of_gt ((le_of_not_gt hd).trans_lt (Real.exp_pos (-t)))]
    simp only [he, indicator_empty']
    change |∫ _ in Icc a b, (0 : ℝ)| ≤ _
    rw [integral_zero, abs_zero]
    exact mul_nonneg hK (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))

#print axioms pinned_annular_band_eq
#print axioms pinned_annular_band_bound

/-- The annular direction vanishes at the pin outside the one band. -/
theorem pinned_annular_test_zero {φ : ℝ → ℝ} (hφ : LEANANN.RadialBump φ) {d t : ℝ}
    (h : ¬(Real.exp (-t) ≤ d ∧ d ≤ 2 * Real.exp (-t))) :
    φ (d / Real.exp (-t)) = 0 := by
  have ht := Real.exp_pos (-t)
  apply hφ.zero_off_band
  by_cases hl : Real.exp (-t) ≤ d
  · exact Or.inr ((le_div_iff₀ ht).mpr (le_of_not_ge fun hr => h ⟨hl, hr⟩))
  · exact Or.inl ((div_le_iff₀ ht).mpr (by linarith [lt_of_not_ge hl]))

/-- The Volterra comparison allows the score equation to be absent
on the pin-crossing band. The transport bound still uses all radii. -/
theorem pinned_annular_propagation {a b d J C R B K : ℝ} {A E : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hA : ContinuousOn A (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hanchor : |A a| + R + K * Real.log 2 ≤ C) (hBC : B ≤ C)
    (hbound : ∀ t ∈ Icc a b, |2 * J * E t| ≤ K)
    (hscore : ∀ t ∈ Icc a b, ¬(Real.exp (-t) ≤ d ∧ d ≤ 2 * Real.exp (-t)) →
      |2 * J * t * E t - A t| ≤ B)
    (htransport : ∀ t ∈ Icc a b, |A t - A a - ∫ v in a..t, 2 * J * E v| ≤ R) :
    ∀ t ∈ Icc a b, |A t| ≤ C * (2 * t / a - 1) := by
  apply GW.volterra_comparison ha hab hA
  intro t ht
  let f (v : ℝ) := 2 * J * E v
  let bad := {v : ℝ | Real.exp (-v) ≤ d ∧ d ≤ 2 * Real.exp (-v)}
  let g (v : ℝ) := B / v + |A v| / v
  have hExp : Measurable (fun v : ℝ => Real.exp (-v)) :=
    Real.continuous_exp.measurable.comp measurable_neg
  have hb : MeasurableSet bad :=
    (measurableSet_le hExp measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.mul hExp))
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hpos (v : ℝ) (hv : v ∈ Icc a t) : 0 < v := ha.trans_le hv.1
  have hfI : ContinuousOn f (Icc a t) := continuousOn_const.mul (hE.mono hsub)
  have hg₁ : ContinuousOn (fun v => B / v) (Icc a t) :=
    continuousOn_const.div continuousOn_id (fun v hv => (hpos v hv).ne')
  have hg₂ : ContinuousOn (fun v => |A v| / v) (Icc a t) :=
    (hA.mono hsub).abs.div continuousOn_id (fun v hv => (hpos v hv).ne')
  have hi : IntegrableOn (bad.indicator (fun v => |f v|)) (Icc a t) :=
    (hfI.abs.integrableOn_Icc).indicator hb
  have hmajor : (∫ v in Icc a t, |f v|) ≤
      (∫ v in Icc a t, g v) + ∫ v in Icc a t, bad.indicator (fun v => |f v|) v := by
    rw [← integral_add (hg₁.add hg₂).integrableOn_Icc hi]
    apply setIntegral_mono_on hfI.abs.integrableOn_Icc ((hg₁.add hg₂).integrableOn_Icc.add hi)
      measurableSet_Icc
    intro v hv
    change |f v| ≤ g v + bad.indicator (fun v => |f v|) v
    by_cases hbv : v ∈ bad
    · rw [indicator_of_mem hbv]
      exact le_add_of_nonneg_left (add_nonneg (div_nonneg hB (hpos v hv).le)
        (div_nonneg (abs_nonneg _) (hpos v hv).le))
    · rw [indicator_of_not_mem hbv, add_zero]
      have hs := hscore v (hsub hv) hbv
      rw [show 2 * J * v * E v = f v * v by dsimp [f]; ring] at hs
      have htri : |f v * v| ≤ B + |A v| := calc
        _ = |f v * v - A v + A v| := by rw [sub_add_cancel]
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right hs _)
      rw [abs_mul, abs_of_pos (hpos v hv)] at htri
      rw [show g v = (B + |A v|)/v by simp only [g, add_div]]
      exact (le_div_iff₀ (hpos v hv)).mpr htri
  have hbad := pinned_annular_band_bound (a := a) (b := t) (d := d) (f := fun v => |f v|) hK
    (fun v hv => by simpa only [abs_abs] using hbound v (hsub hv))
  have hnorm : |∫ v in a..t, f v| ≤ ∫ v in Icc a t, |f v| := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm ht.1 (f := f) (μ := volume)
  have hcalc : (∫ v in Icc a t, g v) =
      B * Real.log (t/a) + ∫ v in a..t, |A v|/v := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
    change (∫ v in a..t, B/v + |A v|/v) = _
    rw [intervalIntegral.integral_add (hg₁.intervalIntegrable_of_Icc ht.1)
      (hg₂.intervalIntegrable_of_Icc ht.1)]
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    rw [integral_inv_of_pos ha (ha.trans_le ht.1)]
    simp only [div_eq_mul_inv]
  rw [hcalc] at hmajor
  have hterm : |A t| ≤ |A a| + R + |∫ v in a..t, f v| := by
    have h := htransport t ht
    change |A t - A a - ∫ v in a..t, f v| ≤ R at h
    calc
      _ = |(A t - A a - (∫ v in a..t, f v)) + (A a + ∫ v in a..t, f v)| := by
        congr 1
        ring
      _ ≤ _ := by
        have h₁ := abs_add_le (A t - A a - (∫ v in a..t, f v))
          (A a + ∫ v in a..t, f v)
        have h₂ := abs_add_le (A a) (∫ v in a..t, f v)
        linarith
  have hlog := Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa using ht.1))
  have hbad' : (∫ v in Icc a t, bad.indicator (fun v => |f v|) v) ≤ K * Real.log 2 :=
    (le_abs_self _).trans hbad
  linarith only [hterm, hnorm, hmajor, hbad', hanchor, mul_le_mul_of_nonneg_right hBC hlog,
    show C * (1 + Real.log (t / a)) = C + C * Real.log (t / a) by ring]

#print axioms pinned_annular_test_zero
#print axioms pinned_annular_propagation

/-- Pass the comparison back to the original radii, so that the
sharp radial transport can be used directly. -/
theorem pinned_annular_propagation_in_radius {a b d J C R B K : ℝ} {A E : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hA : ContinuousOn A (Ioi 0)) (hE : ContinuousOn E (Ioi 0))
    (hanchor : |A (Real.exp (-a))| + R + K * Real.log 2 ≤ C) (hBC : B ≤ C)
    (hbound : ∀ u ∈ Icc (Real.exp (-b)) (Real.exp (-a)), |2 * J * E u| ≤ K)
    (hscore : ∀ u ∈ Icc (Real.exp (-b)) (Real.exp (-a)), ¬(u ≤ d ∧ d ≤ 2 * u) →
      |2 * J * Real.log (1/u) * E u - A u| ≤ B)
    (htransport : ∀ u ∈ Icc (Real.exp (-b)) (Real.exp (-a)),
      |A u - A (Real.exp (-a)) - 2 * J * (∫ v in u..Real.exp (-a), E v/v)| ≤ R) :
    ∀ t ∈ Icc a b, |A (Real.exp (-t))| ≤ C * (2 * t / a - 1) := by
  let f (t : ℝ) := Real.exp (-t)
  have hf : Continuous f := Real.continuous_exp.comp continuous_neg
  have hfpos : MapsTo f (Icc a b) (Ioi 0) := fun t _ => Real.exp_pos (-t)
  have hmaps (t : ℝ) (ht : t ∈ Icc a b) : f t ∈ Icc (f b) (f a) :=
    ⟨Real.exp_le_exp.mpr (neg_le_neg ht.2), Real.exp_le_exp.mpr (neg_le_neg ht.1)⟩
  apply pinned_annular_propagation (d := d) ha hab hB hK
    (hA.comp hf.continuousOn hfpos) (hE.comp hf.continuousOn hfpos) hanchor hBC
  · exact fun t ht => hbound _ (hmaps t ht)
  · intro t ht hbad
    simpa only [Function.comp_apply, f, one_div, Real.log_inv, Real.log_exp, neg_neg] using
      hscore (f t) (hmaps t ht) hbad
  · intro t ht
    have h := htransport (f t) (hmaps t ht)
    change |A (f t) - A (f a) - 2 * J *
      (∫ v in Real.exp (-t)..Real.exp (-a), E v/v)| ≤ R at h
    rw [LEANANN.log_radius_substitution hE, ← intervalIntegral.integral_const_mul] at h
    exact h

#print axioms pinned_annular_propagation_in_radius

end GW.LEANFULLA
