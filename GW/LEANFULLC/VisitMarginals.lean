import GW.LEANFULLC.VisitRegularity

/-! The pooled visit density transforms with one Jacobian. -/

open ContinuousLinearMap Function MeasureTheory Set

namespace GW.LEANFULLC

noncomputable def firstVisitDensity (b : ℝ) (k : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in Ioo x b, k (x,u)

noncomputable def secondVisitDensity (a : ℝ) (k : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioo a x, k (t,x)

def pooledFloor (a b : ℝ) (k : ℝ × ℝ → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ᵐ x ∂volume.restrict (Ioo a b),
    c ≤ firstVisitDensity b k x + secondVisitDensity a k x

private theorem map_clock_Ioo_eq_volume {Q : ℝ ≃o ℝ} {a b : ℝ} (ha : Q 0 = a)
    (hb : Q 1 = b) {w : ℝ → ℝ} (hQ' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Q (w x) x)
    (hw : ∀ x, 0 ≤ w x) :
    ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (w x))).map Q =
      volume.restrict (Ioo a b) := by
  have hwabs (x : ℝ) : |w x| = w x := abs_of_nonneg (hw x)
  simpa only [det_one_smulRight, hwabs, Q.image_Ioo, ha, hb] using
    map_withDensity_abs_det_fderiv_eq_addHaar volume measurableSet_Ioo
      (fun x hx => (hQ' x hx).hasFDerivAt.hasFDerivWithinAt) Q.injective.injOn
      Q.continuous.measurable

/-- Exceptional physical rows also have measure zero on the probability scale. -/
theorem ae_comp_clock {Q : ℝ ≃o ℝ} {a b : ℝ} (ha : Q 0 = a) (hb : Q 1 = b)
    {w : ℝ → ℝ} (hw : Continuous w) (hQ' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Q (w x) x)
    (hwpos : ∀ x, 0 < w x) {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂volume.restrict (Ioo a b), P x) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), P (Q u) := by
  have hmap := map_clock_Ioo_eq_volume ha hb hQ' (fun x => (hwpos x).le)
  have hme : MeasurableEmbedding (Q : ℝ → ℝ) := Q.toHomeomorph.measurableEmbedding
  rw [← hmap, hme.ae_map_iff] at hP
  exact (ae_withDensity_iff hw.measurable.ennreal_ofReal).mp hP |>.mono
    (fun x hx => hx (ENNReal.ofReal_pos.mpr (hwpos x)).ne')

/-- The factor two comes from the convention for (R2). The physical sum
counts the two ordered endpoints. -/
theorem pooled_row_clock {a b : ℝ} {Q : ℝ ≃o ℝ} (ha : Q 0 = a) (hb : Q 1 = b)
    {f w : ℝ → ℝ} {k : ℝ × ℝ → ℝ}
    (hQ' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt Q (w x) x)
    (hw : ∀ x ∈ Icc (0 : ℝ) 1, w x = (f (Q x))⁻¹ ∧ 0 ≤ w x)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hk : IntegrableOn (fun t => k (sortVisits (t,Q u))) (Icc a b)) :
    pooledRowMass (reflectedQuantileDensity Q f k) u =
      2 * w u * (firstVisitDensity b k (Q u) + secondVisitDensity a k (Q u)) := by
  let g (t : ℝ) := k (sortVisits (t,Q u))
  have hab : a ≤ b := by rw [← ha, ← hb]; exact Q.monotone zero_le_one
  have hau : a < Q u := ha ▸ Q.strictMono hu.1
  have hub : Q u < b := hb ▸ Q.strictMono hu.2
  have hdu := (hw u (Ioo_subset_Icc_self hu)).1
  have hchange := integral_image_eq_integral_abs_deriv_smul
    (s := Icc (0 : ℝ) 1) measurableSet_Icc
    (fun x hx => (hQ' x hx).hasDerivWithinAt) Q.injective.injOn g
  rw [Q.image_Icc, ha, hb] at hchange
  have hintegral : (∫ x in Icc (0 : ℝ) 1, reflectedQuantileDensity Q f k (x,u)) =
      w u * ∫ t in Icc a b, g t := by
    rw [hchange, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    change reflectedQuantileDensity Q f k (x,u) = w u * (|w x| • g (Q x))
    rw [smul_eq_mul, abs_of_nonneg (hw x hx).2]
    simp only [reflectedQuantileDensity, Prod.map_apply, ← hdu, ← (hw x hx).1, g]
    ac_rfl
  have hg₁ : IntervalIntegrable g volume a (Q u) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hau.le).mpr
      (hk.mono_set (Icc_subset_Icc_right hub.le))
  have hg₂ : IntervalIntegrable g volume (Q u) b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hub.le).mpr
      (hk.mono_set (Icc_subset_Icc_left hau.le))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hg₁ hg₂
  rw [intervalIntegral.integral_of_le hau.le, intervalIntegral.integral_of_le hub.le,
    intervalIntegral.integral_of_le hab] at hsplit
  simp only [integral_Ioc_eq_integral_Ioo] at hsplit
  have hl : (∫ t in Ioo a (Q u), g t) = secondVisitDensity a k (Q u) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    rw [show g t = k (sortVisits (t,Q u)) from rfl, sortVisits_eq_self ht.2.le]
  have hr : (∫ t in Ioo (Q u) b, g t) = firstVisitDensity b k (Q u) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp [g, sortVisits, min_eq_right ht.1.le, max_eq_left ht.1.le]
  unfold pooledRowMass
  rw [hintegral, integral_Icc_eq_integral_Ioo, ← hsplit, hl, hr, ← mul_assoc,
    add_comm (secondVisitDensity a k (Q u)) (firstVisitDensity b k (Q u))]

#print axioms ae_comp_clock
#print axioms pooled_row_clock

end GW.LEANFULLC
