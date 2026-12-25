import GW.LEANCEX2.Design

/-! The singular first-visit mass on prefixes through the target. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANCEX (explicitStripe explicitStripe_fst_map stripeWeight localBump)
open LEANCEX2 (stripeDensity stripe_support stripe_first_density_on_plateau stripe_normalizer_pos)
open private stripeDensity_measurable from GW.LEANCEX2.Design
open private localBump_weight_integrable from GW.LEANCEX.StripeLaw

/-- On the cutoff plateau the mass of a prefix splits into the two
one-sided integrals of the power density. -/
theorem stripe_prefix_mass {a l : ℝ}
    (ha : 0 ≤ a) (hal : a ≤ l) (ha₀ : a ≤ 1 / 16) (hl₀ : l - a ≤ 1 / 16) :
    explicitStripe (Prod.fst ⁻¹' Ioc (1 / 2 - a) (1 / 2 - a + l)) =
      ENNReal.ofReal (10 * (a ^ (1 / 10 : ℝ) + (l - a) ^ (1 / 10 : ℝ)) /
        (∫ x, stripeWeight localBump x)) := by
  let y : ℝ := 1 / 2
  let m := ∫ x, stripeWeight localBump x
  let f := fun t => stripeWeight localBump t / m
  let g := fun t : ℝ => t ^ (-(9 / 10) : ℝ)
  have h₀ : y - a ≤ y := by linarith
  have h₁ : y ≤ y - a + l := by linarith
  have hf₀ (t : ℝ) : 0 ≤ f t :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) localBump.nonneg)
      stripe_normalizer_pos.le
  have hf (v w : ℝ) : IntervalIntegrable f volume v w := (localBump_weight_integrable.div_const m).intervalIntegrable
  have hp (t : ℝ) (ht : t ∈ Icc (y - a) (y - a + l)) :
    f t = g |t - y| / m := by
    change 1 / 2 - a ≤ t ∧ t ≤ 1 / 2 - a + l at ht
    exact stripe_first_density_on_plateau (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hleft : (∫ t in y - a..y, f t) = (∫ t in (0 : ℝ)..a, g t) / m := by
    calc
      _ = ∫ t in y - a..y, g (y - t) / m := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le h₀] at ht
        rw [hp t ⟨ht.1, ht.2.trans h₁⟩, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
      _ = _ := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left,
          sub_self, sub_sub_cancel]
  have hright : (∫ t in y..(y - a + l), f t) = (∫ t in (0 : ℝ)..(l - a), g t) / m := by
    calc
      _ = ∫ t in y..(y - a + l), g (t - y) / m := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le h₁] at ht
        rw [hp t ⟨h₀.trans ht.1, ht.2⟩, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      _ = _ := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right, sub_self,
          show y - a + l - y = l - a by ring]
  have hpower (b : ℝ) : (∫ t in (0 : ℝ)..b, g t) = 10 * b ^ (1 / 10 : ℝ) := by
    dsimp [g]
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring
  rw [← Measure.map_apply measurable_fst measurableSet_Ioc, explicitStripe_fst_map,
    withDensity_apply _ measurableSet_Ioc]
  change (∫⁻ t in Ioc (y - a) (y - a + l), ENNReal.ofReal (f t)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (hf (y-a) (y-a+l)).1 (ae_of_all _ hf₀),
    ← intervalIntegral.integral_of_le (h₀.trans h₁),
    ← intervalIntegral.integral_add_adjacent_intervals (hf (y-a) y) (hf y (y-a+l)),
    hleft, hright, hpower, hpower]
  congr 1
  ring

/-- The local stripe mass on a prefix through the target is bounded by
a constant times `l^(1/10)`. -/
theorem stripe_prefix_mass_le {a l : ℝ}
    (ha : 0 ≤ a) (hal : a ≤ l) (ha₀ : a ≤ 1 / 16) (hl₀ : l - a ≤ 1 / 16) :
    explicitStripe (Prod.fst ⁻¹' Ioc (1 / 2 - a) (1 / 2 - a + l)) ≤
      ENNReal.ofReal (20 * l ^ (1 / 10 : ℝ) / (∫ x, stripeWeight localBump x)) := by
  rw [stripe_prefix_mass ha hal ha₀ hl₀]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ stripe_normalizer_pos.le
  have hleft := Real.rpow_le_rpow ha hal (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have hright := Real.rpow_le_rpow (sub_nonneg.mpr hal) (sub_le_self l ha)
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
  linarith only [hleft, hright]

/-- The right stripe's contribution to the raw oracle second moment.
The left and middle marks have scores `1/w` and `-1/(U-w)`.
The right mark has zero local score. -/
theorem stripe_prefix_second_moment {a l x : ℝ}
    (ha : 0 ≤ a) (hal : a ≤ l) (ha₀ : a ≤ 1 / 16) (hl₀ : l - a ≤ 1 / 16)
    (hx : x ∈ Icc (3 / 8) (1 / 2)) :
    let S := Prod.fst ⁻¹' Ioc (1 / 2 - a) (1 / 2 - a + l)
    let w := fun t : ℝ => (t + x) / 2
    (∫⁻ p in S, ENNReal.ofReal
        (p.1 * (1 / w p.1) ^ 2 + (p.2 - p.1) * (1 / (p.2 - w p.1)) ^ 2) ∂explicitStripe) ≤
      36 * ENNReal.ofReal (20 * l ^ (1 / 10 : ℝ) / (∫ x, stripeWeight localBump x)) := by
  dsimp only
  let S : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioc (1 / 2 - a) (1 / 2 - a + l)
  let w := fun t : ℝ => (t + x) / 2
  have hS : MeasurableSet S := measurable_fst measurableSet_Ioc
  have hsupport : ∀ᵐ p ∂explicitStripe, stripeDensity p ≠ 0 := by
    change ∀ᵐ p ∂(volume.prod volume).withDensity (fun p => ENNReal.ofReal (stripeDensity p)),
      stripeDensity p ≠ 0
    rw [ae_withDensity_iff stripeDensity_measurable.ennreal_ofReal]
    filter_upwards with p hp hz
    simp [hz] at hp
  calc
    _ ≤ ∫⁻ _ in S, (36 : ℝ≥0∞) ∂explicitStripe := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := explicitStripe) hS, ae_restrict_of_ae hsupport]
        with p hp hs
      change 1 / 2 - a < p.1 ∧ p.1 ≤ 1 / 2 - a + l at hp
      obtain ⟨ht, hgap, hu, hu₀⟩ := stripe_support hs
      have hw : 1 / 6 ≤ w p.1 := by dsimp [w]; linarith [hp.1, hx.1]
      have huw : 1 / 6 ≤ p.2 - w p.1 := by dsimp [w]; linarith [hp.2, hx.2]
      have hw₀ : 0 < w p.1 := (by norm_num : (0 : ℝ) < 1 / 6).trans_le hw
      have huw₀ : 0 < p.2 - w p.1 := (by norm_num : (0 : ℝ) < 1 / 6).trans_le huw
      have h₁ : 1 / w p.1 ≤ 6 := (div_le_iff₀ hw₀).mpr (by linarith)
      have h₂ : 1 / (p.2 - w p.1) ≤ 6 := (div_le_iff₀ huw₀).mpr (by linarith)
      have hbound : p.1 * (1 / w p.1) ^ 2 + (p.2 - p.1) * (1 / (p.2 - w p.1)) ^ 2 ≤ 36 := calc
        _ ≤ p.1 * 6 ^ 2 + (p.2 - p.1) * 6 ^ 2 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2)
              (by linarith [hp.1])
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2)
              (by linarith)
        _ ≤ 36 := by linarith
      exact (ENNReal.ofReal_le_ofReal hbound).trans_eq (by norm_num)
    _ = 36 * explicitStripe S := setLIntegral_const _ _
    _ ≤ _ := mul_le_mul_left' (stripe_prefix_mass_le ha hal ha₀ hl₀) _

#print axioms stripe_prefix_mass
#print axioms stripe_prefix_mass_le
#print axioms stripe_prefix_second_moment

end GW.LEANFULLB
