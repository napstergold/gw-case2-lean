import GW.LEANFULLB.FixedTruthShellMass
import GW.LEANL6.WeightedEvent
import GW.LEANL6.Multipliers

/-! The signed reciprocal that weights the true middle score in S15.3. -/

open MeasureTheory Set
open scoped Interval

namespace GW.LEANFULLB

/-- On a separated rectangle, a signed reciprocal has variation cost at
most `12 / D`. The sign is determined by the order of the two coordinates. -/
theorem fixed_truth_true_middle_reciprocal
    {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b c e D B : ℝ} {X Y : Ω → ℝ}
    (hD : 0 < D) (hab : a ≤ b) (hce : c ≤ e)
    (hb : b-a ≤ D) (he : e-c ≤ D) (hB : 0 ≤ B)
    (hsep : ∀ x ∈ Icc a b, ∀ y ∈ Icc c e, D ≤ |y-x|)
    (hX : Measurable X) (hY : Measurable Y)
    (hrX : ∀ z, X z ∈ Icc a b) (hrY : ∀ z, Y z ∈ Icc c e)
    (h0 : |μ.real univ - ν.real univ| ≤ B)
    (hx : ∀ t, |μ.real {z | t ≤ X z} - ν.real {z | t ≤ X z}| ≤ B)
    (hy : ∀ t, |μ.real {z | t ≤ Y z} - ν.real {z | t ≤ Y z}| ≤ B)
    (hxy : ∀ t : ℝ × ℝ,
      |μ.real {z | t.1 ≤ X z ∧ t.2 ≤ Y z} -
        ν.real {z | t.1 ≤ X z ∧ t.2 ≤ Y z}| ≤ B) :
    |(∫ z, 1/(X z-Y z) ∂μ) - (∫ z, 1/(X z-Y z) ∂ν)| ≤ (12/D)*B := by
  let w (x y : ℝ) := 1/(y-x)
  let wx (x y : ℝ) := 1/(y-x)^2
  let wy (x y : ℝ) := -1/(y-x)^2
  let wxy (x y : ℝ) := -2/(y-x)^3
  let wxy' (p : ℝ × ℝ) := wxy p.1 p.2
  have hgap {x y : ℝ} (hx' : x ∈ Icc a b) (hy' : y ∈ Icc c e) : y-x ≠ 0 := by
    intro h
    have h' := hsep x hx' y hy'
    rw [h, abs_zero] at h'
    exact not_le_of_gt hD h'
  have hcwx (y : ℝ) (hy' : y ∈ Icc c e) : ContinuousOn (fun x => wx x y) (Icc a b) :=
    continuousOn_const.div ((continuous_const.sub continuous_id).pow 2).continuousOn
      (fun _ hx' => pow_ne_zero _ (hgap hx' hy'))
  have hcwy : ContinuousOn (wy a) (Icc c e) :=
    continuousOn_const.div ((continuous_id.sub continuous_const).pow 2).continuousOn
      (fun _ hy' => pow_ne_zero _ (hgap (left_mem_Icc.mpr hab) hy'))
  have hcwxy (x : ℝ) (hx' : x ∈ Icc a b) : ContinuousOn (wxy x) (Icc c e) :=
    continuousOn_const.div ((continuous_id.sub continuous_const).pow 3).continuousOn
      (fun _ hy' => pow_ne_zero _ (hgap hx' hy'))
  have hcwxy' : ContinuousOn wxy' (Icc a b ×ˢ Icc c e) :=
    continuousOn_const.div ((continuous_snd.sub continuous_fst).pow 3).continuousOn
      (fun _ hp => pow_ne_zero _ (hgap hp.1 hp.2))
  have hixy : Integrable wxy' ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c e))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hcwxy'.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hcorner (x : ℝ) (hx' : x ∈ Icc a b) (y : ℝ) (hy' : y ∈ Icc c e) :
      w x y = w a c + (∫ u in a..x, wx u c) + (∫ v in c..y, wy a v) +
        (∫ u in a..x, ∫ v in c..y, wxy u v) := by
    have hsubx : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx'.2
    have hsuby : Icc c y ⊆ Icc c e := Icc_subset_Icc_right hy'.2
    have hi {f : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hf : ContinuousOn f (Icc p q)) :
        IntervalIntegrable f volume p q := hf.intervalIntegrable_of_Icc hpq
    have hderiv {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc c e) :
        HasDerivAt (fun z => w z v) (wx u v) u ∧
          HasDerivAt (w u) (wy u v) v ∧ HasDerivAt (wx u) (wxy u v) v := by
      simpa [w, wx, wy, wxy, neg_div] using
        LEANL6.remote_weight_partials (v := 0) (hasDerivAt_const u (1 : ℝ)) (hgap hu hv)
    exact LEANL6.fitted_corner_expansion hx'.1 hy'.1
      (fun u hu => (hderiv (hsubx hu) (left_mem_Icc.mpr hce)).1)
      (fun v hv => (hderiv (left_mem_Icc.mpr hab) (hsuby hv)).2.1)
      (fun u hu => (hderiv (hsubx hu) hy').1)
      (fun u hu v hv => (hderiv (hsubx hu) (hsuby hv)).2.2)
      (hi hx'.1 ((hcwx c (left_mem_Icc.mpr hce)).mono hsubx))
      (hi hy'.1 (hcwy.mono hsuby))
      (hi hx'.1 ((hcwx y hy').mono hsubx))
      (fun u hu => hi hy'.1 ((hcwxy u (hsubx hu)).mono hsuby))
  have hmult (x : ℝ) (hx' : x ∈ Icc a b) (y : ℝ) (hy' : y ∈ Icc c e) :
      |w x y| ≤ 3/D ∧ |wx x y| ≤ 3/(D*D) ∧
        |wy x y| ≤ 3/D^2 ∧ |wxy x y| ≤ 3/(D*D^2) := by
    simpa [w, wx, wy, wxy, neg_div] using
      LEANL6.signed_remote_weight_envelope hD le_rfl (hsep x hx' y hy')
        (zero_le_one' ℝ) (u := 1) (v := 0) (by norm_num) (by simpa using (show 0 ≤ 1/D by positivity))
  have hv := LEANL6.fitted_range_multiplier (s := D) (d := D) (A := 1) (B := 1)
    (K := 3) hD hD (by norm_num) (by norm_num) hab hce
    (by simpa only [one_mul] using hb) (by simpa only [one_mul] using he)
    (hmult a (left_mem_Icc.mpr hab) c (left_mem_Icc.mpr hce)).1
    (fun x hx' => (hmult x hx' c (left_mem_Icc.mpr hce)).2.1)
    (fun y hy' => (hmult a (left_mem_Icc.mpr hab) y hy').2.2.1)
    (fun x hx' y hy' => (hmult x hx' y hy').2.2.2)
  have hi₁ := ((hcwx c (left_mem_Icc.mpr hce)).integrableOn_compact (μ := volume) isCompact_Icc).mono_set
    Ioc_subset_Icc_self
  have hi₂ := (hcwy.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hm₁ : Measurable (fun x => wx x c) :=
    measurable_const.div ((measurable_const.sub measurable_id).pow_const 2)
  have hm₂ : Measurable (wy a) :=
    measurable_const.div ((measurable_id.sub measurable_const).pow_const 2)
  have hm₁₂ : Measurable wxy' :=
    measurable_const.div ((measurable_snd.sub measurable_fst).pow_const 3)
  have hw := LEANL6.fitted_weight_event μ ν hX hY hrX hrY hm₁ hm₂ hm₁₂ hi₁ hi₂ hixy
    (fun z => hcorner (X z) (hrX z) (Y z) (hrY z)) h0 hx hy hxy
  rw [integral_prod _ hixy.abs] at hw
  simp only [wxy', ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hce] at hw
  have hv' : _ ≤ 12/D := hv.trans_eq (by norm_num)
  have heq (z : Ω) : 1/(X z-Y z) = -w (X z) (Y z) := by
    rw [show X z - Y z = -(Y z-X z) by ring, div_neg]
  simp_rw [heq]
  rw [integral_neg, integral_neg, neg_sub_neg, abs_sub_comm]
  rw [mul_comm]
  exact hw.trans (mul_le_mul_of_nonneg_left hv' hB)

#print axioms fixed_truth_true_middle_reciprocal

end GW.LEANFULLB
