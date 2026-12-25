import GW.LEANFULLC.ShiftVersion

/-! Bound the displacement of one reflected physical row. The Jacobian
factors are handled after this estimate. -/

open Function MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

private abbrev unitInterval := Icc (0 : ℝ) 1

private theorem integral_union_le {g : ℝ → ℝ} {s t : Set ℝ} (ht : MeasurableSet t)
    (hs' : IntegrableOn g s) (ht' : IntegrableOn g t) (hg : ∀ x, 0 ≤ g x) :
    (∫ x in s ∪ t, g x) ≤ (∫ x in s, g x) + (∫ x in t, g x) := by
  rw [← diff_union_self, setIntegral_union disjoint_sdiff_self_left ht (hs'.mono_set diff_subset) ht']
  exact add_le_add_right (setIntegral_mono_set hs' (Filter.Eventually.of_forall hg)
    diff_subset.eventuallyLE) _

private theorem integral_le_of_volume_le {g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hi : IntegrableOn g s) {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hb : ∀ x ∈ s, g x ≤ B) (ha : volume s ≤ ENNReal.ofReal A) :
    (∫ x in s, g x) ≤ B * A := by
  have hfin : volume s < ⊤ := ha.trans_lt ENNReal.ofReal_lt_top
  calc
    _ ≤ ∫ _ in s, B := setIntegral_mono_on hi (integrableOn_const.2 (Or.inr hfin)) hs hb
    _ = B * volume.real s := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ B * A := mul_le_mul_of_nonneg_left (by
      rw [measureReal_def, ← ENNReal.toReal_ofReal hA]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ha) hB

set_option maxHeartbeats 1000000 in
/-- For one partner, two crossing bands have total length at most twice
the shift. The remaining starts use the strip modulus or the corresponding
outer section's variation. -/
theorem reflected_physical_row_shift {a b width : ℝ} (hwidth : 0 < width)
    {Q : ℝ ≃o ℝ} {L C γ : ℝ≥0} (hQ : LipschitzWith L Q)
    (hmap : MapsTo Q unitInterval (Icc a b)) {k k' : ℝ × ℝ → ℝ}
    (hk : HolderOnWith C γ k (orderedStrip a b width)) (hk' : Measurable k')
    (hstrip : EqOn k' k (orderedStrip a b width)) {B : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ p, |k' p| ≤ B) {v : ℝ} (hv : v ∈ unitInterval)
    (hleft : BoundedVariationOn (fun z => k (z,Q v)) (Icc a b ∩ Iio (Q v-width)))
    (hright : BoundedVariationOn (fun z => k (Q v,z)) (Icc a b ∩ Ioi (Q v+width)))
    (hverLeft : ∀ᵐ x ∂volume.restrict unitInterval, Q x < Q v → k' (Q x,Q v) = k (Q x,Q v))
    (hverRight : ∀ᵐ x ∂volume.restrict unitInterval, Q v < Q x → k' (Q v,Q x) = k (Q v,Q x))
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (∫ x in Icc (0 : ℝ) (1-t),
      |k' (sortVisits (Q (x+t), Q v)) - k' (sortVisits (Q x,Q v))|) ≤
      (C : ℝ) * ((L : ℝ) * t) ^ (γ : ℝ) + 4 * B * t +
      t * ((eVariationOn (fun z => k (z,Q v)) (Icc a b ∩ Iio (Q v-width))).toReal +
           (eVariationOn (fun z => k (Q v,z)) (Icc a b ∩ Ioi (Q v+width))).toReal) := by
  let S := Icc (0 : ℝ) (1-t)
  let p (x : ℝ) := sortVisits (Q x, Q v)
  let f (x : ℝ) := |k' (p (x+t)) - k' (p x)|
  let l := Q v-width
  let r := Q v+width
  let A := S ∩ {x | Q (x+t) < l}
  let D := S ∩ {x | r < Q x}
  let M := S ∩ {x | l ≤ Q x ∧ Q (x+t) ≤ r}
  let X (edge : ℝ) := S ∩ {x | Q x ≤ edge ∧ edge ≤ Q (x+t)}
  have hS : MeasurableSet S := measurableSet_Icc
  have hC₁ : Continuous fun x : ℝ => Q x := Q.continuous
  have hC₂ : Continuous fun x : ℝ => Q (x+t) := Q.continuous.comp (continuous_id.add continuous_const)
  have hA : MeasurableSet A := hS.inter (measurableSet_lt hC₂.measurable measurable_const)
  have hD : MeasurableSet D := hS.inter (measurableSet_lt measurable_const hC₁.measurable)
  have hM : MeasurableSet M := hS.inter ((measurableSet_le measurable_const hC₁.measurable).inter
    (measurableSet_le hC₂.measurable measurable_const))
  have hX (edge : ℝ) : MeasurableSet (X edge) :=
    hS.inter ((measurableSet_le hC₁.measurable measurable_const).inter
      (measurableSet_le measurable_const hC₂.measurable))
  have hmon (x : ℝ) : Q x ≤ Q (x+t) := Q.monotone (le_add_of_nonneg_right ht.le)
  have hunit (x : ℝ) (hx : x ∈ S) : x ∈ unitInterval ∧ x+t ∈ unitInterval :=
    ⟨⟨hx.1, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hp : Measurable p :=
    lipschitzWith_sortVisits.continuous.measurable.comp (hC₁.measurable.prodMk measurable_const)
  have hf : Measurable f := continuous_abs.measurable.comp
    (((hk'.comp hp).comp (measurable_id.add_const t)).sub (hk'.comp hp))
  have hfpos (x : ℝ) : 0 ≤ f x := abs_nonneg _
  have hfCap (x : ℝ) : f x ≤ 2 * B := by
    have H := (abs_sub (k' (p (x+t))) (k' (p x))).trans (add_le_add (hcap _) (hcap _))
    linarith [show f x ≤ B + B from H]
  have hfin : volume S < ⊤ := measure_Icc_lt_top
  have hconst : IntegrableOn (fun _ : ℝ => 2 * B) S := integrableOn_const.2 (Or.inr hfin)
  have hi : IntegrableOn f S := by
    apply hconst.mono' hf.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfpos x)]
      exact hfCap x
  have hMvol : volume M ≤ ENNReal.ofReal 1 := calc
    _ ≤ volume S := measure_mono inter_subset_left
    _ ≤ volume unitInterval := measure_mono fun x hx => (hunit x hx).1
    _ = _ := by simp [unitInterval]
  have hMbound (x : ℝ) (hx : x ∈ M) : f x ≤ (C : ℝ) * ((L : ℝ) * t) ^ (γ : ℝ) := by
    have hinside (z : ℝ) (hz : z ∈ unitInterval) (hl : l ≤ Q z) (hr : Q z ≤ r) :
        p z ∈ orderedStrip a b width := by
      refine ⟨sortVisits_mem ⟨hmap hz, hmap hv⟩, ?_⟩
      change (sortVisits (Q z,Q v)).2 - (sortVisits (Q z,Q v)).1 ≤ width
      rw [sortVisits_gap, abs_le]
      change -width ≤ Q v - Q z ∧ Q v - Q z ≤ width
      change Q v - width ≤ Q z at hl
      change Q z ≤ Q v + width at hr
      exact ⟨by linarith, by linarith⟩
    have h₁ := hinside x (hunit x hx.1).1 hx.2.1 ((hmon x).trans hx.2.2)
    have h₂ := hinside (x+t) (hunit x hx.1).2 (hx.2.1.trans (hmon x)) hx.2.2
    have hdist : dist (p (x+t)) (p x) ≤ (L : ℝ) * t := by
      have H := (lipschitzWith_sortVisits.dist_le_mul (Q (x+t), Q v) (Q x, Q v))
      simp only [NNReal.coe_one, one_mul, dist_prod_same_right] at H
      have H' := hQ.dist_le_mul (x+t) x
      rw [show dist (x+t) x = t by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht]] at H'
      exact H.trans H'
    dsimp only [f]
    rw [hstrip h₂, hstrip h₁, ← Real.dist_eq]
    exact (hk.dist_le h₂ h₁).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hdist γ.coe_nonneg) C.coe_nonneg)
  have hMi := integral_le_of_volume_le hM (hi.mono_set inter_subset_left) (by positivity)
    zero_le_one hMbound hMvol
  have hXi (edge : ℝ) : (∫ x in X edge, f x) ≤ 2 * B * t :=
    integral_le_of_volume_le (hX edge) (hi.mono_set inter_subset_left) (by positivity) ht.le
      (fun x _ => hfCap x) ((measure_mono inter_subset_right).trans (clock_boundary_crossing_le Q edge))
  have hAi : (∫ x in A, f x) ≤
      t * (eVariationOn (fun z => k (z,Q v)) (Icc a b ∩ Iio l)).toReal := by
    have hm₁ (x : ℝ) (hx : x ∈ A) : Q x ∈ Icc a b ∩ Iio l :=
      ⟨hmap (hunit x hx.1).1, (hmon x).trans_lt hx.2⟩
    have hm₂ (x : ℝ) (hx : x ∈ A) : Q (x+t) ∈ Icc a b ∩ Iio l :=
      ⟨hmap (hunit x hx.1).2, hx.2⟩
    have heq (x : ℝ) (hx : Q x < l) : p x = (Q x,Q v) := by
      apply sortVisits_eq_self
      change Q x ≤ Q v
      change Q x < Q v - width at hx
      linarith
    rw [setIntegral_congr_fun hA (show EqOn f (fun x => |k' (Q (x+t),Q v) - k' (Q x,Q v)|) A from
      fun x hx => by simp only [f, heq _ (hm₁ x hx).2, heq _ (hm₂ x hx).2])]
    exact section_shift_of_measurable_version (hk'.comp (measurable_id.prodMk measurable_const))
      hleft ht.le ht'.le hA inter_subset_left hm₁ hm₂
      (hverLeft.mono fun x hx hxS => hx (by
        have H : Q x < Q v - width := hxS.2
        linarith))
  have hDi : (∫ x in D, f x) ≤
      t * (eVariationOn (fun z => k (Q v,z)) (Icc a b ∩ Ioi r)).toReal := by
    have hm₁ (x : ℝ) (hx : x ∈ D) : Q x ∈ Icc a b ∩ Ioi r := ⟨hmap (hunit x hx.1).1, hx.2⟩
    have hm₂ (x : ℝ) (hx : x ∈ D) : Q (x+t) ∈ Icc a b ∩ Ioi r :=
      ⟨hmap (hunit x hx.1).2, hx.2.trans_le (hmon x)⟩
    have heq (x : ℝ) (hx : r < Q x) : p x = (Q v,Q x) := by
      change Q v + width < Q x at hx
      have H : Q v ≤ Q x := by linarith
      simp only [p, sortVisits, min_eq_right H, max_eq_left H]
    rw [setIntegral_congr_fun hD (show EqOn f (fun x => |k' (Q v,Q (x+t)) - k' (Q v,Q x)|) D from
      fun x hx => by simp only [f, heq _ (hm₁ x hx).2, heq _ (hm₂ x hx).2])]
    exact section_shift_of_measurable_version (hk'.comp (measurable_const.prodMk measurable_id))
      hright ht.le ht'.le hD inter_subset_left hm₁ hm₂
      (hverRight.mono fun x hx hxS => hx (by
        have H : Q v + width < Q x := hxS.2
        linarith))
  have hcover : S ⊆ (((A ∪ D) ∪ M) ∪ X l) ∪ X r := by
    intro x hx
    by_cases hl : Q x < l
    · by_cases H : Q (x+t) < l
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hx,H⟩)))
      · exact Or.inl (Or.inr ⟨hx, hl.le, le_of_not_gt H⟩)
    · by_cases hr : r < Q x
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, hr⟩)))
      · by_cases H : r < Q (x+t)
        · exact Or.inr ⟨hx, le_of_not_gt hr, H.le⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hx, le_of_not_gt hl, le_of_not_gt H⟩))
  have hback : (((A ∪ D) ∪ M) ∪ X l) ∪ X r ⊆ S :=
    union_subset (union_subset (union_subset (union_subset inter_subset_left inter_subset_left)
      inter_subset_left) inter_subset_left) inter_subset_left
  have hiA := hi.mono_set (inter_subset_left : A ⊆ S)
  have hiD := hi.mono_set (inter_subset_left : D ⊆ S)
  have hiM := hi.mono_set (inter_subset_left : M ⊆ S)
  have hiX (edge : ℝ) := hi.mono_set (inter_subset_left : X edge ⊆ S)
  have U₁ := integral_union_le hD hiA hiD hfpos
  have U₂ := integral_union_le hM (hiA.union hiD) hiM hfpos
  have U₃ := integral_union_le (hX l) ((hiA.union hiD).union hiM) (hiX l) hfpos
  have U₄ := integral_union_le (hX r) (((hiA.union hiD).union hiM).union (hiX l)) (hiX r) hfpos
  change (∫ x in S, f x) ≤ _
  rw [Subset.antisymm hcover hback]
  simp only [mul_one] at hMi
  linarith only [U₁, U₂, U₃, U₄, hAi, hDi, hMi, hXi l, hXi r]

#print axioms reflected_physical_row_shift

end GW.LEANFULLC
