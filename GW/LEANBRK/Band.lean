import GW.LEANM1.Brackets

/-! The two oriented marginals of the marked band, including the affine Jacobian. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANBRK

open LEANG1 LEANMIX

/-- True selects the upper visit as the local visit. -/
def orient (upper : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if upper then p.swap else p

def visits (upper : Bool) (o : Observation) : ℝ × ℝ :=
  orient upper (visitPair o.1)

theorem measurable_visits (upper : Bool) : Measurable (visits upper) := by
  have hp := visitPair_embedding.measurable.comp
    (measurable_fst : Measurable (Prod.fst : Observation → _))
  cases upper
  · exact hp
  · exact measurable_swap.comp hp

def eligible (upper : Bool) (A B : Set ℝ) : Set Observation :=
  {o | o.2 = 1 ∧ visits upper o ∈ A ×ˢ B}

theorem measurable_eligible (upper : Bool) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : MeasurableSet (eligible upper A B) :=
  (measurableSet_eq_fun measurable_snd measurable_const).inter
    (measurable_visits upper (hA.prod hB))

private theorem marked_rectangle_le (μ : Measure (Schedule 1))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    (upper : Bool) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) {C : ℝ≥0∞}
    (hcap : ∀ p ∈ orderedTriangle 0 1, orient upper p ∈ A ×ˢ B →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ C) :
    observationLaw μ id (eligible upper A B) ≤ C * volume A * volume B := by
  classical
  let S := orient upper ⁻¹' (A ×ˢ B)
  have hS : MeasurableSet S := by
    cases upper
    · exact hA.prod hB
    · exact measurable_swap (hA.prod hB)
  let g := S.indicator (fun _ : ℝ × ℝ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hS
  rw [← Measure.restrict_apply_univ (s := eligible upper A B), ← mul_one
      (((observationLaw μ id).restrict (eligible upper A B)) univ), mul_comm _ 1,
    ← lintegral_const, ← lintegral_indicator (measurable_eligible upper hA hB)]
  have heq (o : Observation) :
      (eligible upper A B).indicator (fun _ => (1 : ℝ≥0∞)) o =
      if o.2 = 1 then g (visitPair o.1) else 0 := by
    by_cases hm : o.2 = 1 <;> simp [eligible, g, S, visits, indicator, hm]
  simp_rw [heq]
  rw [GW.LEANM1.middle_lintegral μ hJ hμ hg]
  have hT : MeasurableSet (orderedTriangle 0 1) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  calc
    _ ≤ ∫⁻ p : ℝ × ℝ, S.indicator (fun _ => C) p := by
      refine (lintegral_mono_ae ((ae_restrict_mem hT).mono ?_)).trans
        (lintegral_mono' Measure.restrict_le_self le_rfl)
      intro p hp
      by_cases h : p ∈ S
      · simpa [g, h] using hcap p hp h
      · simp [g, h]
    _ = _ := by
      rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
      cases upper
      · change C * volume (A ×ˢ B) = _
        rw [Measure.volume_eq_prod, Measure.prod_prod, mul_assoc]
      · have he : S = B ×ˢ A := by ext p; simp [S, orient, and_comm]
        rw [he, Measure.volume_eq_prod, Measure.prod_prod]
        ac_rfl

/-- Lebesgue measure on the partner interval has Jacobian equal to its length. -/
theorem map_affine_band (b w : ℝ) (hw : 0 < w) :
    ((volume : Measure ℝ).restrict (Icc b (b+w))).map (fun x => (x-b)/w) =
      ENNReal.ofReal w • (volume.restrict (Icc (0 : ℝ) 1)) := by
  let f := fun x : ℝ => (x-b)/w
  have hf : Measurable f := (measurable_id.sub_const b).div_const w
  have hpre : f ⁻¹' Icc 0 1 = Icc b (b+w) := by
    ext x
    change ((0 : ℝ) ≤ (x-b)/w ∧ (x-b)/w ≤ 1) ↔ b ≤ x ∧ x ≤ b+w
    rw [le_div_iff₀ hw, div_le_iff₀ hw, zero_mul, one_mul, sub_nonneg, sub_le_iff_le_add']
  have hfull : (volume : Measure ℝ).map f = ENNReal.ofReal w • volume := by
    have he : f = (fun x => w⁻¹ * x) ∘ (fun x => x + -b) := by
      ext x
      simp [f, sub_eq_add_neg, div_eq_inv_mul]
    have hmul : Measurable (fun x : ℝ => w⁻¹ * x) := measurable_const.mul measurable_id
    have hadd : Measurable (fun x : ℝ => x + -b) := measurable_id.add_const (-b)
    rw [he, ← Measure.map_map hmul hadd, map_add_right_eq_self,
      Real.map_volume_mul_left (inv_ne_zero hw.ne'), inv_inv, abs_of_pos hw]
  ext S hS
  rw [Measure.map_apply hf hS, Measure.restrict_apply (hf hS), ← hpre,
    ← preimage_inter, ← Measure.map_apply hf (hS.inter measurableSet_Icc),
    hfull, Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hS]

/-- Under either orientation the marked density cap gives the local marginal
and the normalized partner marginal with the same rectangular mass budget. -/
theorem marked_band_marginals (μ : Measure (Schedule 1))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    (upper : Bool) {a ℓ b w C : ℝ} (hℓ : 0 < ℓ) (hw : 0 < w) (hC : 0 ≤ C)
    (hcap : ∀ p ∈ orderedTriangle 0 1,
      orient upper p ∈ Icc a (a+ℓ) ×ˢ Icc b (b+w) →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal C) :
    let A := Icc a (a+ℓ)
    let B := Icc b (b+w)
    let P := (observationLaw μ id).restrict (eligible upper A B)
    (P.map (fun o => (visits upper o).1) ≤ ENNReal.ofReal (C*w) • volume) ∧
    (P.map (fun o => ((visits upper o).2-b)/w) ≤
      ENNReal.ofReal (C*ℓ*w) • (volume.restrict (Icc (0 : ℝ) 1))) := by
  intro A B P
  have hA : MeasurableSet A := measurableSet_Icc
  have hB : MeasurableSet B := measurableSet_Icc
  have hτ : Measurable (fun o => (visits upper o).1) :=
    measurable_fst.comp (measurable_visits upper)
  have hv : Measurable (fun o => (visits upper o).2) :=
    measurable_snd.comp (measurable_visits upper)
  have hAlen : volume A = ENNReal.ofReal ℓ := by simp [A, Real.volume_Icc]
  have hBlen : volume B = ENNReal.ofReal w := by simp [B, Real.volume_Icc]
  constructor
  · apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.map_apply hτ hS, Measure.restrict_apply (hτ hS),
      show (fun o => (visits upper o).1) ⁻¹' S ∩ eligible upper A B =
        eligible upper (S ∩ A) B by ext o; simp only [mem_inter_iff, mem_preimage,
          eligible, mem_setOf_eq, mem_prod]; tauto, Measure.smul_apply, smul_eq_mul]
    refine (marked_rectangle_le μ hJ hμ upper (hS.inter hA) hB
      (fun p ht hp => hcap p ht ⟨hp.1.2, hp.2⟩)).trans ?_
    rw [hBlen, ENNReal.ofReal_mul hC, mul_right_comm]
    exact mul_le_mul_left' (measure_mono inter_subset_left) _
  · have hraw : P.map (fun o => (visits upper o).2) ≤
        ENNReal.ofReal (C*ℓ) • (volume.restrict B) := by
      apply Measure.le_iff.mpr
      intro S hS
      rw [Measure.map_apply hv hS, Measure.restrict_apply (hv hS),
        show (fun o => (visits upper o).2) ⁻¹' S ∩ eligible upper A B =
          eligible upper A (S ∩ B) by ext o; simp only [mem_inter_iff, mem_preimage,
            eligible, mem_setOf_eq, mem_prod]; tauto,
        Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS]
      simpa only [hAlen, ENNReal.ofReal_mul hC] using
        marked_rectangle_le μ hJ hμ upper hA (hS.inter hB)
          (fun p ht hp => hcap p ht ⟨hp.1, hp.2.2⟩)
    have hf : Measurable (fun x : ℝ => (x-b)/w) :=
      (measurable_id.sub_const b).div_const w
    have hm := Measure.map_mono hraw hf
    rw [Measure.map_map hf hv, Measure.map_smul, map_affine_band b w hw, smul_smul,
      ← ENNReal.ofReal_mul (mul_nonneg hC hℓ.le)] at hm
    exact hm

#print axioms measurable_visits
#print axioms measurable_eligible
#print axioms map_affine_band
#print axioms marked_band_marginals

end GW.LEANBRK
