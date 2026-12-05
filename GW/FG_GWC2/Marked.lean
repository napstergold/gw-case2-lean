import GW.FG_GWC2.Abstract
import GW.LEANH1.Sampling

/-! Marked-law dominations in both orientations, and the band chain on the
actual sampling law.

A middle row carries the visit pair `(t,u)`, `t < u`.  In the *plus*
orientation the lower visit is local and the upper visit is the partner; in
the *minus* orientation the roles are exchanged.  On a rectangle of visit
pairs with density cap `c`, the eligible law is dominated by `c` times
Lebesgue measure on the rectangle; both marginals follow, and the masked
decoded chain applies with eligible mass `c * ℓ * Λ`. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.FG_GWC2

open GW.LEANEMP (centeredCount)
open LEANG1 LEANMIX

noncomputable section

/-- The visit pair of an observation. -/
def pair (o : Observation) : ℝ × ℝ := visitPair o.1

theorem measurable_pair : Measurable pair :=
  visitPair_embedding.measurable.comp measurable_fst

/-- Middle rows whose visit pair lies in a rectangle. -/
def rows (A₁ A₂ : Set ℝ) : Set Observation := {o | o.2 = 1 ∧ pair o ∈ A₁ ×ˢ A₂}

theorem measurableSet_rows {A₁ A₂ : Set ℝ} (h₁ : MeasurableSet A₁)
    (h₂ : MeasurableSet A₂) : MeasurableSet (rows A₁ A₂) :=
  (measurableSet_eq_fun measurable_snd measurable_const).inter
    (measurable_pair (h₁.prod h₂))

/-- The joint law of the visit pair on the eligible rows of a rectangle is
dominated by the density cap times Lebesgue measure on that rectangle. -/
theorem rectangle_domination (μ : Measure (Schedule 1))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {A₁ A₂ : Set ℝ} (h₁ : MeasurableSet A₁) (h₂ : MeasurableSet A₂)
    {C : ℝ≥0∞} (hcap : ∀ p ∈ A₁ ×ˢ A₂, p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ C)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (observationLaw μ id) (pair ⁻¹' S ∩ rows A₁ A₂) ≤ C * volume (S ∩ A₁ ×ˢ A₂) := by
  have hR : MeasurableSet (A₁ ×ˢ A₂) := h₁.prod h₂
  have hE := measurableSet_rows h₁ h₂
  have hset : MeasurableSet (pair ⁻¹' S ∩ rows A₁ A₂) := (measurable_pair hS).inter hE
  have hSR : MeasurableSet (S ∩ A₁ ×ˢ A₂) := hS.inter hR
  rw [← lintegral_indicator_one hset]
  have heq : ∀ o : Observation,
      (pair ⁻¹' S ∩ rows A₁ A₂).indicator (1 : Observation → ℝ≥0∞) o =
        if o.2 = 1 then (S ∩ A₁ ×ˢ A₂).indicator (1 : ℝ × ℝ → ℝ≥0∞) (visitPair o.1)
        else 0 := by
    intro o
    by_cases hi : o.2 = 1
    · by_cases hb : visitPair o.1 ∈ S ∩ A₁ ×ˢ A₂
      · rw [if_pos hi, indicator_of_mem hb,
          indicator_of_mem (show o ∈ pair ⁻¹' S ∩ rows A₁ A₂ from ⟨hb.1, hi, hb.2⟩)]
        rfl
      · rw [if_pos hi, indicator_of_not_mem hb, indicator_of_not_mem]
        exact fun ho => hb ⟨ho.1, ho.2.2⟩
    · rw [if_neg hi, indicator_of_not_mem]
      exact fun ho => hi ho.2.1
  simp_rw [heq]
  rw [LEANM1.middle_lintegral μ hJ hμ (g := (S ∩ A₁ ×ˢ A₂).indicator 1)
    (measurable_one.indicator hSR)]
  have hT : MeasurableSet (orderedTriangle 0 1) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter
        (measurableSet_lt measurable_fst measurable_snd))
  calc (∫⁻ p in orderedTriangle 0 1, ENNReal.ofReal (J p) *
        (ENNReal.ofReal (p.2 - p.1) * (S ∩ A₁ ×ˢ A₂).indicator 1 p))
      ≤ ∫⁻ p : ℝ × ℝ, C * (S ∩ A₁ ×ˢ A₂).indicator 1 p := by
        refine (lintegral_mono_ae ((ae_restrict_mem hT).mono ?_)).trans
          (lintegral_mono' Measure.restrict_le_self le_rfl)
        intro p htri
        by_cases hp : p ∈ S ∩ A₁ ×ˢ A₂
        · simp only [indicator_of_mem hp, Pi.one_apply, mul_one]
          exact hcap p hp.2 htri
        · simp [indicator_of_not_mem hp]
    _ = C * volume (S ∩ A₁ ×ˢ A₂) := by
        rw [lintegral_const_mul _ (measurable_one.indicator hSR),
          lintegral_indicator_one hSR]

/-- Product form of the rectangle domination. -/
theorem rows_product_mass (μ : Measure (Schedule 1))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {A₁ A₂ : Set ℝ} (h₁ : MeasurableSet A₁) (h₂ : MeasurableSet A₂)
    {C : ℝ≥0∞} (hcap : ∀ p ∈ A₁ ×ˢ A₂, p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ C)
    {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) :
    (observationLaw μ id) (pair ⁻¹' (S₁ ×ˢ S₂) ∩ rows A₁ A₂) ≤
      C * (volume (S₁ ∩ A₁) * volume (S₂ ∩ A₂)) := by
  refine (rectangle_domination μ hJ hμ h₁ h₂ hcap (hS₁.prod hS₂)).trans_eq ?_
  rw [Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod]

/-- Lebesgue measure of an affine preimage. -/
theorem volume_preimage_affine {β Λ : ℝ} (hΛ : 0 < Λ) (S : Set ℝ) :
    volume ((fun q : ℝ => (q - β)/Λ) ⁻¹' S) = ENNReal.ofReal Λ * volume S := by
  have h1 : (fun q : ℝ => (q - β)/Λ) = (fun q => Λ⁻¹ * q) ∘ (fun q => q + (-β)) := by
    ext q
    simp only [Function.comp_apply]
    ring
  rw [h1, Set.preimage_comp, measure_preimage_add_right,
    Real.volume_preimage_mul_left (inv_ne_zero hΛ.ne')]
  rw [inv_inv, abs_of_pos hΛ]

/-- **Band chain, plus orientation** (lower visit local, upper visit partner). -/
theorem band_chain_plus (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {a₀ ℓ β Λ c w₀ : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hc : 0 < c) (hw₀ : 1/2 ≤ w₀)
    {B : Set ℝ} (hB : MeasurableSet B) (hBsub : B ⊆ Icc β (β + Λ))
    (hcap : ∀ p ∈ Ioc a₀ (a₀ + ℓ) ×ˢ B, p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal c)
    {n : ℕ} (hn : 0 < n) {ι : Type*}
    (D : Observation → ℝ → ℝ) (hD : Measurable (fun p : Observation × ℝ => D p.1 p.2))
    (hLip : ∀ o ∈ rows (Ioc a₀ (a₀ + ℓ)) B, ∀ a b, a ≤ b →
      0 ≤ D o b - D o a ∧ D o b - D o a ≤ w₀ * (b - a))
    (hBound : ∀ o ∈ rows (Ioc a₀ (a₀ + ℓ)) B, ∀ a, |D o a| ≤ 1/2)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Monotone (f i))
    (hf01 : ∀ i t, f i t ∈ Icc (0 : ℝ) 1)
    (s t : ι → ℝ) (hcuts : ∀ i, a₀ ≤ s i ∧ s i ≤ t i ∧ t i ≤ a₀ + ℓ)
    {z : ℝ} (hz : 0 < z) :
    ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ENNReal.ofReal (6 * Real.exp (-z)) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun j => w j)
            ((rows (Ioc a₀ (a₀ + ℓ)) B ∩
                (fun o => (pair o).1) ⁻¹' Ioc (s i) (t i)).indicator
              (fun o => D o (f i (((pair o).2 - β)/Λ))))| ≤
          45 * Real.sqrt (n * (c*ℓ*Λ/2) * (z + 9 * (360 * w₀ + 18) + 1)) +
            4 * (z + (360 * w₀ + 18)) := by
  haveI := observationLaw_probability μ validCDF_id
  haveI := sampleLaw_probability μ validCDF_id n
  obtain ⟨hind, hlaw⟩ := LEANH1.sample_iid μ n
  have hI : MeasurableSet (Ioc a₀ (a₀ + ℓ)) := measurableSet_Ioc
  have hE := measurableSet_rows hI hB
  have hτ : Measurable (fun o => (pair o).1) := measurable_fst.comp measurable_pair
  have hπ : Measurable (fun o => (pair o).2) := measurable_snd.comp measurable_pair
  have hσ : Measurable (fun o => ((pair o).2 - β)/Λ) := (hπ.sub_const β).div_const Λ
  have hvolI : volume (Ioc a₀ (a₀ + ℓ)) = ENNReal.ofReal ℓ := by
    rw [Real.volume_Ioc]; congr 1; ring
  have hvolB : volume B ≤ ENNReal.ofReal Λ := by
    refine (measure_mono hBsub).trans_eq ?_
    rw [Real.volume_Icc]; congr 1; ring
  have hτdom : ((observationLaw μ id).restrict (rows (Ioc a₀ (a₀ + ℓ)) B)).map
      (fun o => (pair o).1) ≤ ENNReal.ofReal (c*ℓ*Λ / ℓ) • volume := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.map_apply hτ hS, Measure.restrict_apply (hτ hS), Measure.smul_apply,
      smul_eq_mul]
    have hpre : (fun o => (pair o).1) ⁻¹' S = pair ⁻¹' (S ×ˢ univ) := by
      ext o; simp
    rw [hpre]
    refine (rows_product_mass μ hJ hμ hI hB hcap hS MeasurableSet.univ).trans ?_
    have he : c*ℓ*Λ / ℓ = c * Λ := by field_simp; ring
    rw [he, ENNReal.ofReal_mul hc.le, mul_assoc]
    refine mul_le_mul_left' ?_ _
    rw [mul_comm]
    exact mul_le_mul' ((measure_mono Set.inter_subset_right).trans hvolB)
      (measure_mono Set.inter_subset_left)
  have hσdom : ((observationLaw μ id).restrict (rows (Ioc a₀ (a₀ + ℓ)) B)).map
      (fun o => ((pair o).2 - β)/Λ) ≤
        ENNReal.ofReal (c*ℓ*Λ) • (volume.restrict (Icc (0 : ℝ) 1)) := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.map_apply hσ hS, Measure.restrict_apply (hσ hS), Measure.smul_apply,
      smul_eq_mul, Measure.restrict_apply hS]
    let T : ℝ → ℝ := fun q => (q - β)/Λ
    have hT : Measurable T := (measurable_id.sub_const β).div_const Λ
    have hpre : (fun o => ((pair o).2 - β)/Λ) ⁻¹' S = pair ⁻¹' (univ ×ˢ (T ⁻¹' S)) := by
      ext o; simp [T]
    rw [hpre]
    refine (rows_product_mass μ hJ hμ hI hB hcap MeasurableSet.univ (hT hS)).trans ?_
    have hsub : T ⁻¹' S ∩ B ⊆ T ⁻¹' (S ∩ Icc 0 1) := by
      intro q hq
      have hqB := hBsub hq.2
      refine ⟨hq.1, ?_, ?_⟩
      · exact div_nonneg (by linarith [hqB.1]) hΛ.le
      · rw [div_le_one hΛ]; linarith [hqB.2]
    have hvol : volume (T ⁻¹' S ∩ B) ≤ ENNReal.ofReal Λ * volume (S ∩ Icc 0 1) :=
      (measure_mono hsub).trans_eq (volume_preimage_affine hΛ _)
    rw [Set.univ_inter, hvolI, mul_assoc c ℓ Λ, ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_mul hℓ.le, mul_assoc, mul_assoc]
    exact mul_le_mul_left' (mul_le_mul_left' hvol _) _
  exact masked_decoded_chain (sampleLaw μ id n) (observationLaw μ id)
    (sample := fun i w => w i) (fun i => measurable_pi_apply i) hind hlaw hn hE hτ hσ
    (M := c*ℓ*Λ) (by positivity) hℓ hw₀ hτdom hσdom D hD hLip hBound f hf hf01 s t hcuts hz

/-- **Band chain, minus orientation** (upper visit local, lower visit partner). -/
theorem band_chain_minus (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {a₀ ℓ β Λ c w₀ : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hc : 0 < c) (hw₀ : 1/2 ≤ w₀)
    {B : Set ℝ} (hB : MeasurableSet B) (hBsub : B ⊆ Icc β (β + Λ))
    (hcap : ∀ p ∈ B ×ˢ Ioc a₀ (a₀ + ℓ), p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal c)
    {n : ℕ} (hn : 0 < n) {ι : Type*}
    (D : Observation → ℝ → ℝ) (hD : Measurable (fun p : Observation × ℝ => D p.1 p.2))
    (hLip : ∀ o ∈ rows B (Ioc a₀ (a₀ + ℓ)), ∀ a b, a ≤ b →
      0 ≤ D o b - D o a ∧ D o b - D o a ≤ w₀ * (b - a))
    (hBound : ∀ o ∈ rows B (Ioc a₀ (a₀ + ℓ)), ∀ a, |D o a| ≤ 1/2)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Monotone (f i))
    (hf01 : ∀ i t, f i t ∈ Icc (0 : ℝ) 1)
    (s t : ι → ℝ) (hcuts : ∀ i, a₀ ≤ s i ∧ s i ≤ t i ∧ t i ≤ a₀ + ℓ)
    {z : ℝ} (hz : 0 < z) :
    ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ENNReal.ofReal (6 * Real.exp (-z)) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun j => w j)
            ((rows B (Ioc a₀ (a₀ + ℓ)) ∩
                (fun o => (pair o).2) ⁻¹' Ioc (s i) (t i)).indicator
              (fun o => D o (f i (((pair o).1 - β)/Λ))))| ≤
          45 * Real.sqrt (n * (c*ℓ*Λ/2) * (z + 9 * (360 * w₀ + 18) + 1)) +
            4 * (z + (360 * w₀ + 18)) := by
  haveI := observationLaw_probability μ validCDF_id
  haveI := sampleLaw_probability μ validCDF_id n
  obtain ⟨hind, hlaw⟩ := LEANH1.sample_iid μ n
  have hI : MeasurableSet (Ioc a₀ (a₀ + ℓ)) := measurableSet_Ioc
  have hE := measurableSet_rows hB hI
  have hτ : Measurable (fun o => (pair o).2) := measurable_snd.comp measurable_pair
  have hπ : Measurable (fun o => (pair o).1) := measurable_fst.comp measurable_pair
  have hσ : Measurable (fun o => ((pair o).1 - β)/Λ) := (hπ.sub_const β).div_const Λ
  have hvolI : volume (Ioc a₀ (a₀ + ℓ)) = ENNReal.ofReal ℓ := by
    rw [Real.volume_Ioc]; congr 1; ring
  have hvolB : volume B ≤ ENNReal.ofReal Λ := by
    refine (measure_mono hBsub).trans_eq ?_
    rw [Real.volume_Icc]; congr 1; ring
  have hτdom : ((observationLaw μ id).restrict (rows B (Ioc a₀ (a₀ + ℓ)))).map
      (fun o => (pair o).2) ≤ ENNReal.ofReal (c*ℓ*Λ / ℓ) • volume := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.map_apply hτ hS, Measure.restrict_apply (hτ hS), Measure.smul_apply,
      smul_eq_mul]
    have hpre : (fun o => (pair o).2) ⁻¹' S = pair ⁻¹' (univ ×ˢ S) := by
      ext o; simp
    rw [hpre]
    refine (rows_product_mass μ hJ hμ hB hI hcap MeasurableSet.univ hS).trans ?_
    have he : c*ℓ*Λ / ℓ = c * Λ := by field_simp; ring
    rw [he, ENNReal.ofReal_mul hc.le, mul_assoc]
    refine mul_le_mul_left' ?_ _
    exact mul_le_mul' ((measure_mono Set.inter_subset_right).trans hvolB)
      (measure_mono Set.inter_subset_left)
  have hσdom : ((observationLaw μ id).restrict (rows B (Ioc a₀ (a₀ + ℓ)))).map
      (fun o => ((pair o).1 - β)/Λ) ≤
        ENNReal.ofReal (c*ℓ*Λ) • (volume.restrict (Icc (0 : ℝ) 1)) := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.map_apply hσ hS, Measure.restrict_apply (hσ hS), Measure.smul_apply,
      smul_eq_mul, Measure.restrict_apply hS]
    let T : ℝ → ℝ := fun q => (q - β)/Λ
    have hT : Measurable T := (measurable_id.sub_const β).div_const Λ
    have hpre : (fun o => ((pair o).1 - β)/Λ) ⁻¹' S = pair ⁻¹' ((T ⁻¹' S) ×ˢ univ) := by
      ext o; simp [T]
    rw [hpre]
    refine (rows_product_mass μ hJ hμ hB hI hcap (hT hS) MeasurableSet.univ).trans ?_
    have hsub : T ⁻¹' S ∩ B ⊆ T ⁻¹' (S ∩ Icc 0 1) := by
      intro q hq
      have hqB := hBsub hq.2
      refine ⟨hq.1, ?_, ?_⟩
      · exact div_nonneg (by linarith [hqB.1]) hΛ.le
      · rw [div_le_one hΛ]; linarith [hqB.2]
    have hvol : volume (T ⁻¹' S ∩ B) ≤ ENNReal.ofReal Λ * volume (S ∩ Icc 0 1) :=
      (measure_mono hsub).trans_eq (volume_preimage_affine hΛ _)
    rw [Set.univ_inter, hvolI, mul_assoc c ℓ Λ, ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_mul hℓ.le, mul_assoc, mul_assoc]
    refine mul_le_mul_left' ?_ _
    rw [mul_comm (volume (T ⁻¹' S ∩ B))]
    exact mul_le_mul_left' hvol _
  exact masked_decoded_chain (sampleLaw μ id n) (observationLaw μ id)
    (sample := fun i w => w i) (fun i => measurable_pi_apply i) hind hlaw hn hE hτ hσ
    (M := c*ℓ*Λ) (by positivity) hℓ hw₀ hτdom hσdom D hD hLip hBound f hf hf01 s t hcuts hz

#print axioms rectangle_domination
#print axioms band_chain_plus
#print axioms band_chain_minus

end
end GW.FG_GWC2
