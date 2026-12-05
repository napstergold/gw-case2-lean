import GW.FG_GWC2.NearSum

/-! Level functions of the local visit, range bands, and the assembly of both
orientations on one exceptional event.

A *range band* is a partner set `B ⊆ [β, β+Λ]` together with a profile range
`[u₀, u₁]` that contains the band and the fitted values on the band, a bound
`κ` for `|F v - v|` on the band, and a gap `γ` between the level and the range.
The reciprocal jump is then exactly `lam = 2κ/γ²` times a masked decoded
monotone profile with Lipschitz constant `w₀ = (u₁-u₀)/(2κ)`.

* near band: `κ = m`, `u₀ = β - m`, `u₁ = β + Λ + m`, `w₀ = (Λ+2m)/(2m)`;
* remote band: `κ = u₁ - u₀`, `w₀ = 1/2` (only monotonicity and the range enter).

The level may be any measurable function of the local visit. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace GW.FG_GWC2

open GW.LEANEMP (centeredCount)
open LEANG1 LEANMIX

noncomputable section

/-- Joint measurability of the reciprocal decoder with a row-dependent level. -/
theorem recipDecoder_level_measurable (u₀ u₁ lam : ℝ) {ξf πf : Observation → ℝ}
    (hξ : Measurable ξf) (hπ : Measurable πf) :
    Measurable (fun p : Observation × ℝ => recipDecoder (ξf p.1) u₀ u₁ lam πf p.1 p.2) := by
  have hξ' : Measurable (fun p : Observation × ℝ => ξf p.1) := hξ.comp measurable_fst
  have h1 : Measurable (fun p : Observation × ℝ =>
      (ξf p.1 - (u₀ + (u₁ - u₀) * c01 p.2))⁻¹) :=
    (hξ'.sub (measurable_const.add
      (measurable_const.mul (c01_measurable.comp measurable_snd)))).inv
  have h2 : Measurable (fun p : Observation × ℝ => (ξf p.1 - πf p.1)⁻¹) :=
    (hξ'.sub (hπ.comp measurable_fst)).inv
  exact clip_measurable.comp ((h1.sub h2).div_const lam)

/-- On a band whose partner values and fitted values stay in the profile range,
the decoded profile is the actual jump as soon as the jump is at most `κ`. -/
theorem recipDecoder_eq_range {ξ γ u₀ u₁ lam β Λ κ : ℝ} (hinc : RecipInc ξ γ u₀ u₁)
    (hγ : 0 < γ) (hΛ : 0 < Λ) (hu : u₀ < u₁) (hκ : 0 < κ) (hlam : lam = 2 * κ / γ^2)
    {F : ℝ → ℝ} (πf : Observation → ℝ) (o : Observation)
    (hπ : πf o ∈ Icc β (β + Λ)) (hπI : πf o ∈ Icc u₀ u₁) (hFI : F (πf o) ∈ Icc u₀ u₁)
    (hF : |F (πf o) - πf o| ≤ κ) :
    lam * recipDecoder ξ u₀ u₁ lam πf o (tubeProfile u₀ u₁ β Λ F ((πf o - β)/Λ)) =
      (ξ - F (πf o))⁻¹ - (ξ - πf o)⁻¹ := by
  have hu01 : 0 < u₁ - u₀ := by linarith
  have hu01' := hu01.ne'
  have hΛ' := hΛ.ne'
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlam0' := hlam0.ne'
  have hσ : (πf o - β)/Λ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hπ.1]) hΛ.le, by rw [div_le_one hΛ]; linarith [hπ.2]⟩
  have hback : β + Λ * ((πf o - β)/Λ) = πf o := by
    have h : Λ * ((πf o - β)/Λ) = πf o - β := by field_simp
    linarith
  have hFmem : (F (πf o) - u₀)/(u₁ - u₀) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hFI.1]) hu01.le, by rw [div_le_one hu01]; linarith [hFI.2]⟩
  have hφ : tubeProfile u₀ u₁ β Λ F ((πf o - β)/Λ) = (F (πf o) - u₀)/(u₁ - u₀) := by
    unfold tubeProfile
    rw [c01_of_mem hσ, hback, c01_of_mem hFmem]
  have hU : u₀ + (u₁ - u₀) * c01 ((F (πf o) - u₀)/(u₁ - u₀)) = F (πf o) := by
    rw [c01_of_mem hFmem]
    have h : (u₁ - u₀) * ((F (πf o) - u₀)/(u₁ - u₀)) = F (πf o) - u₀ := by field_simp
    linarith
  have habs0 := recipInc_abs_le hinc hγ hFI hπI hF
  have habs : |((ξ - F (πf o))⁻¹ - (ξ - πf o)⁻¹) / lam| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0, hlam]
    calc |(ξ - F (πf o))⁻¹ - (ξ - πf o)⁻¹| ≤ κ / γ^2 := habs0
      _ = 1/2 * (2 * κ / γ^2) := by ring
  unfold recipDecoder
  rw [hφ, hU, clip_of_abs_le habs]
  field_simp

/-- The masked jump at a measurable row-dependent level is integrable. -/
theorem jump_level_integrable (P : Measure Observation) [IsFiniteMeasure P]
    {γ u₀ u₁ κ : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ)
    {S : Set Observation} (hS : MeasurableSet S) {ξf πf : Observation → ℝ}
    (hξ : Measurable ξf) (hπ : Measurable πf) {F : ℝ → ℝ} (hF : Monotone F)
    (hmem : ∀ o ∈ S, RecipInc (ξf o) γ u₀ u₁ ∧ πf o ∈ Icc u₀ u₁ ∧
      F (πf o) ∈ Icc u₀ u₁ ∧ |F (πf o) - πf o| ≤ κ) :
    Integrable (S.indicator (fun o => (ξf o - F (πf o))⁻¹ - (ξf o - πf o)⁻¹)) P := by
  have hmeas : Measurable (S.indicator (fun o => (ξf o - F (πf o))⁻¹ - (ξf o - πf o)⁻¹)) :=
    (((hξ.sub (hF.measurable.comp hπ)).inv).sub ((hξ.sub hπ).inv)).indicator hS
  refine (integrable_const (κ / γ^2)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun o => ?_)
  rw [Real.norm_eq_abs]
  by_cases ho : o ∈ S
  · rw [indicator_of_mem ho]
    obtain ⟨h0, h1, h2, h3⟩ := hmem o ho
    exact recipInc_abs_le h0 hγ h2 h1 h3
  · rw [indicator_of_not_mem ho, abs_zero]
    positivity

/-- Integrability of one range-band row function, plus orientation. -/
theorem range_row_integrable_plus (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {a₀ ℓ γ u₀ u₁ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ)
    {ξf : ℝ → ℝ} (hξ : Measurable ξf) (hgap : ∀ τ ∈ Ioc a₀ (a₀ + ℓ), ξf τ + γ ≤ u₀)
    {B : Set ℝ} (hB : MeasurableSet B) (hBu : B ⊆ Icc u₀ u₁)
    {F : ℝ → ℝ} (hF : Monotone F) (htube : ∀ v ∈ B, F v ∈ Icc u₀ u₁ ∧ |F v - v| ≤ κ)
    (s t : ℝ) :
    Integrable ((rows (Ioc a₀ (a₀ + ℓ)) B ∩ (fun o => (pair o).1) ⁻¹' Ioc s t).indicator
      (fun o => (ξf (pair o).1 - F (pair o).2)⁻¹ - (ξf (pair o).1 - (pair o).2)⁻¹))
      (observationLaw μ id) := by
  haveI := observationLaw_probability μ validCDF_id
  have hπ : Measurable (fun o : Observation => (pair o).2) :=
    measurable_snd.comp measurable_pair
  have hτ : Measurable (fun o : Observation => (pair o).1) :=
    measurable_fst.comp measurable_pair
  have hξτ : Measurable (fun o : Observation => ξf (pair o).1) := hξ.comp hτ
  exact jump_level_integrable (observationLaw μ id) (u₀ := u₀) (u₁ := u₁) hγ hκ.le
    ((measurableSet_rows measurableSet_Ioc hB).inter (hτ measurableSet_Ioc)) hξτ hπ hF
    (fun o ho => ⟨recipInc_above hγ (hgap _ ho.1.2.1), hBu ho.1.2.2,
      (htube _ ho.1.2.2).1, (htube _ ho.1.2.2).2⟩)

/-- Integrability of one range-band row function, minus orientation. -/
theorem range_row_integrable_minus (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {a₀ ℓ γ u₀ u₁ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ)
    {ξf : ℝ → ℝ} (hξ : Measurable ξf) (hgap : ∀ τ ∈ Ioc a₀ (a₀ + ℓ), u₁ ≤ ξf τ - γ)
    {B : Set ℝ} (hB : MeasurableSet B) (hBu : B ⊆ Icc u₀ u₁)
    {F : ℝ → ℝ} (hF : Monotone F) (htube : ∀ v ∈ B, F v ∈ Icc u₀ u₁ ∧ |F v - v| ≤ κ)
    (s t : ℝ) :
    Integrable ((rows B (Ioc a₀ (a₀ + ℓ)) ∩ (fun o => (pair o).2) ⁻¹' Ioc s t).indicator
      (fun o => (ξf (pair o).2 - F (pair o).1)⁻¹ - (ξf (pair o).2 - (pair o).1)⁻¹))
      (observationLaw μ id) := by
  haveI := observationLaw_probability μ validCDF_id
  have hπ : Measurable (fun o : Observation => (pair o).1) :=
    measurable_fst.comp measurable_pair
  have hτ : Measurable (fun o : Observation => (pair o).2) :=
    measurable_snd.comp measurable_pair
  have hξτ : Measurable (fun o : Observation => ξf (pair o).2) := hξ.comp hτ
  exact jump_level_integrable (observationLaw μ id) (u₀ := u₀) (u₁ := u₁) hγ hκ.le
    ((measurableSet_rows hB measurableSet_Ioc).inter (hτ measurableSet_Ioc)) hξτ hπ hF
    (fun o ho => ⟨recipInc_below hγ (hgap _ ho.1.2.2), hBu ho.1.2.1,
      (htube _ ho.1.2.1).1, (htube _ ho.1.2.1).2⟩)

/-- **One range band, plus orientation, measurable level of the local visit.**
The level stays below the profile range: `ξf τ + γ ≤ u₀` on the parent. -/
theorem range_band_plus (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {a₀ ℓ β Λ c γ u₀ u₁ κ lam w₀ : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hc : 0 < c) (hγ : 0 < γ)
    (hκ : 0 < κ) (hκu : κ ≤ u₁ - u₀)
    (hlam : lam = 2 * κ / γ^2) (hw₀ : w₀ = (u₁ - u₀) / (2 * κ))
    {ξf : ℝ → ℝ} (hξ : Measurable ξf) (hgap : ∀ τ ∈ Ioc a₀ (a₀ + ℓ), ξf τ + γ ≤ u₀)
    {B : Set ℝ} (hB : MeasurableSet B) (hBsub : B ⊆ Icc β (β + Λ)) (hBu : B ⊆ Icc u₀ u₁)
    (hcap : ∀ p ∈ Ioc a₀ (a₀ + ℓ) ×ˢ B, p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal c)
    {n : ℕ} (hn : 0 < n) {ι : Type*}
    (F : ι → ℝ → ℝ) (hF : ∀ i, Monotone (F i))
    (htube : ∀ i, ∀ v ∈ B, F i v ∈ Icc u₀ u₁ ∧ |F i v - v| ≤ κ)
    (s t : ι → ℝ) (hcuts : ∀ i, a₀ ≤ s i ∧ s i ≤ t i ∧ t i ≤ a₀ + ℓ)
    {z : ℝ} (hz : 0 < z) :
    ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ENNReal.ofReal (6 * Real.exp (-z)) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun j => w j)
            ((rows (Ioc a₀ (a₀ + ℓ)) B ∩
                (fun o => (pair o).1) ⁻¹' Ioc (s i) (t i)).indicator
              (fun o => (ξf (pair o).1 - F i (pair o).2)⁻¹ -
                (ξf (pair o).1 - (pair o).2)⁻¹))| ≤
          lam * (45 * Real.sqrt (n * (c*ℓ*Λ/2) * (z + 9 * (360 * w₀ + 18) + 1)) +
            4 * (z + (360 * w₀ + 18))) := by
  have hu : u₀ < u₁ := by linarith
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hw₀' : 1/2 ≤ w₀ := by
    rw [hw₀, le_div_iff₀ (by positivity)]; linarith
  have hπ : Measurable (fun o : Observation => (pair o).2) :=
    measurable_snd.comp measurable_pair
  have hτ : Measurable (fun o : Observation => (pair o).1) :=
    measurable_fst.comp measurable_pair
  have hξτ : Measurable (fun o : Observation => ξf (pair o).1) := hξ.comp hτ
  have hinc : ∀ o ∈ rows (Ioc a₀ (a₀ + ℓ)) B, RecipInc (ξf (pair o).1) γ u₀ u₁ :=
    fun o ho => recipInc_above hγ (hgap _ ho.2.1)
  have hγ' := hγ.ne'
  have hwle : (u₁ - u₀) / γ^2 / lam ≤ w₀ := by
    have h3 : γ^2 * (2 * κ / γ^2) = 2 * κ := by field_simp
    have h4 : (u₁ - u₀) / γ^2 / lam = w₀ := by rw [hlam, hw₀, div_div, h3]
    exact h4.le
  obtain ⟨bad, hbad, hQ, hgood⟩ := band_chain_plus μ hJ hμ hℓ hΛ hc hw₀' hB hBsub hcap hn
    (fun o a => recipDecoder (ξf (pair o).1) u₀ u₁ lam (fun o => (pair o).2) o a)
    (recipDecoder_level_measurable u₀ u₁ lam hξτ hπ)
    (fun o ho a b hab => recipDecoder_lip (hinc o ho) hγ hu.le hlam0 hwle _ o hab)
    (fun o _ a => recipDecoder_bound _ _ _ lam _ o a)
    (fun i => tubeProfile u₀ u₁ β Λ (F i))
    (fun i => tubeProfile_mono (hF i) hΛ.le hu.le)
    (fun i x => tubeProfile_mem _ _ _ _ _ x) s t hcuts hz
  refine ⟨bad, hbad, hQ, fun w hw i => ?_⟩
  have hfun : (rows (Ioc a₀ (a₀ + ℓ)) B ∩
      (fun o => (pair o).1) ⁻¹' Ioc (s i) (t i)).indicator
      (fun o => (ξf (pair o).1 - F i (pair o).2)⁻¹ - (ξf (pair o).1 - (pair o).2)⁻¹) =
      fun o => lam * (rows (Ioc a₀ (a₀ + ℓ)) B ∩
        (fun o => (pair o).1) ⁻¹' Ioc (s i) (t i)).indicator
        (fun o => recipDecoder (ξf (pair o).1) u₀ u₁ lam (fun o => (pair o).2) o
          (tubeProfile u₀ u₁ β Λ (F i) (((pair o).2 - β)/Λ))) o := by
    ext o
    by_cases ho : o ∈ rows (Ioc a₀ (a₀ + ℓ)) B ∩
        (fun o => (pair o).1) ⁻¹' Ioc (s i) (t i)
    · rw [indicator_of_mem ho, indicator_of_mem ho]
      have hπB : (pair o).2 ∈ B := ho.1.2.2
      exact (recipDecoder_eq_range (hinc o ho.1) hγ hΛ hu hκ hlam (fun o => (pair o).2) o
        (hBsub hπB) (hBu hπB) (htube i _ hπB).1 (htube i _ hπB).2).symm
    · rw [indicator_of_not_mem ho, indicator_of_not_mem ho, mul_zero]
  rw [hfun, centeredCount_const_mul, abs_mul, abs_of_pos hlam0]
  exact mul_le_mul_of_nonneg_left (hgood w hw i) hlam0.le

/-- **One range band, minus orientation, measurable level of the local visit.**
The level stays above the profile range: `u₁ ≤ ξf τ - γ` on the parent. -/
theorem range_band_minus (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {a₀ ℓ β Λ c γ u₀ u₁ κ lam w₀ : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hc : 0 < c) (hγ : 0 < γ)
    (hκ : 0 < κ) (hκu : κ ≤ u₁ - u₀)
    (hlam : lam = 2 * κ / γ^2) (hw₀ : w₀ = (u₁ - u₀) / (2 * κ))
    {ξf : ℝ → ℝ} (hξ : Measurable ξf) (hgap : ∀ τ ∈ Ioc a₀ (a₀ + ℓ), u₁ ≤ ξf τ - γ)
    {B : Set ℝ} (hB : MeasurableSet B) (hBsub : B ⊆ Icc β (β + Λ)) (hBu : B ⊆ Icc u₀ u₁)
    (hcap : ∀ p ∈ B ×ˢ Ioc a₀ (a₀ + ℓ), p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal c)
    {n : ℕ} (hn : 0 < n) {ι : Type*}
    (F : ι → ℝ → ℝ) (hF : ∀ i, Monotone (F i))
    (htube : ∀ i, ∀ v ∈ B, F i v ∈ Icc u₀ u₁ ∧ |F i v - v| ≤ κ)
    (s t : ι → ℝ) (hcuts : ∀ i, a₀ ≤ s i ∧ s i ≤ t i ∧ t i ≤ a₀ + ℓ)
    {z : ℝ} (hz : 0 < z) :
    ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ENNReal.ofReal (6 * Real.exp (-z)) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun j => w j)
            ((rows B (Ioc a₀ (a₀ + ℓ)) ∩
                (fun o => (pair o).2) ⁻¹' Ioc (s i) (t i)).indicator
              (fun o => (ξf (pair o).2 - F i (pair o).1)⁻¹ -
                (ξf (pair o).2 - (pair o).1)⁻¹))| ≤
          lam * (45 * Real.sqrt (n * (c*ℓ*Λ/2) * (z + 9 * (360 * w₀ + 18) + 1)) +
            4 * (z + (360 * w₀ + 18))) := by
  have hu : u₀ < u₁ := by linarith
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hw₀' : 1/2 ≤ w₀ := by
    rw [hw₀, le_div_iff₀ (by positivity)]; linarith
  have hπ : Measurable (fun o : Observation => (pair o).1) :=
    measurable_fst.comp measurable_pair
  have hτ : Measurable (fun o : Observation => (pair o).2) :=
    measurable_snd.comp measurable_pair
  have hξτ : Measurable (fun o : Observation => ξf (pair o).2) := hξ.comp hτ
  have hinc : ∀ o ∈ rows B (Ioc a₀ (a₀ + ℓ)), RecipInc (ξf (pair o).2) γ u₀ u₁ :=
    fun o ho => recipInc_below hγ (hgap _ ho.2.2)
  have hγ' := hγ.ne'
  have hwle : (u₁ - u₀) / γ^2 / lam ≤ w₀ := by
    have h3 : γ^2 * (2 * κ / γ^2) = 2 * κ := by field_simp
    have h4 : (u₁ - u₀) / γ^2 / lam = w₀ := by rw [hlam, hw₀, div_div, h3]
    exact h4.le
  obtain ⟨bad, hbad, hQ, hgood⟩ := band_chain_minus μ hJ hμ hℓ hΛ hc hw₀' hB hBsub hcap hn
    (fun o a => recipDecoder (ξf (pair o).2) u₀ u₁ lam (fun o => (pair o).1) o a)
    (recipDecoder_level_measurable u₀ u₁ lam hξτ hπ)
    (fun o ho a b hab => recipDecoder_lip (hinc o ho) hγ hu.le hlam0 hwle _ o hab)
    (fun o _ a => recipDecoder_bound _ _ _ lam _ o a)
    (fun i => tubeProfile u₀ u₁ β Λ (F i))
    (fun i => tubeProfile_mono (hF i) hΛ.le hu.le)
    (fun i x => tubeProfile_mem _ _ _ _ _ x) s t hcuts hz
  refine ⟨bad, hbad, hQ, fun w hw i => ?_⟩
  have hfun : (rows B (Ioc a₀ (a₀ + ℓ)) ∩
      (fun o => (pair o).2) ⁻¹' Ioc (s i) (t i)).indicator
      (fun o => (ξf (pair o).2 - F i (pair o).1)⁻¹ - (ξf (pair o).2 - (pair o).1)⁻¹) =
      fun o => lam * (rows B (Ioc a₀ (a₀ + ℓ)) ∩
        (fun o => (pair o).2) ⁻¹' Ioc (s i) (t i)).indicator
        (fun o => recipDecoder (ξf (pair o).2) u₀ u₁ lam (fun o => (pair o).1) o
          (tubeProfile u₀ u₁ β Λ (F i) (((pair o).1 - β)/Λ))) o := by
    ext o
    by_cases ho : o ∈ rows B (Ioc a₀ (a₀ + ℓ)) ∩
        (fun o => (pair o).2) ⁻¹' Ioc (s i) (t i)
    · rw [indicator_of_mem ho, indicator_of_mem ho]
      have hπB : (pair o).1 ∈ B := ho.1.2.1
      exact (recipDecoder_eq_range (hinc o ho.1) hγ hΛ hu hκ hlam (fun o => (pair o).1) o
        (hBsub hπB) (hBu hπB) (htube i _ hπB).1 (htube i _ hπB).2).symm
    · rw [indicator_of_not_mem ho, indicator_of_not_mem ho, mul_zero]
  rw [hfun, centeredCount_const_mul, abs_mul, abs_of_pos hlam0]
  exact mul_le_mul_of_nonneg_left (hgood w hw i) hlam0.le

/-- **Finitely many range bands, plus orientation**, on one exceptional event. -/
theorem range_bands_plus (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {a₀ ℓ : ℝ} (hℓ : 0 < ℓ) {ξf : ℝ → ℝ} (hξ : Measurable ξf) {N : ℕ}
    (β Λ c γ u₀ u₁ κ lam w₀ z : Fin N → ℝ)
    (hΛ : ∀ j, 0 < Λ j) (hc : ∀ j, 0 < c j) (hγ : ∀ j, 0 < γ j) (hκ : ∀ j, 0 < κ j)
    (hκu : ∀ j, κ j ≤ u₁ j - u₀ j) (hz : ∀ j, 0 < z j)
    (hgap : ∀ j, ∀ τ ∈ Ioc a₀ (a₀ + ℓ), ξf τ + γ j ≤ u₀ j)
    (hlam : ∀ j, lam j = 2 * κ j / (γ j)^2)
    (hw₀ : ∀ j, w₀ j = (u₁ j - u₀ j) / (2 * κ j))
    (B : Fin N → Set ℝ) (hB : ∀ j, MeasurableSet (B j))
    (hBsub : ∀ j, B j ⊆ Icc (β j) (β j + Λ j)) (hBu : ∀ j, B j ⊆ Icc (u₀ j) (u₁ j))
    (hcap : ∀ j, ∀ p ∈ Ioc a₀ (a₀ + ℓ) ×ˢ B j, p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal (c j))
    {n : ℕ} (hn : 0 < n) {ι : Type*}
    (F : ι → ℝ → ℝ) (hF : ∀ i, Monotone (F i))
    (htube : ∀ j i, ∀ v ∈ B j, F i v ∈ Icc (u₀ j) (u₁ j) ∧ |F i v - v| ≤ κ j)
    (s t : ι → ℝ) (hcuts : ∀ i, a₀ ≤ s i ∧ s i ≤ t i ∧ t i ≤ a₀ + ℓ) :
    ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ∑ j, ENNReal.ofReal (6 * Real.exp (-(z j))) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun k => w k)
            (fun o => ∑ j, (rows (Ioc a₀ (a₀ + ℓ)) (B j) ∩
                (fun o => (pair o).1) ⁻¹' Ioc (s i) (t i)).indicator
              (fun o => (ξf (pair o).1 - F i (pair o).2)⁻¹ -
                (ξf (pair o).1 - (pair o).2)⁻¹) o)| ≤
          ∑ j, lam j * (45 * Real.sqrt (n * (c j * ℓ * Λ j / 2) *
              (z j + 9 * (360 * w₀ j + 18) + 1)) + 4 * (z j + (360 * w₀ j + 18))) :=
  LEANM1.centered_bands (sampleLaw μ id n) (observationLaw μ id) (fun i w => w i)
    (fun j i => (rows (Ioc a₀ (a₀ + ℓ)) (B j) ∩
        (fun o => (pair o).1) ⁻¹' Ioc (s i) (t i)).indicator
      (fun o => (ξf (pair o).1 - F i (pair o).2)⁻¹ - (ξf (pair o).1 - (pair o).2)⁻¹))
    (fun j => ENNReal.ofReal (6 * Real.exp (-(z j))))
    (fun j => lam j * (45 * Real.sqrt (n * (c j * ℓ * Λ j / 2) *
        (z j + 9 * (360 * w₀ j + 18) + 1)) + 4 * (z j + (360 * w₀ j + 18))))
    (fun j i => range_row_integrable_plus μ (hγ j) (hκ j) hξ (hgap j) (hB j) (hBu j)
      (hF i) (htube j i) (s i) (t i))
    (fun j => range_band_plus μ hJ hμ hℓ (hΛ j) (hc j) (hγ j) (hκ j) (hκu j) (hlam j)
      (hw₀ j) hξ (hgap j) (hB j) (hBsub j) (hBu j) (hcap j) hn F hF (htube j) s t hcuts
      (hz j))

/-- **Finitely many range bands, minus orientation**, on one exceptional event. -/
theorem range_bands_minus (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {a₀ ℓ : ℝ} (hℓ : 0 < ℓ) {ξf : ℝ → ℝ} (hξ : Measurable ξf) {N : ℕ}
    (β Λ c γ u₀ u₁ κ lam w₀ z : Fin N → ℝ)
    (hΛ : ∀ j, 0 < Λ j) (hc : ∀ j, 0 < c j) (hγ : ∀ j, 0 < γ j) (hκ : ∀ j, 0 < κ j)
    (hκu : ∀ j, κ j ≤ u₁ j - u₀ j) (hz : ∀ j, 0 < z j)
    (hgap : ∀ j, ∀ τ ∈ Ioc a₀ (a₀ + ℓ), u₁ j ≤ ξf τ - γ j)
    (hlam : ∀ j, lam j = 2 * κ j / (γ j)^2)
    (hw₀ : ∀ j, w₀ j = (u₁ j - u₀ j) / (2 * κ j))
    (B : Fin N → Set ℝ) (hB : ∀ j, MeasurableSet (B j))
    (hBsub : ∀ j, B j ⊆ Icc (β j) (β j + Λ j)) (hBu : ∀ j, B j ⊆ Icc (u₀ j) (u₁ j))
    (hcap : ∀ j, ∀ p ∈ B j ×ˢ Ioc a₀ (a₀ + ℓ), p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal (c j))
    {n : ℕ} (hn : 0 < n) {ι : Type*}
    (F : ι → ℝ → ℝ) (hF : ∀ i, Monotone (F i))
    (htube : ∀ j i, ∀ v ∈ B j, F i v ∈ Icc (u₀ j) (u₁ j) ∧ |F i v - v| ≤ κ j)
    (s t : ι → ℝ) (hcuts : ∀ i, a₀ ≤ s i ∧ s i ≤ t i ∧ t i ≤ a₀ + ℓ) :
    ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ∑ j, ENNReal.ofReal (6 * Real.exp (-(z j))) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun k => w k)
            (fun o => ∑ j, (rows (B j) (Ioc a₀ (a₀ + ℓ)) ∩
                (fun o => (pair o).2) ⁻¹' Ioc (s i) (t i)).indicator
              (fun o => (ξf (pair o).2 - F i (pair o).1)⁻¹ -
                (ξf (pair o).2 - (pair o).1)⁻¹) o)| ≤
          ∑ j, lam j * (45 * Real.sqrt (n * (c j * ℓ * Λ j / 2) *
              (z j + 9 * (360 * w₀ j + 18) + 1)) + 4 * (z j + (360 * w₀ j + 18))) :=
  LEANM1.centered_bands (sampleLaw μ id n) (observationLaw μ id) (fun i w => w i)
    (fun j i => (rows (B j) (Ioc a₀ (a₀ + ℓ)) ∩
        (fun o => (pair o).2) ⁻¹' Ioc (s i) (t i)).indicator
      (fun o => (ξf (pair o).2 - F i (pair o).1)⁻¹ - (ξf (pair o).2 - (pair o).1)⁻¹))
    (fun j => ENNReal.ofReal (6 * Real.exp (-(z j))))
    (fun j => lam j * (45 * Real.sqrt (n * (c j * ℓ * Λ j / 2) *
        (z j + 9 * (360 * w₀ j + 18) + 1)) + 4 * (z j + (360 * w₀ j + 18))))
    (fun j i => range_row_integrable_minus μ (hγ j) (hκ j) hξ (hgap j) (hB j) (hBu j)
      (hF i) (htube j i) (s i) (t i))
    (fun j => range_band_minus μ hJ hμ hℓ (hΛ j) (hc j) (hγ j) (hκ j) (hκu j) (hlam j)
      (hw₀ j) hξ (hgap j) (hB j) (hBsub j) (hBu j) (hcap j) hn F hF (htube j) s t hcuts
      (hz j))

/-- Two families controlled on two events are jointly controlled on the union. -/
theorem centered_add_events {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (Q : Measure Ω) (P : Measure X) {n : ℕ} (sample : Fin n → Ω → X)
    (g₁ g₂ : ι → X → ℝ) {tail₁ tail₂ : ℝ≥0∞} {b₁ b₂ : ℝ}
    (hint₁ : ∀ k, Integrable (g₁ k) P) (hint₂ : ∀ k, Integrable (g₂ k) P)
    (h₁ : ∃ bad : Set Ω, MeasurableSet bad ∧ Q bad ≤ tail₁ ∧
      ∀ ω ∉ bad, ∀ k, |centeredCount P (fun i => sample i ω) (g₁ k)| ≤ b₁)
    (h₂ : ∃ bad : Set Ω, MeasurableSet bad ∧ Q bad ≤ tail₂ ∧
      ∀ ω ∉ bad, ∀ k, |centeredCount P (fun i => sample i ω) (g₂ k)| ≤ b₂) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ Q bad ≤ tail₁ + tail₂ ∧
      ∀ ω ∉ bad, ∀ k, |centeredCount P (fun i => sample i ω)
        (fun x => g₁ k x + g₂ k x)| ≤ b₁ + b₂ := by
  obtain ⟨bad₁, hm₁, hq₁, hg₁⟩ := h₁
  obtain ⟨bad₂, hm₂, hq₂, hg₂⟩ := h₂
  refine ⟨bad₁ ∪ bad₂, hm₁.union hm₂,
    (measure_union_le _ _).trans (add_le_add hq₁ hq₂), fun ω hω k => ?_⟩
  have hI : ∫ x, g₁ k x + g₂ k x ∂P = ∫ x, g₁ k x ∂P + ∫ x, g₂ k x ∂P :=
    integral_add (hint₁ k) (hint₂ k)
  have hS : ∑ i, (g₁ k (sample i ω) + g₂ k (sample i ω)) =
      ∑ i, g₁ k (sample i ω) + ∑ i, g₂ k (sample i ω) := Finset.sum_add_distrib
  have hlin : centeredCount P (fun i => sample i ω) (fun x => g₁ k x + g₂ k x) =
      centeredCount P (fun i => sample i ω) (g₁ k) +
        centeredCount P (fun i => sample i ω) (g₂ k) := by
    simp only [centeredCount]
    rw [hI, hS]
    ring
  rw [hlin]
  exact (abs_add _ _).trans (add_le_add
    (hg₁ ω (fun h => hω (Or.inl h)) k) (hg₂ ω (fun h => hω (Or.inr h)) k))

#print axioms range_band_plus
#print axioms range_band_minus
#print axioms range_bands_plus
#print axioms range_bands_minus
#print axioms centered_add_events

end
end GW.FG_GWC2
