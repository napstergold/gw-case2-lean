import GW.FG_GWC2.Marked

/-! The reciprocal decoder on a partner band, and the one-band centered
estimate for the actual fitted-minus-oracle jump, both orientations.

For a level `ξ`, a partner band inside `[β, β+Λ]` at distance at least `γ + m`
from the level, and any family of monotone `F` with `|F v - v| ≤ m` on the band,
the row function `1_{rows ∩ slab} · ((ξ - F π)⁻¹ - (ξ - π)⁻¹)` is exactly
`lam` times a masked decoded monotone profile, `lam = 2m/γ²`. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.FG_GWC2

open GW.LEANEMP (centeredCount)
open LEANG1 LEANMIX

noncomputable section

/-- Clamp to the unit interval. -/
def c01 (a : ℝ) : ℝ := max 0 (min 1 a)

theorem c01_measurable : Measurable c01 :=
  measurable_const.max (measurable_const.min measurable_id)

theorem c01_mono : Monotone c01 :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem c01_mem (a : ℝ) : c01 a ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem c01_of_mem {a : ℝ} (h : a ∈ Icc (0 : ℝ) 1) : c01 a = a := by
  unfold c01
  rw [min_eq_right h.2, max_eq_right h.1]

theorem c01_sub_le {a b : ℝ} (h : a ≤ b) : c01 b - c01 a ≤ b - a := by
  unfold c01
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Reciprocal increments on an interval above the level. -/
theorem recip_increment_above {ξ γ U V : ℝ} (hγ : 0 < γ) (hU : ξ + γ ≤ U) (hUV : U ≤ V) :
    0 ≤ (ξ - V)⁻¹ - (ξ - U)⁻¹ ∧ (ξ - V)⁻¹ - (ξ - U)⁻¹ ≤ (V - U) / γ^2 := by
  have hp : 0 < U - ξ := by linarith
  have hq : 0 < V - ξ := by linarith
  have hp' := hp.ne'
  have hq' := hq.ne'
  have h1 : (ξ - V)⁻¹ - (ξ - U)⁻¹ = (V - U) / ((U - ξ) * (V - ξ)) := by
    rw [show ξ - V = -(V - ξ) by ring, show ξ - U = -(U - ξ) by ring, inv_neg, inv_neg,
      eq_div_iff (mul_ne_zero hp' hq')]
    have e1 : (V - ξ)⁻¹ * (V - ξ) = 1 := inv_mul_cancel₀ hq'
    have e2 : (U - ξ)⁻¹ * (U - ξ) = 1 := inv_mul_cancel₀ hp'
    linear_combination (-(U - ξ)) * e1 + (V - ξ) * e2
  have h2 : γ^2 ≤ (U - ξ) * (V - ξ) := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) hγ.le hp.le
  rw [h1]
  exact ⟨div_nonneg (by linarith) (mul_pos hp hq).le,
    div_le_div_of_nonneg_left (by linarith) (by positivity) h2⟩

/-- Reciprocal increments on an interval below the level. -/
theorem recip_increment_below {ξ γ U V : ℝ} (hγ : 0 < γ) (hUV : U ≤ V) (hV : V ≤ ξ - γ) :
    0 ≤ (ξ - V)⁻¹ - (ξ - U)⁻¹ ∧ (ξ - V)⁻¹ - (ξ - U)⁻¹ ≤ (V - U) / γ^2 := by
  have hp : 0 < ξ - V := by linarith
  have hq : 0 < ξ - U := by linarith
  have hp' := hp.ne'
  have hq' := hq.ne'
  have h1 : (ξ - V)⁻¹ - (ξ - U)⁻¹ = (V - U) / ((ξ - V) * (ξ - U)) := by
    rw [eq_div_iff (mul_ne_zero hp' hq')]
    have e1 : (ξ - V)⁻¹ * (ξ - V) = 1 := inv_mul_cancel₀ hp'
    have e2 : (ξ - U)⁻¹ * (ξ - U) = 1 := inv_mul_cancel₀ hq'
    linear_combination (ξ - U) * e1 - (ξ - V) * e2
  have h2 : γ^2 ≤ (ξ - V) * (ξ - U) := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) hγ.le hp.le
  rw [h1]
  exact ⟨div_nonneg (by linarith) (mul_pos hp hq).le,
    div_le_div_of_nonneg_left (by linarith) (by positivity) h2⟩

/-- The increment property of the reciprocal score on a profile range. -/
def RecipInc (ξ γ u₀ u₁ : ℝ) : Prop :=
  ∀ U V, u₀ ≤ U → U ≤ V → V ≤ u₁ →
    0 ≤ (ξ - V)⁻¹ - (ξ - U)⁻¹ ∧ (ξ - V)⁻¹ - (ξ - U)⁻¹ ≤ (V - U) / γ^2

theorem recipInc_above {ξ γ u₀ u₁ : ℝ} (hγ : 0 < γ) (h : ξ + γ ≤ u₀) :
    RecipInc ξ γ u₀ u₁ :=
  fun _ _ hU hUV _ => recip_increment_above hγ (h.trans hU) hUV

theorem recipInc_below {ξ γ u₀ u₁ : ℝ} (hγ : 0 < γ) (h : u₁ ≤ ξ - γ) :
    RecipInc ξ γ u₀ u₁ :=
  fun _ _ _ hUV hV => recip_increment_below hγ hUV (hV.trans h)

theorem recipInc_abs_le {ξ γ u₀ u₁ p q m : ℝ} (h : RecipInc ξ γ u₀ u₁) (hγ : 0 < γ)
    (hp : p ∈ Icc u₀ u₁) (hq : q ∈ Icc u₀ u₁) (hpq : |p - q| ≤ m) :
    |(ξ - p)⁻¹ - (ξ - q)⁻¹| ≤ m / γ^2 := by
  have hb := abs_le.mp hpq
  rcases le_total q p with hle | hle
  · obtain ⟨h0, h1⟩ := h q p hq.1 hle hp.2
    rw [abs_of_nonneg h0]
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · obtain ⟨h0, h1⟩ := h p q hp.1 hle hq.2
    rw [abs_sub_comm, abs_of_nonneg h0]
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- The normalized, clipped reciprocal decoder. -/
def recipDecoder (ξ u₀ u₁ lam : ℝ) (πf : Observation → ℝ) (o : Observation) (a : ℝ) : ℝ :=
  clip (((ξ - (u₀ + (u₁ - u₀) * c01 a))⁻¹ - (ξ - πf o)⁻¹) / lam)

/-- The normalized profile of a fit on a partner band. -/
def tubeProfile (u₀ u₁ β Λ : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  c01 ((F (β + Λ * c01 x) - u₀) / (u₁ - u₀))

theorem recipDecoder_measurable (ξ u₀ u₁ lam : ℝ) {πf : Observation → ℝ}
    (hπ : Measurable πf) :
    Measurable (fun p : Observation × ℝ => recipDecoder ξ u₀ u₁ lam πf p.1 p.2) := by
  have h1 : Measurable (fun p : Observation × ℝ => (ξ - (u₀ + (u₁ - u₀) * c01 p.2))⁻¹) :=
    (measurable_const.sub (measurable_const.add
      (measurable_const.mul (c01_measurable.comp measurable_snd)))).inv
  have h2 : Measurable (fun p : Observation × ℝ => (ξ - πf p.1)⁻¹) :=
    (measurable_const.sub (hπ.comp measurable_fst)).inv
  exact clip_measurable.comp ((h1.sub h2).div_const lam)

theorem recipDecoder_bound (ξ u₀ u₁ lam : ℝ) (πf : Observation → ℝ) (o : Observation)
    (a : ℝ) : |recipDecoder ξ u₀ u₁ lam πf o a| ≤ 1/2 :=
  abs_le.mpr (clip_range _)

theorem recipDecoder_lip {ξ γ u₀ u₁ lam w₀ : ℝ} (hinc : RecipInc ξ γ u₀ u₁) (hγ : 0 < γ)
    (hu : u₀ ≤ u₁) (hlam : 0 < lam) (hw : (u₁ - u₀) / γ^2 / lam ≤ w₀)
    (πf : Observation → ℝ) (o : Observation) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ recipDecoder ξ u₀ u₁ lam πf o b - recipDecoder ξ u₀ u₁ lam πf o a ∧
      recipDecoder ξ u₀ u₁ lam πf o b - recipDecoder ξ u₀ u₁ lam πf o a ≤ w₀ * (b - a) := by
  unfold recipDecoder
  have hd : 0 ≤ u₁ - u₀ := sub_nonneg.mpr hu
  have ha := c01_mem a
  have hb := c01_mem b
  have hc := c01_mono hab
  have hUa : u₀ ≤ u₀ + (u₁ - u₀) * c01 a := by nlinarith [mul_nonneg hd ha.1]
  have hUab : u₀ + (u₁ - u₀) * c01 a ≤ u₀ + (u₁ - u₀) * c01 b := by
    nlinarith [mul_le_mul_of_nonneg_left hc hd]
  have hUb : u₀ + (u₁ - u₀) * c01 b ≤ u₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hb.2 hd]
  obtain ⟨h0, h1⟩ := hinc _ _ hUa hUab hUb
  have hG : ((ξ - (u₀ + (u₁ - u₀) * c01 b))⁻¹ - (ξ - πf o)⁻¹) / lam -
      ((ξ - (u₀ + (u₁ - u₀) * c01 a))⁻¹ - (ξ - πf o)⁻¹) / lam =
      ((ξ - (u₀ + (u₁ - u₀) * c01 b))⁻¹ - (ξ - (u₀ + (u₁ - u₀) * c01 a))⁻¹) / lam := by
    ring
  have hGle : ((ξ - (u₀ + (u₁ - u₀) * c01 a))⁻¹ - (ξ - πf o)⁻¹) / lam ≤
      ((ξ - (u₀ + (u₁ - u₀) * c01 b))⁻¹ - (ξ - πf o)⁻¹) / lam := by
    rw [← sub_nonneg, hG]; exact div_nonneg h0 hlam.le
  refine ⟨sub_nonneg.mpr (clip_mono hGle), (clip_sub_le hGle).trans ?_⟩
  rw [hG]
  have h2 : (u₀ + (u₁ - u₀) * c01 b) - (u₀ + (u₁ - u₀) * c01 a) ≤ (u₁ - u₀) * (b - a) := by
    nlinarith [mul_le_mul_of_nonneg_left (c01_sub_le hab) hd]
  have h3 : ((ξ - (u₀ + (u₁ - u₀) * c01 b))⁻¹ -
      (ξ - (u₀ + (u₁ - u₀) * c01 a))⁻¹) / lam ≤ (u₁ - u₀) * (b - a) / γ^2 / lam :=
    div_le_div_of_nonneg_right
      (h1.trans (div_le_div_of_nonneg_right h2 (by positivity))) hlam.le
  refine h3.trans ?_
  have h4 : (u₁ - u₀) * (b - a) / γ^2 / lam = (u₁ - u₀) / γ^2 / lam * (b - a) := by ring
  rw [h4]
  exact mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hab)

theorem tubeProfile_mono {u₀ u₁ β Λ : ℝ} {F : ℝ → ℝ} (hF : Monotone F) (hΛ : 0 ≤ Λ)
    (hu : u₀ ≤ u₁) : Monotone (tubeProfile u₀ u₁ β Λ F) := by
  intro x x' hx
  unfold tubeProfile
  apply c01_mono
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hu)
  have hstep : β + Λ * c01 x ≤ β + Λ * c01 x' := by
    nlinarith [mul_le_mul_of_nonneg_left (c01_mono hx) hΛ]
  have := hF hstep
  linarith

theorem tubeProfile_mem (u₀ u₁ β Λ : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    tubeProfile u₀ u₁ β Λ F x ∈ Icc (0 : ℝ) 1 := c01_mem _

/-- On the band and on the tube the decoded profile is the actual jump. -/
theorem recipDecoder_eq {ξ γ u₀ u₁ lam β Λ m : ℝ} (hinc : RecipInc ξ γ u₀ u₁)
    (hγ : 0 < γ) (hΛ : 0 < Λ) (hm : 0 < m) (hlam : lam = 2 * m / γ^2)
    (hlo : u₀ ≤ β - m) (hhi : β + Λ + m ≤ u₁)
    {F : ℝ → ℝ} (πf : Observation → ℝ) (o : Observation)
    (hπ : πf o ∈ Icc β (β + Λ)) (hF : |F (πf o) - πf o| ≤ m) :
    lam * recipDecoder ξ u₀ u₁ lam πf o (tubeProfile u₀ u₁ β Λ F ((πf o - β)/Λ)) =
      (ξ - F (πf o))⁻¹ - (ξ - πf o)⁻¹ := by
  have hu01 : 0 < u₁ - u₀ := by linarith
  have hu01' := hu01.ne'
  have hΛ' := hΛ.ne'
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlam0' := hlam0.ne'
  have ht := abs_le.mp hF
  have hσ : (πf o - β)/Λ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hπ.1]) hΛ.le, by rw [div_le_one hΛ]; linarith [hπ.2]⟩
  have hback : β + Λ * ((πf o - β)/Λ) = πf o := by
    have h : Λ * ((πf o - β)/Λ) = πf o - β := by field_simp
    linarith
  have hFmem : (F (πf o) - u₀)/(u₁ - u₀) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hπ.1]) hu01.le, by rw [div_le_one hu01]; linarith [hπ.2]⟩
  have hφ : tubeProfile u₀ u₁ β Λ F ((πf o - β)/Λ) = (F (πf o) - u₀)/(u₁ - u₀) := by
    unfold tubeProfile
    rw [c01_of_mem hσ, hback, c01_of_mem hFmem]
  have hU : u₀ + (u₁ - u₀) * c01 ((F (πf o) - u₀)/(u₁ - u₀)) = F (πf o) := by
    rw [c01_of_mem hFmem]
    have h : (u₁ - u₀) * ((F (πf o) - u₀)/(u₁ - u₀)) = F (πf o) - u₀ := by field_simp
    linarith
  have hFI : F (πf o) ∈ Icc u₀ u₁ := ⟨by linarith [hπ.1], by linarith [hπ.2]⟩
  have hπI : πf o ∈ Icc u₀ u₁ := ⟨by linarith [hπ.1], by linarith [hπ.2]⟩
  have habs0 := recipInc_abs_le hinc hγ hFI hπI hF
  have habs : |((ξ - F (πf o))⁻¹ - (ξ - πf o)⁻¹) / lam| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0, hlam]
    calc |(ξ - F (πf o))⁻¹ - (ξ - πf o)⁻¹| ≤ m / γ^2 := habs0
      _ = 1/2 * (2 * m / γ^2) := by ring
  unfold recipDecoder
  rw [hφ, hU, clip_of_abs_le habs]
  field_simp

/-- Centering is homogeneous. -/
theorem centeredCount_const_mul {X : Type*} [MeasurableSpace X] (P : Measure X) {n : ℕ}
    (sample : Fin n → X) (c : ℝ) (g : X → ℝ) :
    centeredCount P sample (fun x => c * g x) = c * centeredCount P sample g := by
  unfold centeredCount
  rw [integral_const_mul, ← Finset.mul_sum]
  ring

/-- **One near band, plus orientation.**  The level lies below the band:
`ξ + γ ≤ β - m`.  The bound is `lam = 2m/γ²` times the masked-chain bound with
Lipschitz constant `w₀ = (Λ+2m)/(2m)` and eligible mass `c·ℓ·Λ`. -/
theorem near_band_plus (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {a₀ ℓ β Λ c ξ γ m lam w₀ : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hc : 0 < c) (hγ : 0 < γ)
    (hm : 0 < m) (hgap : ξ + γ ≤ β - m)
    (hlam : lam = 2 * m / γ^2) (hw₀ : w₀ = (Λ + 2 * m) / (2 * m))
    {B : Set ℝ} (hB : MeasurableSet B) (hBsub : B ⊆ Icc β (β + Λ))
    (hcap : ∀ p ∈ Ioc a₀ (a₀ + ℓ) ×ˢ B, p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal c)
    {n : ℕ} (hn : 0 < n) {ι : Type*}
    (F : ι → ℝ → ℝ) (hF : ∀ i, Monotone (F i)) (htube : ∀ i, ∀ v ∈ B, |F i v - v| ≤ m)
    (s t : ι → ℝ) (hcuts : ∀ i, a₀ ≤ s i ∧ s i ≤ t i ∧ t i ≤ a₀ + ℓ)
    {z : ℝ} (hz : 0 < z) :
    ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ENNReal.ofReal (6 * Real.exp (-z)) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun j => w j)
            ((rows (Ioc a₀ (a₀ + ℓ)) B ∩
                (fun o => (pair o).1) ⁻¹' Ioc (s i) (t i)).indicator
              (fun o => (ξ - F i (pair o).2)⁻¹ - (ξ - (pair o).2)⁻¹))| ≤
          lam * (45 * Real.sqrt (n * (c*ℓ*Λ/2) * (z + 9 * (360 * w₀ + 18) + 1)) +
            4 * (z + (360 * w₀ + 18))) := by
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hw₀' : 1/2 ≤ w₀ := by
    rw [hw₀, le_div_iff₀ (by positivity)]; linarith
  have hinc : RecipInc ξ γ (β - m) (β + Λ + m) := recipInc_above hγ hgap
  have hπ : Measurable (fun o : Observation => (pair o).2) :=
    measurable_snd.comp measurable_pair
  have hγ' := hγ.ne'
  have hm' := hm.ne'
  have hwle : ((β + Λ + m) - (β - m)) / γ^2 / lam ≤ w₀ := by
    rw [hlam, hw₀]; apply le_of_eq; field_simp; ring
  obtain ⟨bad, hbad, hQ, hgood⟩ := band_chain_plus μ hJ hμ hℓ hΛ hc hw₀' hB hBsub hcap hn
    (recipDecoder ξ (β - m) (β + Λ + m) lam (fun o => (pair o).2))
    (recipDecoder_measurable ξ _ _ lam hπ)
    (fun o _ a b hab => recipDecoder_lip hinc hγ (by linarith) hlam0 hwle _ o hab)
    (fun o _ a => recipDecoder_bound ξ _ _ lam _ o a)
    (fun i => tubeProfile (β - m) (β + Λ + m) β Λ (F i))
    (fun i => tubeProfile_mono (hF i) hΛ.le (by linarith))
    (fun i x => tubeProfile_mem _ _ _ _ _ x) s t hcuts hz
  refine ⟨bad, hbad, hQ, fun w hw i => ?_⟩
  have hfun : (rows (Ioc a₀ (a₀ + ℓ)) B ∩
      (fun o => (pair o).1) ⁻¹' Ioc (s i) (t i)).indicator
      (fun o => (ξ - F i (pair o).2)⁻¹ - (ξ - (pair o).2)⁻¹) =
      fun o => lam * (rows (Ioc a₀ (a₀ + ℓ)) B ∩
        (fun o => (pair o).1) ⁻¹' Ioc (s i) (t i)).indicator
        (fun o => recipDecoder ξ (β - m) (β + Λ + m) lam (fun o => (pair o).2) o
          (tubeProfile (β - m) (β + Λ + m) β Λ (F i) (((pair o).2 - β)/Λ))) o := by
    ext o
    by_cases ho : o ∈ rows (Ioc a₀ (a₀ + ℓ)) B ∩
        (fun o => (pair o).1) ⁻¹' Ioc (s i) (t i)
    · rw [indicator_of_mem ho, indicator_of_mem ho]
      have hπB : (pair o).2 ∈ B := ho.1.2.2
      exact (recipDecoder_eq hinc hγ hΛ hm hlam le_rfl le_rfl (fun o => (pair o).2) o
        (hBsub hπB) (htube i _ hπB)).symm
    · rw [indicator_of_not_mem ho, indicator_of_not_mem ho, mul_zero]
  rw [hfun, centeredCount_const_mul, abs_mul, abs_of_pos hlam0]
  exact mul_le_mul_of_nonneg_left (hgood w hw i) hlam0.le

/-- **One near band, minus orientation.**  The level lies above the band:
`β + Λ + m ≤ ξ - γ`. -/
theorem near_band_minus (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {a₀ ℓ β Λ c ξ γ m lam w₀ : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 < Λ) (hc : 0 < c) (hγ : 0 < γ)
    (hm : 0 < m) (hgap : β + Λ + m ≤ ξ - γ)
    (hlam : lam = 2 * m / γ^2) (hw₀ : w₀ = (Λ + 2 * m) / (2 * m))
    {B : Set ℝ} (hB : MeasurableSet B) (hBsub : B ⊆ Icc β (β + Λ))
    (hcap : ∀ p ∈ B ×ˢ Ioc a₀ (a₀ + ℓ), p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal c)
    {n : ℕ} (hn : 0 < n) {ι : Type*}
    (F : ι → ℝ → ℝ) (hF : ∀ i, Monotone (F i)) (htube : ∀ i, ∀ v ∈ B, |F i v - v| ≤ m)
    (s t : ι → ℝ) (hcuts : ∀ i, a₀ ≤ s i ∧ s i ≤ t i ∧ t i ≤ a₀ + ℓ)
    {z : ℝ} (hz : 0 < z) :
    ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ENNReal.ofReal (6 * Real.exp (-z)) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun j => w j)
            ((rows B (Ioc a₀ (a₀ + ℓ)) ∩
                (fun o => (pair o).2) ⁻¹' Ioc (s i) (t i)).indicator
              (fun o => (ξ - F i (pair o).1)⁻¹ - (ξ - (pair o).1)⁻¹))| ≤
          lam * (45 * Real.sqrt (n * (c*ℓ*Λ/2) * (z + 9 * (360 * w₀ + 18) + 1)) +
            4 * (z + (360 * w₀ + 18))) := by
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hw₀' : 1/2 ≤ w₀ := by
    rw [hw₀, le_div_iff₀ (by positivity)]; linarith
  have hinc : RecipInc ξ γ (β - m) (β + Λ + m) := recipInc_below hγ hgap
  have hπ : Measurable (fun o : Observation => (pair o).1) :=
    measurable_fst.comp measurable_pair
  have hγ' := hγ.ne'
  have hm' := hm.ne'
  have hwle : ((β + Λ + m) - (β - m)) / γ^2 / lam ≤ w₀ := by
    rw [hlam, hw₀]; apply le_of_eq; field_simp; ring
  obtain ⟨bad, hbad, hQ, hgood⟩ := band_chain_minus μ hJ hμ hℓ hΛ hc hw₀' hB hBsub hcap hn
    (recipDecoder ξ (β - m) (β + Λ + m) lam (fun o => (pair o).1))
    (recipDecoder_measurable ξ _ _ lam hπ)
    (fun o _ a b hab => recipDecoder_lip hinc hγ (by linarith) hlam0 hwle _ o hab)
    (fun o _ a => recipDecoder_bound ξ _ _ lam _ o a)
    (fun i => tubeProfile (β - m) (β + Λ + m) β Λ (F i))
    (fun i => tubeProfile_mono (hF i) hΛ.le (by linarith))
    (fun i x => tubeProfile_mem _ _ _ _ _ x) s t hcuts hz
  refine ⟨bad, hbad, hQ, fun w hw i => ?_⟩
  have hfun : (rows B (Ioc a₀ (a₀ + ℓ)) ∩
      (fun o => (pair o).2) ⁻¹' Ioc (s i) (t i)).indicator
      (fun o => (ξ - F i (pair o).1)⁻¹ - (ξ - (pair o).1)⁻¹) =
      fun o => lam * (rows B (Ioc a₀ (a₀ + ℓ)) ∩
        (fun o => (pair o).2) ⁻¹' Ioc (s i) (t i)).indicator
        (fun o => recipDecoder ξ (β - m) (β + Λ + m) lam (fun o => (pair o).1) o
          (tubeProfile (β - m) (β + Λ + m) β Λ (F i) (((pair o).1 - β)/Λ))) o := by
    ext o
    by_cases ho : o ∈ rows B (Ioc a₀ (a₀ + ℓ)) ∩
        (fun o => (pair o).2) ⁻¹' Ioc (s i) (t i)
    · rw [indicator_of_mem ho, indicator_of_mem ho]
      have hπB : (pair o).1 ∈ B := ho.1.2.1
      exact (recipDecoder_eq hinc hγ hΛ hm hlam le_rfl le_rfl (fun o => (pair o).1) o
        (hBsub hπB) (htube i _ hπB)).symm
    · rw [indicator_of_not_mem ho, indicator_of_not_mem ho, mul_zero]
  rw [hfun, centeredCount_const_mul, abs_mul, abs_of_pos hlam0]
  exact mul_le_mul_of_nonneg_left (hgood w hw i) hlam0.le

#print axioms near_band_plus
#print axioms near_band_minus

end
end GW.FG_GWC2
