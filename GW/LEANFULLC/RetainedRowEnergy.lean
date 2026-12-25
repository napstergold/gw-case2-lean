import GW.LEANFULLC.SmallRowEnergy

/-! On the retained rows, the weighted fitting ball controls the pairing
with an ordinary square-integrable residual. -/

open Set MeasureTheory

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval)
private abbrev I := LEANANC.unitInterval
open private mul_integral_l2 from GW.LEANFULLC.DistantRows

theorem retained_row_pairing {m e r : ℝ → ℝ} (hm : Measurable m) (hem : Measurable e)
    (hrm : Measurable r) {E τ : ℝ} (hτ : 0 < τ)
    (he : MemLp (fun x => e x * Real.sqrt (m x)) 2 rowMeasure)
    (hr : MemLp r 2 rowMeasure)
    (hE : Real.sqrt (∫ x, (e x * Real.sqrt (m x))^2 ∂rowMeasure) ≤ E) :
    let s := {x | τ < m x}
    IntegrableOn (fun x => e x * r x) s rowMeasure ∧
      |∫ x in s, e x * r x ∂rowMeasure| ≤
        E * Real.sqrt (∫ x, r x ^ 2 ∂rowMeasure) / Real.sqrt τ := by
  intro s
  let a (x : ℝ) := |e x * Real.sqrt (m x)|
  let b (x : ℝ) := |r x|
  let p := s.indicator (fun x => e x*r x)
  have hs : MeasurableSet s := measurableSet_lt measurable_const hm
  have hn (x) : 0 ≤ a x * b x := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hLa : MemLp a 2 rowMeasure := he.norm.ae_eq (ae_of_all _ fun _ => Real.norm_eq_abs _)
  have hLb : MemLp b 2 rowMeasure := hr.norm.ae_eq (ae_of_all _ fun _ => Real.norm_eq_abs _)
  obtain ⟨hi,hcs⟩ := mul_integral_l2 hLa hLb
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _)
  have hτ' : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hbound (x : ℝ) : ‖p x‖ ≤ a x*b x/Real.sqrt τ := by
    by_cases hx : x ∈ s
    · change τ < m x at hx
      change ‖s.indicator (fun x => e x*r x) x‖ ≤ _
      rw [indicator_of_mem (show x ∈ s from hx) _, Real.norm_eq_abs, abs_mul, le_div_iff₀ hτ']
      change |e x| * |r x| * Real.sqrt τ ≤ |e x * Real.sqrt (m x)| * |r x|
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (m x))]
      calc
        _ ≤ |e x| * |r x| * Real.sqrt (m x) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.le) (by positivity)
        _ = _ := by ring
    · change ‖s.indicator (fun x => e x*r x) x‖ ≤ _
      rw [indicator_of_not_mem hx _, norm_zero]
      exact div_nonneg (hn x) hτ'.le
  have hdom := hi.div_const (Real.sqrt τ)
  have hp : Integrable p rowMeasure := hdom.mono'
    (((hem.mul hrm).indicator hs).aestronglyMeasurable) (ae_of_all _ hbound)
  refine ⟨(integrable_indicator_iff hs).mp hp, ?_⟩
  rw [← integral_indicator hs, ← Real.norm_eq_abs]
  change ‖∫ x, p x ∂rowMeasure‖ ≤ _
  calc
    _ ≤ ∫ x, a x*b x/Real.sqrt τ ∂rowMeasure :=
      norm_integral_le_of_norm_le hdom (ae_of_all _ hbound)
    _ ≤ _ := by
      rw [integral_div]
      apply div_le_div_of_nonneg_right _ hτ'.le
      simp only [a, b, sq_abs] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg _))

/-- Assemble the small-row and retained-row controls once the unsmoothed
residual is known to reduce to the multiplier on the small rows. -/
theorem rough_residual_pairing {m β e f residual : ℝ → ℝ}
    (hm : Measurable m) (hβm : Measurable β) (hem : Measurable e)
    (hfm : Measurable f) (hrm : Measurable residual) {F E τ : ℝ}
    (hF : 0 ≤ F) (hτ : 0 < τ) (hβ : ∀ x ∈ I, β x ∈ Icc 0 (m x))
    (hf : ∀ x ∈ I, |f x| ≤ F)
    (he : MemLp (fun x => e x * Real.sqrt (m x)) 2 rowMeasure)
    (hr : MemLp residual 2 rowMeasure)
    (hE : Real.sqrt (∫ x, (e x * Real.sqrt (m x))^2 ∂rowMeasure) ≤ E)
    (hsmall : ∀ x ∈ I, m x ≤ τ → residual x = β x*f x) :
    Integrable (fun x => e x*residual x) rowMeasure ∧
    |∫ x, e x*residual x ∂rowMeasure| ≤
      F*E*Real.sqrt τ + E*Real.sqrt (∫ x, residual x^2 ∂rowMeasure)/Real.sqrt τ := by
  let s := {x | m x ≤ τ}
  let r (x : ℝ) := e x * residual x
  have hs : MeasurableSet s := measurableSet_le hm measurable_const
  have hcomp : sᶜ = {x | τ < m x} := by ext x; simp [s, not_le]
  obtain ⟨hs_i, hs_le⟩ := small_row_multiplier_pairing hm hβm hem hfm hF hτ.le hβ hf he hE
  obtain ⟨hr_i, hr_le⟩ := retained_row_pairing hm hem hrm hτ he hr hE
  have heq : (fun x => e x*β x*f x) =ᵐ[rowMeasure.restrict s] r := by
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae ae_mem_interval] with x hxs hx
    change e x*β x*f x = e x*residual x
    rw [hsmall x hx hxs, mul_assoc]
  have hleft : IntegrableOn r s rowMeasure := hs_i.congr_fun_ae heq
  have hright : IntegrableOn r sᶜ rowMeasure := by rwa [hcomp]
  have hi : Integrable r rowMeasure := integrableOn_univ.mp (by
    simpa only [union_compl_self] using hleft.union hright)
  refine ⟨hi, ?_⟩
  change |∫ x, r x ∂rowMeasure| ≤ _
  rw [← integral_add_compl hs hi]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← integral_congr_ae heq]
    exact hs_le
  · rwa [hcomp]

#print axioms retained_row_pairing
#print axioms rough_residual_pairing

end GW.LEANFULLC
