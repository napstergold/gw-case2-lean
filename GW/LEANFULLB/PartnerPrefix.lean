import GW.LEANFULLB.WindowPrefix

/-! A partner-coordinate prefix bound for the absolute fitting error. -/

open MeasureTheory Set

namespace GW.LEANFULLB

/-- Use one affine side of the tent to integrate a bounded monotone
function against a difference of endpoint measures. -/
theorem monotone_unit_prefix_bound (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {l r A : ℝ} (hlr : l ≤ r) {g : ℝ → ℝ} (hg : Monotone g)
    (hrange : ∀ x ∈ Ioc l r, g x ∈ Icc 0 1)
    (hp : ∀ t ∈ Icc l r, |μ.real (Ioc l t) - ν.real (Ioc l t)| ≤ A) :
    |(∫ x in Ioc l r, g x ∂μ) - ∫ x in Ioc l r, g x ∂ν| ≤ 2*A := by
  have hmon : Monotone (fun x => g x-1) := fun _ _ h => sub_le_sub_right (hg h) _
  have htent : Set.EqOn (fun x => windowBump 0 2 (g x-1)) g (Ioc l r) := by
    intro x hx
    have ⟨h₀, h₁⟩ := hrange x hx
    simp only [windowBump, sub_zero]
    rw [abs_of_nonpos (sub_nonpos.mpr h₁),
      show (2 : ℝ)/2 - -(g x-1) = g x by ring, max_eq_right h₀]
  simpa only [setIntegral_congr_fun measurableSet_Ioc htent] using
    fitted_tent_prefix_bound μ ν hlr (by norm_num : (0 : ℝ) ≤ 2) (a := 0) hmon hp

/-- The error is the difference of bounded monotone functions, so the
same coordinate counts control its integral without needing derivatives
or continuity of the fit. -/
theorem fitted_absolute_error_prefix_bound (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {l r A : ℝ} (hlr : l ≤ r) (hl : 0 ≤ l) (hr : r ≤ 1)
    {F : ℝ → ℝ} (hF : Monotone F) (hFrange : ∀ t ∈ Ioc l r, F t ∈ Icc 0 1)
    (hp : ∀ t ∈ Icc l r, |μ.real (Ioc l t) - ν.real (Ioc l t)| ≤ A) :
    |(∫ x in Ioc l r, |F x-x| ∂μ) - ∫ x in Ioc l r, |F x-x| ∂ν| ≤ 8*A := by
  let G := fun x => max (F x) x
  have hG : Monotone G := hF.max monotone_id
  have hid (t : ℝ) (ht : t ∈ Ioc l r) : t ∈ Icc (0 : ℝ) 1 := ⟨hl.trans ht.1.le, ht.2.trans hr⟩
  have hGrange (t : ℝ) (ht : t ∈ Ioc l r) : G t ∈ Icc 0 1 :=
    ⟨(hFrange t ht).1.trans (le_max_left _ _), max_le (hFrange t ht).2 (hid t ht).2⟩
  have hFbound := monotone_unit_prefix_bound μ ν hlr hF hFrange hp
  have hGbound := monotone_unit_prefix_bound μ ν hlr hG hGrange hp
  have hIbound := monotone_unit_prefix_bound μ ν hlr monotone_id hid hp
  have heq (t : ℝ) : |F t-t| = 2*G t - F t - t := by
    rcases le_total (F t) t with ht | ht
    · simp only [abs_of_nonpos (sub_nonpos.mpr ht), G, max_eq_right ht]
      ring
    · simp only [abs_of_nonneg (sub_nonneg.mpr ht), G, max_eq_left ht]
      ring
  have hInt (ρ : Measure ℝ) [IsFiniteMeasure ρ] {g : ℝ → ℝ} (hg : Measurable g)
      (hbound : ∀ t ∈ Ioc l r, g t ∈ Icc 0 1) : IntegrableOn g (Ioc l r) ρ :=
    Integrable.of_mem_Icc 0 1 hg.aemeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono hbound)
  have hForm (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      (∫ x in Ioc l r, |F x-x| ∂ρ) =
        2*(∫ x in Ioc l r, G x ∂ρ) - (∫ x in Ioc l r, F x ∂ρ) - ∫ x in Ioc l r, x ∂ρ := by
    have hGint := hInt ρ hG.measurable hGrange
    have hFint := hInt ρ hF.measurable hFrange
    have hIint := hInt ρ measurable_id hid
    simp_rw [heq]
    have hdiff : IntegrableOn (fun x => 2*G x-F x) (Ioc l r) ρ :=
      (hGint.const_mul 2).sub hFint
    calc
      _ = (∫ x in Ioc l r, 2*G x-F x ∂ρ) - ∫ x in Ioc l r, x ∂ρ :=
        integral_sub hdiff hIint
      _ = _ := by
        have hsub : (∫ x in Ioc l r, 2*G x-F x ∂ρ) =
            (∫ x in Ioc l r, 2*G x ∂ρ) - ∫ x in Ioc l r, F x ∂ρ :=
          integral_sub (hGint.const_mul 2) hFint
        rw [hsub, integral_const_mul]
  rw [hForm μ, hForm ν]
  let dG := (∫ x in Ioc l r, G x ∂μ) - ∫ x in Ioc l r, G x ∂ν
  let dF := (∫ x in Ioc l r, F x ∂μ) - ∫ x in Ioc l r, F x ∂ν
  let dI := (∫ x in Ioc l r, x ∂μ) - ∫ x in Ioc l r, x ∂ν
  change |dG| ≤ 2*A at hGbound
  change |dF| ≤ 2*A at hFbound
  change |dI| ≤ 2*A at hIbound
  calc
    _ = |(2*dG-dF)-dI| := by congr 1; dsimp only [dG,dF,dI]; ring
    _ ≤ |2*dG-dF| + |dI| := abs_sub _ _
    _ ≤ |2*dG| + |dF| + |dI| := add_le_add_right (abs_sub _ _) _
    _ ≤ _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hGbound, hFbound, hIbound]

#print axioms monotone_unit_prefix_bound
#print axioms fitted_absolute_error_prefix_bound

end GW.LEANFULLB
