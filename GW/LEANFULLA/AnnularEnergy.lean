import GW.LEANFULLA.AnchorGeometry
import GW.LEANANN3.Population

/-! Supply the three energy inputs of the annular comparison from the
actual mixed fitting norm. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANFBALL (weightedError)
open LEANMIX (ValidCDF)
open LEANQR (symmetricRow)

/-- One error norm bounds the weighted energy and both directional
energies. The constant is uniform for a fixed lower bound on the square. -/
theorem mixed_annular_energy {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {F : ℝ → ℝ} (hF : ValidCDF F)
    {y b D κ : ℝ} (hb : 0 ≤ b) (hbD : b ≤ D) (hD : 0 < D) (hκ : 0 < κ)
    (hy₀ : 0 ≤ y-D) (hy₁ : y+2*D ≤ 1)
    (hpos : ∀ x ∈ Icc (y-D) (y+2*D), ∀ v ∈ Icc (y-D) (y+2*D), κ ≤ symmetricRow J x v) :
    let m := mixedVisitWeight s₀ s₁ J
    let μ := transformDesign η hH hI
    let E := max 1 (1/Real.sqrt (κ*D))*weightedError μ F
    MemLp (fun t => (F t-t)*Real.sqrt (m t)) 2 (volume.restrict (Icc 0 1)) ∧
      Real.sqrt (∫ t in Icc (0 : ℝ) 1, ((F t-t)*Real.sqrt (m t))^2) ≤ E ∧
      Real.sqrt (∫ d in b..D, (F (y+d)-(y+d))^2) ≤ E ∧
      Real.sqrt (∫ d in b..D, (F (y-d)-(y-d))^2) ≤ E := by
  let μ := transformDesign η hH hI
  let m := mixedVisitWeight s₀ s₁ J
  let c := κ*D
  let E₀ := weightedError μ F
  let E := max 1 (1/Real.sqrt c)*E₀
  obtain ⟨hLp, _, henergy⟩ := anchor_energy_of_mixed_design hm hH hI hd hF
  have hc : 0 < c := mul_pos hκ hD
  have hE₀ : 0 ≤ E₀ := Real.sqrt_nonneg _
  have hbound : Real.sqrt (∫ t in Icc (0 : ℝ) 1, ((F t-t)*Real.sqrt (m t))^2) ≤ E₀ :=
    henergy.ge
  have hlower (t : ℝ) (ht : t ∈ Icc (y-D) (y+D)) : c ≤ m t :=
    mixed_visit_weight_lower hd.2.2.1.continuousOn hd.2.2.2.1 hd.2.2.2.2.1
      hd.2.2.2.2.2.1 hD hy₀ hy₁ hpos ht
  obtain ⟨hp, hn⟩ := LEANANN3.directional_energy_of_visit_lower_bound hF.1.measurable hc hb hbD
    hy₀ (show y+D ≤ 1 by linarith) hlower hLp hbound
  have hE₀E : E₀ ≤ E := le_mul_of_one_le_left hE₀ (le_max_left _ _)
  have hEdir : E₀/Real.sqrt c ≤ E := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using le_max_right (1 : ℝ) (1/Real.sqrt c)) hE₀
  exact ⟨hLp, hbound.trans hE₀E, hp.trans hEdir, hn.trans hEdir⟩

#print axioms mixed_annular_energy

end GW.LEANFULLA
