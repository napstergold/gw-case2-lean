import GW.LEANTERM.Preliminary
import GW.LEANFBALL2.Scales

/-! Quantitative terminal damping for the preliminary halving lattice. -/

open Filter Set MeasureTheory
open scoped ENNReal BigOperators

namespace GW.LEANTERM

open LEANG1 LEANMIX LEANJ4A LEANJ4C LEANFBALL LEANFBALL2 FG_GWC4

noncomputable section

/-- Verify the two buffer radii at every eligible scale on the actual
halving lattice. The fixed coarse radius may be chosen independently of
the logarithmically shrinking local buffer. -/
theorem eventual_terminal_buffers {r D α : ℝ} (hr : 0 < r) (hD : 0 < D) (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, ∀ Δ ∈ Ioc 0 (coarseRadius n),
      let b := Δ * Real.log n ^ α
      let d := halvingBuffer r n
      10*Δ ≤ b ∧ b ≤ d ∧ d ≤ D ∧ 2*(4*Δ+coarseRadius n) ≤ d := by
  have hL := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (1 : ℕ), eventual_comparison_band hr hα,
    hL.eventually_ge_atTop (r/(32*D))] with n hn hband hlarge Δ hΔ
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos hn'
  have hcoarse : 0 < coarseRadius n := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < n) _
  have hc := hband (coarseRadius n) ⟨hcoarse,le_rfl⟩
  have hD' : halvingBuffer r n ≤ D := by
    rw [halvingBuffer, div_le_iff₀ (by positivity)]
    change r/(32*D) ≤ Real.log n at hlarge
    have h := (div_le_iff₀ (by positivity : 0 < 32*D)).mp hlarge
    nlinarith only [h]
  exact ⟨(hband Δ hΔ).1,(hband Δ hΔ).2,hD', by linarith [hc.1.trans hc.2,hΔ.2]⟩

/-- The retained part of the exact penalty has the required small
prefactor at `ρ = ε*Δ`. The common rectangle bound for discarded rows
is shown separately in the same inequality. -/
theorem preliminary_terminal_lattice (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {n : ℕ} (s : Sample n) {F : ℝ → ℝ} (hF : Monotone F)
    {y Δ b d D m q M L Λ ε η : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (hbd : b ≤ d) (hdD : d ≤ D) (hD : D ≤ 1) (hq : 0 < q)
    (hy : y ∈ Icc (0:ℝ) 1) (hqy : q+4*Δ ≤ y) (hqy' : q+4*Δ ≤ 1-y)
    (hball : ∀ z, |z-y| ≤ d → |F z-z| ≤ Δ)
    (hcoarse : ∀ z, |z-y| ≤ D → |F z-z| ≤ m)
    (hbuf : 2*(4*Δ+m) ≤ d) (hε : 0 < ε) (hη : 0 ≤ η)
    (hL : 1 ≤ L) (hlog : Real.log (1/b) ≤ Λ*L) (hcubic : 1 ≤ (n:ℝ)*Δ^3)
    (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (hrect : RectangleCounts (observationLaw μ id) s (20*L)) :
    let C := Real.exp (25/16) * ((q^2)⁻¹*(13*M+240) +
        ((D/2)^2)⁻¹*(78*(Λ/Real.log 2+2)*M+960))
    let S := 13*n*M*Δ*b^2 + 2*Real.sqrt (13*n*M*Δ*b^2*(20*L)) + 5*(20*L)
    boundaryPenalty s F (comparisonLevel y Δ) (comparisonWindow y Δ)
      (comparisonBand y b) (fun i t => (comparisonGap s F y Δ b i t ^ 2)⁻¹)
        (y-Δ/4) (ε*Δ) η ≤
      C * (ε*Real.exp (-1/(16*ε))) * ((n:ℝ)*Δ^2*L) + (η/(ε*Δ))*S := by
  intro C S
  have hρ := mul_pos hε hΔ
  have hL₀ : 0 ≤ 20*L := by linarith
  have hg := preliminary_gap_lattice μ hJ hμ s hF hΔ hb hbd hdD hD hq hy hqy hqy'
    hball hcoarse hbuf hL hlog hcubic hM hJM hrect
  have he : -(Δ/16)/(ε*Δ) = -1/(16*ε) := by field_simp [hΔ.ne',hε.ne']; ring
  have hrect' : EligibleCounts (observationLaw μ id) s (20*L) := fun upper X Y hX hY =>
    eligible_count_of_rectangles (observationLaw μ id) s hrect upper hX hY
  have hs := shortCount_le_on_rectangles μ hJ hμ (y := y) hM hJM hL₀ hrect' hΔ hb
  refine (preliminary_penalty_le s F (y := y) (b := b) (Δ := Δ) (η := η) hρ).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
      (mul_le_mul_of_nonneg_left hs (by positivity))).trans_eq ?_)
  rw [he]
  dsimp [C,S]
  ring

#print axioms eventual_terminal_buffers
#print axioms preliminary_terminal_lattice

end
end GW.LEANTERM
