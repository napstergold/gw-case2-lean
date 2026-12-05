import GW.LEANHALV2.Budgets

/-! Construct the actual likelihood-direction certificate on one reflected
or original compact marked row. -/

open MeasureTheory Set

namespace GW.LEANHALV2

open LEANG1 LEANMIX LEANJ4C LEANFBALL LEANFBALL2 LEANTERM FG_GWC4

noncomputable section

/-- The combined terminal and discarded costs leave a strict margin after the
oracle, fitted exterior and prefix budgets have been charged. -/
theorem preliminary_margin_on_rectangles
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {n : ℕ} {row : Sample n} {F : ℝ → ℝ} (hF : F ∈ fits row)
    {y Δ b d D coarse q M L Λ ε m : ℝ}
    (hΔ : 0 < Δ) (hb : 10*Δ ≤ b) (hbd : b ≤ d) (hdD : d ≤ D) (hD : D ≤ 1)
    (hq : 0 < q) (hy : y ∈ Icc (0:ℝ) 1) (hqy : q+4*Δ ≤ y) (hqy' : q+4*Δ ≤ 1-y)
    (hly : 5*Δ ≤ y) (hry : 5*Δ ≤ 1-y)
    (hball : ∀ z, |z-y| ≤ d → |F z-z| ≤ Δ)
    (hcoarse : ∀ z, |z-y| ≤ D → |F z-z| ≤ coarse)
    (hbuf : 2*(4*Δ+coarse) ≤ d) (hε : 0 < ε) (hL : 1 ≤ L)
    (hlog : Real.log (1/b) ≤ Λ*L) (hcubic : 1 ≤ (n:ℝ)*Δ^3)
    (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (hrect : RectangleCounts (observationLaw μ id) row (20*L))
    (hm : 0 < m) (hη : Real.exp (-1/ε) ≤ 1/2)
    (hterminal : (Real.exp (25/16) * ((q^2)⁻¹*(13*M+240) +
        ((D/2)^2)⁻¹*(78*(Λ/Real.log 2+2)*M+960))) *
        (ε*Real.exp (-1/(16*ε))) ≤ m/16)
    (hshort : discardedBudget n Δ b M L/(ε*Δ) ≤ m/8*((n:ℝ)*Δ^2*L))
    (horacle : ∀ c ∈ Icc y (y+3*Δ), 3*m/4*((n:ℝ)*Δ^2*L) ≤ retainedPrefixScore row id y Δ b c)
    (hexterior : ∀ c ∈ Icc y (y+3*Δ), -(m/8*((n:ℝ)*Δ^2*L)) ≤ fittedExterior row F y Δ b c) :
    Nonempty (SamplePrefixMargin row F y (y-Δ/4)) := by
  let T := (n:ℝ)*Δ^2*L
  let S := discardedBudget n Δ b M L
  let ρ := ε*Δ
  let η := Real.exp (-1/ε)
  have hρ : 0 < ρ := mul_pos hε hΔ
  have hn : 0 < (n:ℝ) := by
    by_contra! hh
    linarith only [mul_nonpos_of_nonpos_of_nonneg hh (pow_nonneg hΔ.le 3), hcubic]
  have hLpos : 0 < L := by linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hS : 0 ≤ S := by dsimp [S,discardedBudget]; positivity
  have hη₀ : 0 ≤ η := (Real.exp_pos _).le
  have heta : Real.exp (-Δ/ρ) = η := by
    congr 1
    dsimp [ρ]
    field_simp [hε.ne', hΔ.ne']; ring
  have hrect' : EligibleCounts (observationLaw μ id) row (20*L) := fun upper X Y hX hY =>
    eligible_count_of_rectangles (observationLaw μ id) row hrect upper hX hY
  have hs := shortCount_le_on_rectangles μ hJ hμ (y := y) hM hJM
    (show 0 ≤ 20*L by positivity) hrect' hΔ hb
  have hp := preliminary_terminal_lattice μ hJ hμ row hF.1.1 hΔ hb hbd hdD hD hq
    hy hqy hqy' hball hcoarse hbuf hε hη₀ hL hlog hcubic hM hJM hrect
  refine preliminary_margin_of_signed_budgets (A := 3*m/4*T) (E := m/8*T) (S := S)
    hF hΔ hρ hb hly hry ?_ horacle hexterior hs ?_
  · intro t ht
    exact hball t ((abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩).trans hbd)
  · have h₁ := mul_le_mul_of_nonneg_right hterminal hT.le
    have h₂ := mul_le_mul_of_nonneg_left hshort hη₀
    have h₃ := mul_le_mul_of_nonneg_right hη (show 0 ≤ m/8*T by positivity)
    have hSterm : (η/ρ)*S ≤ m/16*T := by
      change η*(S/ρ) ≤ η*(m/8*T) at h₂
      calc
        _ = η*(S/ρ) := by ring
        _ ≤ η*(m/8*T) := h₂
        _ ≤ m/16*T := by nlinarith only [h₃]
    rw [heta]
    have hp' := hp.trans (add_le_add h₁ hSterm)
    have hrem : m/2*T ≤ 3*m/4*T-m/8*T-S/ρ := by
      change S/ρ ≤ m/8*T at hshort
      linarith only [hshort, show 3*m/4*T-m/8*T-m/8*T = m/2*T by ring]
    have hremain' : m/4*T ≤ (1-η)*(3*m/4*T-m/8*T-S/ρ) := by
      have H := mul_le_mul (show (1/2:ℝ) ≤ 1-η by linarith) hrem
        (show 0 ≤ m/2*T by positivity) (show 0 ≤ 1-η by linarith)
      nlinarith only [H]
    exact hp'.trans_lt ((show m/16*T+m/16*T < m/4*T by
      nlinarith only [mul_pos hm hT]).trans_le hremain')

#print axioms preliminary_margin_on_rectangles

end
end GW.LEANHALV2
