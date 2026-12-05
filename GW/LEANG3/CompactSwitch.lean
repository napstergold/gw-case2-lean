import GW.LEANG3.JointException
import GW.LEANG2.Model

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANG3

open GW.LEANG2 GW.LEANMIX

/-- Instantiate the compact-design switch on the common exception complement.
The empty-fiber geometry carries exactly the sample conditions. The two
oriented exceptions supply the missing boundary field for the full fiber. -/
theorem compact_window_exception {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (sample : Ω → Fin n → Schedule 1 × Fin 3)
    (fits : Ω → Set (ℝ → ℝ)) (onBalls : Ω → Prop) (oracle : Ω → ℝ → ℝ)
    {x y₀ r R δ ξ eRight eLeft : ℝ} {geomBudget scoreBudget : ℝ≥0∞}
    (heRight : 0 ≤ eRight) (heLeft : 0 ≤ eLeft) (hξ : 0 ≤ ξ)
    (hfit : ∀ ω F, F ∈ fits ω → ValidCDF F ∧ ∀ G, ValidCDF G →
      fullLikelihood (fun _ => 1) (sample ω) G ≤ fullLikelihood (fun _ => 1) (sample ω) F)
    (hRight : Except μ (ENNReal.ofReal eRight)
      (fun ω => ∀ F ∈ {F ∈ fits ω | onBalls ω}, x < F (y₀ + r * R)))
    (hLeft : Except μ (ENNReal.ofReal eLeft)
      (fun ω => ∀ F ∈ {F ∈ fits ω | onBalls ω}, 1 - x < 1 - F (y₀ - r * R)))
    (hGeom : Except μ geomBudget (fun ω =>
      (y₀ - r * R ∈ Ioo (0 : ℝ) 1) ∧ (y₀ + r * R ∈ Ioo (0 : ℝ) 1) ∧
        GoodWindow (observations (sample ω)) ∅ x y₀ r R δ))
    (hScore : Except μ scoreBudget
      (fun ω => ∀ F ∈ {F ∈ fits ω | onBalls ω}, ∀ s ∈ Icc (-R) R,
        |sampleScore (observations (sample ω)) F x y₀ r R s - oracle ω s| ≤ ξ)) :
    Except μ (ENNReal.ofReal (eRight + eLeft) + (geomBudget + scoreBudget))
      (fun ω => onBalls ω → δ ≤ R ∧ ∀ F ∈ fits ω,
        ∃ h : GW.LEANINT.SeparatedFit F x y₀ r R δ, ∀ s ∈ Icc (-R) R,
          |GW.LEANSW.retainedProcess h.count h.coord h.mark x y₀ r s - oracle ω s| ≤ ξ) := by
  refine (window_exception fits onBalls _ (fun F => F (y₀ - r * R))
    (fun F => F (y₀ + r * R)) x _ heRight heLeft hRight hLeft hGeom hScore).mono le_rfl ?_
  intro ω h hBalls
  obtain ⟨⟨ha, hb, geometry⟩, hScoreω, hBoundary⟩ := h hBalls
  have good : GoodWindow (observations (sample ω)) (fits ω) x y₀ r R δ :=
    { geometry with boundary := hBoundary }
  exact compact_switch_inputs_on_good (hfit ω) ha hb good
    (fun F hF s hs => ENNReal.ofReal_le_ofReal (hScoreω F ⟨hF, hBalls⟩ s hs)) hξ le_rfl

#print axioms compact_window_exception

end GW.LEANG3
