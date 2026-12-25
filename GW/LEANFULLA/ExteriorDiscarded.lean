import GW.LEANFULLA.ExteriorBands

/-! The discarded count for the mixed preliminary likelihood comparison. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANFBALL LEANFBALL2 LEANBRK

/-- The same rectangle event used for the signed exterior controls the
discarded count at every centre, scale and cut. -/
theorem mixed_shortCount_le_on_rectangles {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} {cells : CellSample n} {row : LEANG1.Sample n} (hrow : reduce ∘ row = cells)
    {y Δ b : ℝ} (hrect : RectangleCounts μ cells)
    (hΔ : 0 < Δ) (hb : 10*Δ ≤ b) :
    let U := 20 * Real.log ((n:ℝ)+1)
    shortCount row y Δ b ≤ 13*n*M*Δ*b^2 +
      2*Real.sqrt (13*n*M*Δ*b^2*U) + 5*U := by
  intro U
  have hU : 0 ≤ U := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hcounts := mixed_exterior_eligible_counts hrect hrow
  let W := comparisonWindow y Δ
  let V := comparisonBand y b
  let p := (exteriorLaw μ).real (eligible false W V)
  have hb₀ : 0 ≤ b := by linarith
  have hmass := mixed_eligible_mass_le μ hJ hbase hM₀ hM false (S := W) (V := V)
    (s₀' := y-Δ/8) (s₁' := y+3*Δ) (v₀ := y-b) (v₁ := y+b) (D := 2*b)
    (by linarith) (by linarith) (by positivity)
    (fun _ h => ⟨h.1,h.2.le⟩) (fun _ h => ⟨h.1.le,h.2.le⟩)
    (fun t ht v hv => abs_le.mpr ⟨by linarith [ht.2,hv.1],by linarith [ht.1,hv.2]⟩)
  have hmass' : p ≤ 13*M*Δ*b^2 := by
    refine hmass.trans ?_
    have h : 0 ≤ M*Δ*b^2 := by positivity
    linarith only [h, show M*(2*b)*(((y+3*Δ)-(y-Δ/8))*((y+b)-(y-b))) =
      (25/2)*(M*Δ*b^2) by ring]
  have hn := mul_le_mul_of_nonneg_left hmass' ((show (0 : ℝ) ≤ n from Nat.cast_nonneg n))
  have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hn hU)
  have hcount := (abs_le.mp (hcounts false W V ordConnected_Ico ordConnected_Ioo)).2
  change (∑ i, (eligible false W V).indicator (fun _ => (1:ℝ)) (row i)) - n*p ≤
    2*Real.sqrt (n*p*U) + 5*U at hcount
  rw [shortCount_eq_rectangle]
  change (∑ i, (eligible false W V).indicator (fun _ => (1:ℝ)) (row i)) ≤ _
  have hrew : (n:ℝ)*(13*M*Δ*b^2) = 13*n*M*Δ*b^2 := by ring
  rw [hrew] at hn hroot
  linarith only [hn,hroot,hcount]

#print axioms mixed_shortCount_le_on_rectangles

end GW.LEANFULLA
