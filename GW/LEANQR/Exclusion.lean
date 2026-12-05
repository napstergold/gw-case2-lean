import GW.LEANJ4B.Score

/-! One sample event supplies geometric separation and the score identification
at every fixed-window cut. -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace GW.LEANQR

open LEANMIX LEANG1 LEANG2 LEANINT2

/-- The cutoff exception can exclude both deterministic window endpoints
at zero additional cost. No middle mark on the good event has both
endpoints in the window, and the raw oracle agrees with the retained one. -/
theorem separated_window (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (n : ℕ) {y r R b M : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hb : r * R ≤ b) (hM : 0 ≤ M)
    (hupper : ∀ p ∈ Ioo (y-b) (y+b) ×ˢ Ioo (y-b) (y+b), J p ≤ M) :
    let W := Ioo (y-r*R) (y+r*R)
    let B := Ioo (y-b) (y+b)
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal (16 * (n : ℝ) * M * (r * R) * b^2))
      (fun w =>
        (∀ i q, (w i).1.val q ≠ y-r*R ∧ (w i).1.val q ≠ y+r*R) ∧
        (∀ u v, LEANSW.Observation.middle u v ∈ observations w →
          (u ∈ W → v ∉ B) ∧ (v ∈ W → u ∉ B)) ∧
        (∀ u v, LEANSW.Observation.middle u v ∈ observations w → u ∈ W → v ∉ W) ∧
        (∀ x, ∀ s ∈ Icc (-R) R,
          sampleScore (observations w) id x y r R s = LEANH2.oracle y b r x R w s)) := by
  dsimp only
  have hshort := LEANI2.cutoff_exception μ hJ hμ n (mul_nonneg hr hR) hb hM hupper
  have hends : ∀ᵐ w ∂sampleLaw μ id n,
      ∀ i q, (w i).1.val q ≠ y-r*R ∧ (w i).1.val q ≠ y+r*R := by
    filter_upwards [LEANJ4B.ae_no_endpoint μ hμ n (y-r*R),
      LEANJ4B.ae_no_endpoint μ hμ n (y+r*R)] with w hlo hhi i q
    exact ⟨hlo i q, hhi i q⟩
  have hnull := LEANG3.Except.of_outer (le_of_eq (ae_iff.mp hends))
  have hWB : Ioo (y-r*R) (y+r*R) ⊆ Ioo (y-b) (y+b) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  refine (hshort.union hnull).mono (by rw [add_zero]) (fun w hw => ?_)
  refine ⟨hw.2, hw.1, fun u v huv hu hv => (hw.1 u v huv).1 hu (hWB hv), ?_⟩
  intro x s hs
  exact LEANJ4B.raw_score_eq_oracle w hr hs.2 hb (fun i q => (hw.2 i q).2) hw.1

/-- The geometric short-mark budget is the vanishing logarithmic power
used for each fixed Chernoff window. -/
theorem short_budget_scaling {n r L R M α : ℝ}
    (hL : 0 < L) (hnorm : n * r^3 * L = 1) :
    16 * n * M * (r * R) * (r * L^α)^2 = 16 * M * R * L^(2*α-1) := by
  have hn : n * r^3 = L⁻¹ := by
    rw [← one_div, eq_div_iff hL.ne']
    exact hnorm
  calc
    _ = 16*M*R*((n*r^3)*(L^α)^2) := by ring
    _ = _ := by
      rw [hn, ← Real.rpow_mul_natCast hL.le, ← Real.rpow_neg_one,
        ← Real.rpow_add hL]
      ring_nf

#print axioms separated_window
#print axioms short_budget_scaling

end GW.LEANQR
