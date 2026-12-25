import GW.LEANFULLA.FixedOracleWindow

/-! Portmanteau bounds for the two oracle-gap events on the finite mixed row. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANH3 LEANG5
open LEANINT (oracleGapSet windowMin)
open private measurableEmbedding_mixed_row from GW.LEANFULLA.FixedOracleWindow

/-- For a fixed window, the two gap probabilities approach the two
Brownian minimizer sign probabilities from below after choosing the
inner intervals and the score tolerance. -/
theorem eventual_mixed_fixed_oracle_gaps {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (hJ : 0 < J (y,y)) (z : ℝ) {R : ℕ} (hR : 0 < R) {ε : ℝ}
    (hε : 0 < ε) :
    let σ := Real.sqrt (2*J (y,y)/3)
    let score := oracleScore (B := continuousDyadic) σ z
    let Q := LEANI1.brownianProbability.toMeasure
    ∃ δ ξ : ℝ, 0 < δ ∧ δ < (R:ℝ) ∧ 0 < ξ ∧ ∀ᶠ n : ℕ in atTop,
      Q.real {ω | 0 < windowMin R (score ω)} - ε ≤
        (cellSampleLaw μ n).real (oracleGapSet (mixedOracleWindow y (5/12) z R n) R ξ (Icc (-(R:ℝ)) δ)) ∧
      1 - Q.real {ω | 0 < windowMin R (score ω)} - ε ≤
        (cellSampleLaw μ n).real (oracleGapSet (mixedOracleWindow y (5/12) z R n) R ξ (Icc (-δ) R)) := by
  intro σ score Q
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨δ,ξ,hδ,hδR,hξ,hgap⟩ := LEANINT2.oracle_gaps_of_window_limit hR
    (mixed_oracle_window_limit hμ hy (by norm_num : (1:ℝ)/3 < 5/12)
      (by norm_num : (5:ℝ)/12 < 1) hR z)
    (fun q => oracleScore_measurable measurable_continuousDyadic σ z q)
    (oracle_window_unique measurable_continuousDyadic continuousDyadic_finiteIndependentIncrements
      (fun _ _ => continuousDyadic_increment_law) ae_continuous_continuousDyadic hσ z R)
    (oracle_window_nonzero measurable_continuousDyadic continuousDyadic_finiteIndependentIncrements
      (fun _ _ => continuousDyadic_increment_law) ae_continuous_continuousDyadic hσ z hR) hε
  refine ⟨δ,ξ,hδ,hδR,hξ,?_⟩
  filter_upwards [hgap] with n hn
  have hprob (side : Set ℝ) :
      (mixedOracleRowsProbability hμ n).toMeasure.real
        (oracleGapSet (fun w => mixedOracleWindow y (5/12) z R w.1 w.2) R ξ side) =
      (cellSampleLaw μ n).real (oracleGapSet (mixedOracleWindow y (5/12) z R n) R ξ side) := by
    unfold Measure.real
    change (((cellSampleLaw μ n).map (Sigma.mk n))
        (oracleGapSet (fun w => mixedOracleWindow y (5/12) z R w.1 w.2) R ξ side)).toReal = _
    rw [(measurableEmbedding_mixed_row n).map_apply]
    rfl
  exact ⟨hn.1.trans_eq (hprob _),hn.2.trans_eq (hprob _)⟩

#print axioms eventual_mixed_fixed_oracle_gaps

end GW.LEANFULLA
