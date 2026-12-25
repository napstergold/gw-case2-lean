import GW.LEANFULLB.FixedWindowScore
import GW.LEANFULLB.ReciprocalGrid
import GW.LEANFULLB.ShortGap
import GW.LEANFULLB.MixedPreliminary
import GW.LEANFULLA.HalvingBridge
import GW.LEANFULLA.Rectangles

/-! Put the lower-bound estimates on the same ordinary fixed-sample event. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)
open LEANFULLA (legalCells RectangleCounts cellLaw tailDensity)
open LEANFBALL (weightedError)
open LEANJ4A (preliminaryRadius)
open private ae_mixed_valid from GW.LEANFULLB.MixedFibre
open private mixed_density_caps from GW.LEANFULLB.MixedBand

set_option maxHeartbeats 800000 in
/-- The score margin, both grid bounds, the preliminary fit, and the
rectangle inequalities hold together for the original fixed-size row. -/
theorem mixed_lower_sample_events {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {v₀ y v₁ : ℝ}
    (hv₀ : 0 < v₀) (hvy : y ∈ Ioo v₀ v₁) (hv₁ : v₁ < 1) (hdiag : 0 < J (y,y)) :
    ∃ l u ε c C : ℝ, v₀ < l ∧ l < u ∧ u < v₁ ∧ 0 < ε ∧ 0 < c ∧ 0 < C ∧
      ∀ δ > 0, ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop,
        let h := ε * cubeRate n
        let L := Real.log n
        let b := h * L ^ (1/4 : ℝ)
        let H := (n : ℝ)*h^3*L
        let ρ := (n : ℝ≥0∞) • (cellBase μ).withDensity (fun x => ENNReal.ofReal (cellMass id x))
        LEANG3.Except (mixedSamples μ n) (ENNReal.ofReal δ) (fun row =>
          (∀ i, row i ∈ legalCells) ∧ RectangleCounts μ row ∧
          (∀ F ∈ maximizingCDFs row, (∀ i, 0 < cellMass F (row i)) ∧
            weightedError μ F ≤ preliminaryRadius B n) ∧
          (∀ j : Fin (windowCount l u n),
            (∑ i, shortGapWeight (windowCenter l n j) h b (row i)) < (c/8)*H ∧
            (∑ i, retainedCellWeight (windowCenter l n j) h b 1 (row i)^2) < C*n*h*L) ∧
          ∃ j : Fin (windowCount l u n), ∀ F : ℝ → ℝ,
            Monotone F → (∀ t ∈ Icc v₀ v₁, |F t-t| ≤ h/8) →
              let a := windowCenter l n j
              let f := fun x => fullRetainedWeight a h b x * windowBump a h (F (retainedCellEndpoint a h x))
              c*H ≤ (∑ i : Fin n, f (row i)) - ∫ x, f x ∂ρ) := by
  classical
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨hv₀.trans hvy.1, hvy.2.trans hv₁⟩
  obtain ⟨l, u, ε, c, hl, hlu, hu, hε, hc, hscore⟩ :=
    mixed_fixed_window_centered_score hμ hv₀ hvy hv₁ hdiag
  obtain ⟨C, hC, hinv⟩ := mixed_reciprocal_grid hμ (hv₀.trans hl) hlu (hu.trans hv₁) hε
  have hshort := mixed_short_gap_grid hμ hlu hε (show 0 < c/8 by positivity)
  obtain ⟨_, _, K, hK, hprelim⟩ := eventual_mixed_preliminary_fit hμ hy hdiag
  have hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)) := by
    obtain ⟨_, _, _, _, _, _, _, hfirst, hlast, hmiddle, _⟩ := hμ
    rw [cellBase_split, hfirst, hmiddle, hlast]
    rfl
  obtain ⟨M, hM, hm₀, hm₁, hmJ⟩ := mixed_density_caps hμ
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, LEANFULLA.withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  refine ⟨l, u, ε, c, C, hl, hlu, hu, hε, hc, hC, ?_⟩
  intro δ hδ
  let β := δ/5
  have hβ : 0 < β := by positivity
  obtain ⟨B, hB, hfit⟩ := hprelim β hβ
  refine ⟨Real.sqrt (K.toReal*16)*B, by positivity, ?_⟩
  have hsmall : 0 < ENNReal.ofReal β := ENNReal.ofReal_pos.mpr hβ
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hrectRate : Tendsto (fun n : ℕ => ENNReal.ofReal (12/((n : ℝ)+1)^4)) atTop (𝓝 0) := by
    have hpoly := (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp
      (hn.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hd := (tendsto_inv_atTop_zero.comp hpoly).const_mul (12 : ℝ)
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hd
  filter_upwards [hscore.eventually_lt_const hsmall, hinv.eventually_lt_const hsmall,
    hshort.eventually_lt_const hsmall, hfit, hrectRate.eventually_lt_const hsmall,
    eventually_ge_atTop (1 : ℕ), ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hn).eventually_ge_atTop (8*(3*M))]
    with n hs hi hg hf hr hn₁ hsize
  have he := LEANFULLA.mixed_rectangle_exception μ hbase hM hm₀ hm₁ hmJ
    (Nat.succ_le_iff.mp hn₁) hsize
  rw [LEANFULLA.mixed_samples_eq] at he
  have her := he.mono hr.le (fun _ h => h)
  have hrow : ∀ᵐ row ∂mixedSamples μ n, ∀ i, row i ∈ legalCells := by
    filter_upwards [ae_mixed_valid μ n hμ.1] with row hrow
    intro i
    have hi := hrow i
    generalize row i = x at hi ⊢
    rcases x with t | p | t <;> exact hi
  have hlegal : LEANG3.Except (mixedSamples μ n) 0 (fun row =>
      (∀ i, row i ∈ legalCells) ∧ ∀ F ∈ maximizingCDFs row, ∀ i, 0 < cellMass F (row i)) := by
    apply LEANG3.Except.of_outer
    apply le_of_eq
    apply ae_iff.mp
    filter_upwards [hrow, mixed_ae_maximizers_positive μ n hμ.1] with row hl hp
    exact ⟨hl, hp⟩
  have hs' := LEANG3.Except.of_outer hs.le
  have hi' := LEANG3.Except.of_outer (μ := mixedSamples μ n) (budget := ENNReal.ofReal β)
    (good := fun row => row ∉ ⋃ j : Fin (windowCount l u n),
    {row | C*n*(ε*cubeRate n)*Real.log n ≤ ∑ i, retainedCellWeight (windowCenter l n j)
      (ε*cubeRate n) ((ε*cubeRate n)*Real.log n^(1/4 : ℝ)) 1 (row i)^2})
    (by simpa only [not_not, setOf_mem_eq] using hi.le)
  have hg' := LEANG3.Except.of_outer (μ := mixedSamples μ n) (budget := ENNReal.ofReal β)
    (good := fun row => row ∉ ⋃ j : Fin (windowCount l u n),
    {row | (c/8)*((n : ℝ)*(ε*cubeRate n)^3*Real.log n) ≤ ∑ i, shortGapWeight (windowCenter l n j)
      (ε*cubeRate n) ((ε*cubeRate n)*Real.log n^(1/4 : ℝ)) (row i)})
    (by simpa only [not_not, setOf_mem_eq] using hg.le)
  have hbudget : (((((0 + ENNReal.ofReal β) + ENNReal.ofReal β) + ENNReal.ofReal β) +
      ENNReal.ofReal β) + ENNReal.ofReal β) ≤ ENNReal.ofReal δ := by
    rw [zero_add, ← ENNReal.ofReal_add hβ.le hβ.le,
      ← ENNReal.ofReal_add (by positivity) hβ.le, ← ENNReal.ofReal_add (by positivity) hβ.le,
      ← ENNReal.ofReal_add (by positivity) hβ.le]
    exact ENNReal.ofReal_le_ofReal (by dsimp [β]; linarith)
  refine (((((hlegal.union her).union hf).union hi').union hg').union hs').mono hbudget ?_
  rintro row ⟨⟨⟨⟨⟨⟨hl, hp⟩, hR⟩, hfit⟩, hI⟩, hG⟩, hS⟩
  refine ⟨hl, hR, ?_, ?_, hS⟩
  · intro F hF
    exact ⟨hp F hF, LEANFULLA.mixed_weighted_error_of_halving_ball hn₁ hK hB.le (hfit F hF).1⟩
  · exact fun j => ⟨lt_of_not_ge fun he => hG (mem_iUnion.mpr ⟨j, he⟩),
      lt_of_not_ge fun he => hI (mem_iUnion.mpr ⟨j, he⟩)⟩

#print axioms mixed_lower_sample_events

end GW.LEANFULLB
