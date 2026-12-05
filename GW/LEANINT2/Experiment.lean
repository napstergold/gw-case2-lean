import GW.LEANINT2.Main

/-! Realize each i.i.d. compact-design sample law on one common space. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANINT2

variable {Θ : Type*} [MeasurableSpace Θ]

abbrev Outcomes := ℕ → LEANG1.Observation

def samplePrefix (n : ℕ) (ω : Outcomes) : LEANG1.Sample n := fun i => ω i.val

theorem measurable_prefix (n : ℕ) : Measurable (samplePrefix n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)

private def extend (d : LEANG1.Observation) {n : ℕ} (s : LEANG1.Sample n) : Outcomes :=
  fun i => if h : i < n then s ⟨i, h⟩ else d

private theorem measurable_extend (d : LEANG1.Observation) (n : ℕ) :
    Measurable (extend d : LEANG1.Sample n → Outcomes) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i < n
  · simpa only [extend, dif_pos hi] using
      (measurable_pi_apply (⟨i, hi⟩ : Fin n) :
        Measurable (fun s : LEANG1.Sample n => s ⟨i, hi⟩))
  · simpa only [extend, dif_neg hi] using
      (measurable_const : Measurable (fun _ : LEANG1.Sample n => d))

/-- Each row uses its actual finite product law. Values beyond that row
are irrelevant to the observed experiment. -/
noncomputable def rowProbability (d : LEANG1.Observation)
    (μ : Measure (LEANMIX.Schedule 1)) (hμ : IsProbabilityMeasure μ) (n : ℕ) :
    ProbabilityMeasure Outcomes :=
  letI : IsProbabilityMeasure μ := hμ
  ProbabilityMeasure.map
    (⟨LEANG1.sampleLaw μ id n, LEANG1.sampleLaw_probability μ LEANMIX.validCDF_id n⟩ :
      ProbabilityMeasure (LEANG1.Sample n)) (measurable_extend d n).aemeasurable

theorem rowProbability_prefix (d : LEANG1.Observation)
    (μ : Measure (LEANMIX.Schedule 1)) (hμ : IsProbabilityMeasure μ) (n : ℕ) :
    (rowProbability d μ hμ n : Measure Outcomes).map (samplePrefix n) = LEANG1.sampleLaw μ id n := by
  change ((LEANG1.sampleLaw μ id n).map (extend d)).map (samplePrefix n) = _
  rw [Measure.map_map (measurable_prefix n) (measurable_extend d n)]
  have h : samplePrefix n ∘ extend d = id := by
    funext s i
    simp only [Function.comp_apply, samplePrefix, extend, dif_pos i.isLt, id_eq,
      Fin.eta]
  rw [h, Measure.map_id]

/-- Package the original compact-design experiment, exact diagonal, and
common-space laws. The weak-limit assembly can use these laws directly. -/
theorem compact_sampling_rows {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (LEANG1.originalDesign a b k)]
    (d : LEANG1.Observation) :
    let F := cdf ν
    let μ := LEANG1.compactScheduleLaw a b k F
    ∃ q : ℝ → ℝ, ∃ hμ : IsProbabilityMeasure μ,
      F t₀ ∈ Ioo (0 : ℝ) 1 ∧
      LEANG1.quantileDensity q f k (F t₀, F t₀) = k (t₀, t₀) / f t₀ ^ 2 ∧
      ∀ n, (rowProbability d μ hμ n : Measure Outcomes).map (samplePrefix n) =
        (Measure.pi (fun _ : Fin n => μ.prod ν)).map (fun s i => LEANG1.observe q (s i)) := by
  obtain ⟨q, _, _, _, hdiag, hy, hμ, hs⟩ := LEANG1.compact_experiment ht hcont hpos ν hν k
  exact ⟨q, hμ, hy, hdiag, fun n => (rowProbability_prefix d _ hμ n).trans (hs n).symm⟩

/-- Conditional Theorem 1 with the manuscript's compact sampling law and scale. -/
theorem compact_design_from_sampling
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (LEANG1.originalDesign a b k)]
    (hk : 0 < k (t₀, t₀)) (d : LEANG1.Observation)
    (H : Measure Θ) [IsProbabilityMeasure H]
    (B : ℝ≥0 → Θ → ℝ) (hm : ∀ t, Measurable (B t))
    (hi : LEANBM2.FiniteIndependentIncrements B H)
    (hl : ∀ s t : ℝ≥0, s ≤ t → H.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (hc : ∀ᵐ ω ∂H, Continuous (B · ω))
    {σ : ℝ} (hσ : 0 < σ) (hvar : σ ^ 2 = 2 * (k (t₀, t₀) / f t₀ ^ 2) / 3)
    (chooseFit : ℕ → Outcomes → ℝ → ℝ)
    (hvalue : ∀ n, Measurable (fun ω => chooseFit n ω (cdf ν t₀)))
    (oracle : ℝ → ℕ → ℕ → Outcomes → ℝ → ℝ) :
    let y := cdf ν t₀
    let μ := LEANG1.compactScheduleLaw a b k (cdf ν)
    ∀ hμ : IsProbabilityMeasure μ,
      let P := rowProbability d μ hμ
      (∀ n, ∀ᵐ ω ∂(P n : Measure Outcomes), chooseFit n ω ∈ LEANG1.fits (samplePrefix n ω)) →
      (∀ z R, 0 < R →
        WindowLimit P ⟨H.prod H, inferInstance⟩ R (LEANG5.oracleScore (B := B) σ z) (oracle z R)) →
      (∀ z ε, 0 < ε → ∀ᶠ R : ℕ in atTop,
        ∀ δ ξ : ℝ, 0 < δ → δ < (R : ℝ) → 0 < ξ → ∀ᶠ n in atTop,
          LEANG3.Except (P n : Measure Outcomes) (ENNReal.ofReal ε)
            (fun ω => SwitchReady (samplePrefix n ω) y z R δ ξ (oracle z R n ω))) →
      let Z : ProbabilityMeasure ℝ :=
        ProbabilityMeasure.map (⟨H.prod H, inferInstance⟩ : ProbabilityMeasure (Θ × Θ))
          (LEANBM.measurable_chernoff (fun q => LEANBM.measurable_twoSided hm q)).aemeasurable
      let scaled := fun (n : ℕ) ω => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) * (chooseFit n ω y - y)
      let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
      Tendsto (fun n => (P n).map
        (measurable_const.mul ((hvalue n).sub measurable_const) :
          Measurable (scaled n)).aemeasurable) atTop
        (𝓝 (Z.map (measurable_const.mul measurable_id : Measurable dilation).aemeasurable)) := by
  obtain ⟨_, _, hy, _, _⟩ := compact_sampling_rows ht hcont hpos ν hν k d
  intro y μ hμ P hfit hwindow hswitch
  exact compact_design_of_window_estimates P H B hm hi hl hc samplePrefix measurable_prefix
    chooseFit hy hfit hvalue hσ (hpos _ (Ioo_subset_Icc_self ht)) hk hvar rfl oracle hwindow hswitch

#print axioms measurable_prefix
#print axioms rowProbability_prefix
#print axioms compact_sampling_rows
#print axioms compact_design_from_sampling

end GW.LEANINT2
