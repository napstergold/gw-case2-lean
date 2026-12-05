import GW.LEANINT5.Main
import GW.LEANJ4B.Boundary
import GW.LEANJ4B.Score

/-! Assemble the switch estimates on the finite sample law and absorb the
retention error separately from the fitted exterior error. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANINT6

open LEANG1 LEANG2 LEANG3 LEANI2 LEANINT2 LEANINT3 LEANJ4B LEANMIX

/-- For a fixed window, replacing the true-exterior score by the retained
oracle costs an arbitrarily small exception on the actual sample law. -/
theorem eventual_raw_score_eq_retained
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    {y : ℝ} (hcj : ContinuousAt j (y, y)) (z : ℝ) (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Except (sampleLaw μ id n) (ENNReal.ofReal ε)
      (fun w => ∀ s ∈ Icc (-(R : ℝ)) R,
        sampleScore (observations w) id (LEANINT.testLevel y z n) y (radius n) R s =
          LEANH2.oracle y (radius n * Real.log n ^ (5 / 12 : ℝ)) (radius n)
            (LEANINT.testLevel y z n) R w s) := by
  let α : ℝ := 5 / 12
  let b : ℕ → ℝ := fun n => radius n * Real.log n ^ α
  let M := max 0 (j (y, y) + 1)
  have hM : 0 ≤ M := le_max_left _ _
  obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.mp hcj 1 zero_lt_one
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hwidth := ((tendsto_rpow_atTop (show 0 < α by norm_num [α])).comp
    (Real.tendsto_log_atTop.comp hnat)).eventually_ge_atTop (R : ℝ)
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := (LeanHalv.power_log_vanishes (by norm_num : -(1 / 3 : ℝ) < 0)
      (α - 1/3)).comp hnat
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn'
    have hl := Real.log_pos hn'
    dsimp [b, radius]
    rw [Real.mul_rpow hn0.le hl.le, mul_inv, ← Real.rpow_neg hn0.le,
      ← Real.rpow_neg hl.le, mul_assoc, ← Real.rpow_add hl]
    ring_nf
  have hbudget : Tendsto (fun n : ℕ => 16 * (n : ℝ) * M * (radius n * R) * b n ^ 2)
      atTop (𝓝 0) := by
    have h := ((LeanHalv.log_power_vanishes (show 2 * α - 1 < 0 by norm_num [α])).comp
      hnat).const_mul (16 * M * R)
    have h' : Tendsto (fun n : ℕ => 16 * M * R * (Real.log n)^(2*α-1)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using h
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn'
    have hl := Real.log_pos hn'
    have hcube : (n : ℝ) * radius n ^ 3 = (Real.log n)⁻¹ := by
      have heq : (((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) =
          (n : ℝ) * Real.log n := by
        rw [← Real.rpow_mul_natCast (mul_nonneg hn0.le hl.le) (1 / 3) 3]
        norm_num
      rw [radius, inv_pow, heq]
      field_simp
    change 16 * M * R * (Real.log n)^(2*α-1) = 16 * (n : ℝ) * M * (radius n * R) * b n^2
    calc
      _ = 16 * M * R * ((Real.log n)⁻¹ * ((Real.log n)^α)^2) := by
        congr 1
        rw [← Real.rpow_mul_natCast hl.le α 2, ← Real.rpow_neg_one, ← Real.rpow_add hl]
        ring_nf
      _ = _ := by rw [← hcube]; dsimp [b]; ring
  filter_upwards [hwidth, (tendsto_order.1 hb).2 η hη,
    (tendsto_order.1 hbudget).2 ε hε, eventually_gt_atTop (1 : ℕ)] with n hw hs he hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ radius n :=
    inv_nonneg.mpr (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.log_pos hn').le) _)
  have hupper : ∀ p ∈ Ioo (y - b n) (y + b n) ×ˢ Ioo (y - b n) (y + b n), j p ≤ M := by
    intro p hp
    have hd : dist p (y, y) < η := by
      change max (dist p.1 y) (dist p.2 y) < η
      rw [max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    exact (show j p ≤ j (y,y) + 1 by
      have h := (abs_lt.mp (by simpa only [Real.dist_eq] using hnear hd)).2
      linarith).trans (le_max_right _ _)
  exact (raw_oracle_exception μ hj hμ n hr (Nat.cast_nonneg R)
    (mul_le_mul_of_nonneg_left hw hr) hM hupper).mono
    (ENNReal.ofReal_le_ofReal he.le) (fun _ h => h)

/-- A common fit predicate, chosen before the window grows, controls the
finite-row fit, boundary and raw-score exceptions. -/
def FiniteRowBudgets (μ : Measure (Schedule 1)) (y : ℝ) : Prop :=
  ∀ z ε : ℝ, 0 < ε →
    ∃ balls : (n : ℕ) → (ℝ → ℝ) → Prop,
      (∀ᶠ n : ℕ in atTop, Except (sampleLaw μ id n) (ENNReal.ofReal ε)
        (fun w => ∀ F ∈ fits w, balls n F)) ∧
      ∀ᶠ R : ℕ in atTop, ∀ ξ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        Except (sampleLaw μ id n) (ENNReal.ofReal ε)
          (fun w => ∀ F ∈ fits w, balls n F →
            LEANINT.testLevel y z n < F (y + radius n * R) ∧
            F (y - radius n * R) < LEANINT.testLevel y z n) ∧
        Except (sampleLaw μ id n) (ENNReal.ofReal ε)
          (fun w => ∀ F ∈ fits w, balls n F → ∀ s ∈ Icc (-(R : ℝ)) R,
            |sampleScore (observations w) F (LEANINT.testLevel y z n) y (radius n) R s -
              sampleScore (observations w) id (LEANINT.testLevel y z n) y (radius n) R s| ≤ ξ)

/-- Use a single predicate on fits to connect the ball, both boundaries,
and raw score comparisons. The reflected estimate can be transported
into the left boundary before applying this theorem. -/
theorem analytic_budgets_of_finite_rows
    (d : Observation) (μ : Measure (Schedule 1)) (hprob : IsProbabilityMeasure μ)
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    {y : ℝ} (hcj : ContinuousAt j (y, y))
    (hrows : FiniteRowBudgets μ y) :
    AnalyticBudgets (rowProbability d μ hprob) y (retainedOracle y (5 / 12)) := by
  letI := hprob
  intro z ε hε
  let e := ε / 5
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨balls, hfit, hR⟩ := hrows z e he
  filter_upwards [hR] with R hR
  intro δ ξ hδ hδR hξ
  filter_upwards [hfit, hR ξ hξ, eventual_raw_score_eq_retained μ hj hμ hcj z R he]
    with n hfit hrow hcut
  have pull {p : Sample n → Prop} {b : ℝ≥0∞} (h : Except (sampleLaw μ id n) b p) :
      Except (rowProbability d μ hprob n : Measure Outcomes) b
        (fun ω => p (samplePrefix n ω)) := by
    apply except_map_pullback (measurable_prefix n)
    rwa [rowProbability_prefix d μ hprob n]
  refine ⟨fun ω => ∀ F ∈ fits (samplePrefix n ω), balls n F,
    ENNReal.ofReal e, ENNReal.ofReal e + ENNReal.ofReal e, e, e, he.le, he.le,
    ?_, pull hfit, ?_, ?_, ?_⟩
  · rw [← ENNReal.ofReal_add he.le he.le,
      ← ENNReal.ofReal_add (add_nonneg he.le he.le) (add_nonneg he.le he.le),
      ← ENNReal.ofReal_add he.le (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [e]
    linarith
  · exact (pull hrow.1).mono le_rfl (fun ω h F hF => (h F hF.1 (hF.2 F hF.1)).1)
  · refine (pull hrow.1).mono le_rfl (fun ω h F hF => ?_)
    linarith only [(h F hF.1 (hF.2 F hF.1)).2]
  · refine (pull (hrow.2.union hcut)).mono le_rfl (fun ω h F hF s hs => ?_)
    change |sampleScore (observations (samplePrefix n ω)) F (LEANINT.testLevel y z n)
        y (radius n) R s - LEANH2.oracle y (radius n * Real.log n ^ (5 / 12 : ℝ))
          (radius n) (LEANINT.testLevel y z n) R (samplePrefix n ω) s| ≤ ξ
    rw [← h.2 s hs]
    exact h.1 F hF.1 (hF.2 F hF.1) s hs

private noncomputable def padding : Observation := by
  let visits : Fin 2 → ℝ := fun i => ((i.val : ℝ) + 1) / 3
  refine ⟨⟨visits, ?_, ?_⟩, 0⟩
  · intro i j hij
    have h : (i.val : ℝ) < j.val := by exact_mod_cast hij
    dsimp [visits]
    linarith
  · intro i
    have h₁ : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have h₂ : (i.val : ℝ) < 2 := by exact_mod_cast i.isLt
    show 0 < visits i ∧ visits i < 1
    dsimp [visits]
    exact ⟨by linarith, by linarith⟩

/-- The compact-design limit on finite sample laws for every measurable
selection from the maximizing fiber, including arbitrary monotone interpolation. -/
theorem compact_design_of_finite_rows
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀, t₀))
    (chooseFit : (n : ℕ) → Sample n → ℝ → ℝ)
    (hvalue : ∀ n, Measurable (fun s => chooseFit n s (cdf ν t₀))) :
    let y := cdf ν t₀
    let μ := compactScheduleLaw a b k (cdf ν)
    letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
    FiniteRowBudgets μ y →
    (∀ n, ∀ᵐ s ∂sampleLaw μ id n, chooseFit n s ∈ fits s) →
    let scaled := fun (n : ℕ) s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (chooseFit n s y - y)
    let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨sampleLaw μ id n, sampleLaw_probability μ LEANMIX.validCDF_id n⟩ :
        ProbabilityMeasure (Sample n))
          (measurable_const.mul ((hvalue n).sub measurable_const) :
            Measurable (scaled n)).aemeasurable) atTop
      (𝓝 (chernoffLaw.map (measurable_const.mul measurable_id :
        Measurable dilation).aemeasurable)) := by
  intro y μ hrows hfit
  obtain ⟨_, j, hj, hcj, _, hμ⟩ :=
    compact_design_density_version ht hf hpos ν hν k hk hkpos
  exact LEANINT5.compact_design_of_analytic_budgets ht hf hpos ν hν k hk hkpos
    padding chooseFit hvalue hfit
    (analytic_budgets_of_finite_rows padding μ
      (LEANINT4.compact_schedule_probability ht hf hpos ν hν k) hj hμ hcj hrows)

/-- The representative has the Chernoff limit if the three remaining
finite-row estimates hold under the compact sampling law. -/
theorem compact_representative_of_finite_rows
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀, t₀)) :
    let y := cdf ν t₀
    let μ := compactScheduleLaw a b k (cdf ν)
    letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
    FiniteRowBudgets μ y →
    let hvalue (n : ℕ) : Measurable (fun s : Sample n => LEANH4.representative s y) :=
      LEANH4.measurable_representative.comp (measurable_id.prodMk measurable_const)
    let scaled := fun (n : ℕ) s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (LEANH4.representative s y - y)
    let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨sampleLaw μ id n, sampleLaw_probability μ LEANMIX.validCDF_id n⟩ :
        ProbabilityMeasure (Sample n))
          (measurable_const.mul ((hvalue n).sub measurable_const) :
            Measurable (scaled n)).aemeasurable) atTop
      (𝓝 (chernoffLaw.map (measurable_const.mul measurable_id :
        Measurable dilation).aemeasurable)) := by
  intro y μ hrows
  exact compact_design_of_finite_rows ht hf hpos ν hν k hk hkpos
    (fun _ => LEANH4.representative)
    (fun _ => LEANH4.measurable_representative.comp (measurable_id.prodMk measurable_const))
    hrows (fun _ => Filter.Eventually.of_forall LEANH4.representative_mem_fits)

#print axioms eventual_raw_score_eq_retained
#print axioms analytic_budgets_of_finite_rows
#print axioms compact_design_of_finite_rows
#print axioms compact_representative_of_finite_rows
#print axioms LEANINT5.compact_design_of_analytic_budgets
#print axioms LEANINT5.compact_representative_of_analytic_budgets

end GW.LEANINT6
