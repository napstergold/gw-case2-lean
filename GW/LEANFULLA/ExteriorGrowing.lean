import GW.LEANG3.JointException

/-! Summation of the exterior-error budgets for growing comparison prefixes. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open private dyadic_cover from GW.LEANP11.Bracketing

/-- If a data-only envelope on the parent of a dyadic block has mean
at most proportional to its length, all blocks obey a quadratic error
bound outside one measurable exception. -/
theorem mixed_exterior_dyadic_markov {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {a δ τ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (V : ℕ → Ω → ℝ) (hV : ∀ j, Measurable (V j))
    (hmean : ∀ j : ℕ, (∫⁻ s, ENNReal.ofReal (V j s) ∂P) ≤
      ENNReal.ofReal (δ * (a * (2 : ℝ)^j))) :
    LEANG3.Except P (ENNReal.ofReal (2*δ/(τ*a)))
      (fun s => ∀ j : ℕ, V j s < τ*(a*(2:ℝ)^j)^2) := by
  let d (j : ℕ) := τ*(a*(2:ℝ)^j)^2
  let bad (j : ℕ) := {s | ENNReal.ofReal (d j) ≤ ENNReal.ofReal (V j s)}
  have hd (j : ℕ) : 0 < d j := by dsimp [d]; positivity
  refine ⟨⋃ j, bad j,
    MeasurableSet.iUnion (fun j => measurableSet_le measurable_const (hV j).ennreal_ofReal),
    ?_, ?_⟩
  · intro s hs j
    by_contra! hj
    exact hs (mem_iUnion.mpr ⟨j, ENNReal.ofReal_le_ofReal hj⟩)
  · have hc : 0 ≤ δ/(τ*a) := by positivity
    have htail (j : ℕ) : P (bad j) ≤ ENNReal.ofReal ((δ/(τ*a))*(1/2)^j) := by
      calc
        _ ≤ (∫⁻ s, ENNReal.ofReal (V j s) ∂P) / ENNReal.ofReal (d j) :=
          meas_ge_le_lintegral_div (hV j).ennreal_ofReal.aemeasurable
            (by simp [(hd j).not_le]) ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (δ*(a*(2:ℝ)^j)) / ENNReal.ofReal (d j) :=
          ENNReal.div_le_div_right (hmean j) _
        _ = _ := by
          rw [← ENNReal.ofReal_div_of_pos (hd j)]
          congr 1
          dsimp [d]
          rw [div_pow, one_pow]
          field_simp
          ring
    calc
      _ ≤ ∑' j, P (bad j) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((δ/(τ*a))*(1/2)^j) := ENNReal.tsum_le_tsum htail
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hc (by positivity))
          ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
            (by norm_num)).mul_left (δ/(τ*a))), tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
        congr 1
        ring

/-- A parent majorant controls every prefix in its clipped dyadic block.
The deterministic part can depend on the fit as long as its coefficient
is bounded uniformly by the fitting event. -/
theorem mixed_exterior_all_prefixes {Ω Fit : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {a A δ τ θ : ℝ} (ha : 1 ≤ a)
    (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (V : ℕ → Ω → ℝ) (hV : ∀ j, Measurable (V j))
    (hmean : ∀ j : ℕ, (∫⁻ s, ENNReal.ofReal (V j s) ∂P) ≤
      ENNReal.ofReal (δ * (a * (2 : ℝ)^j)))
    (admissible : Ω → Fit → Prop) (error : Ω → Fit → ℝ → ℝ)
    (herror : ∀ j : ℕ, ∀ s F, admissible s F → ∀ p ∈ Icc 0 (min (2*(a*(2:ℝ)^j)) A),
      |error s F p| ≤ V j s + θ*p) :
    LEANG3.Except P (ENNReal.ofReal (2*δ/(τ*a)))
      (fun s => ∀ F, admissible s F → ∀ p ∈ Icc a A, |error s F p| < τ*p^2 + θ*p) := by
  have ha₀ := zero_lt_one.trans_le ha
  refine (mixed_exterior_dyadic_markov P ha₀ hδ hτ V hV hmean).mono le_rfl ?_
  intro s hs F hF p hp
  obtain ⟨j, hj, hj'⟩ := dyadic_cover ha₀ hp.1
  have hbound := herror j s F hF p ⟨ha₀.le.trans hp.1, le_min hj' hp.2⟩
  have hsq := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ a*(2:ℝ)^j by positivity) hj 2) hτ.le
  exact hbound.trans_lt (add_lt_add_right ((hs j).trans_le hsq) _)

#print axioms mixed_exterior_dyadic_markov
#print axioms mixed_exterior_all_prefixes

end GW.LEANFULLA
