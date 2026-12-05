import GW.LEANJ4A.Halving
import GW.LEANJ4C.Oriented

/-! The compact fitting-ball input of FG_GWC4 §7, using a two-orientation
prefix-margin certificate on the actual occupied-cell row. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFBALL

open LEANG1 LEANINT2 LEANMIX LEANJ4A LEANJ4C LEANH4

noncomputable def weightedErrorSq (design : Design) (F : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, sqError F id x ∂rowMeasure design

/-- The square root of the manuscript's integrated weighted squared error.
On the fitting event the integral is finite. -/
noncomputable def weightedError (design : Design) (F : ℝ → ℝ) : ℝ :=
  Real.sqrt (weightedErrorSq design F).toReal

theorem weightedError_le {design : Design} {F : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : weightedErrorSq design F ≤ 128 * ENNReal.ofReal (b ^ 2)) :
    weightedError design F ≤ Real.sqrt 128 * b := by
  have h' : weightedErrorSq design F ≤ ENNReal.ofReal (128 * b ^ 2) := by
    rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 128), ENNReal.ofReal_ofNat]
  unfold weightedError
  calc
    _ ≤ Real.sqrt ((ENNReal.ofReal (128 * b ^ 2)).toReal) :=
      Real.sqrt_le_sqrt (ENNReal.toReal_mono ENNReal.ofReal_ne_top h')
    _ = Real.sqrt 128 * b := by
      rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hb]

/-- The paper's preliminary weighted ball on the exact compact sample law. -/
theorem eventual_weighted_fitting_ball
    (d : Observation) (design : Design) (hprob : IsProbabilityMeasure (design 1))
    (htwo : ∀ n ≠ 1, design n = 0)
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : (design 1).map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (rowProbability d (design 1) hprob n : Measure Outcomes)
        (ENNReal.ofReal ε) (fun ω => ∀ F ∈ fits (samplePrefix n ω),
          weightedError design F ≤ preliminaryRadius B n) := by
  obtain ⟨B, hB, hball⟩ :=
    eventual_compact_preliminary_ball d (design 1) hprob hj hμ hM₀ hM hε
  refine ⟨Real.sqrt 128 * B, by positivity, ?_⟩
  filter_upwards [hball, eventually_gt_atTop (1 : ℕ)] with n h hn
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 ≤ preliminaryRadius B n := by
    unfold preliminaryRadius
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg hn₁.le) _)
  refine (weighted_ball_of_preliminary d design hprob htwo h).mono le_rfl ?_
  intro ω hw F hF
  simpa only [preliminaryRadius, mul_assoc] using weightedError_le hb (hw F hF)

/-- Use point-value reflection, which preserves the maximizing fibre even
when the interpolation jumps at the deterministic centre. -/
theorem single_scale_of_prefix_margins {n : ℕ} {row : Sample n} {F : ℝ → ℝ} {y Δ : ℝ}
    (hF : F ∈ fits row)
    (right : SamplePrefixMargin row F y (y - Δ / 4))
    (left : SamplePrefixMargin (reflectSample row) (reflectFit F) (1 - y) (1 - y - Δ / 4)) :
    |F y - y| < Δ / 4 := by
  apply GW.LeanHalv.single_scale_error (strict_right_of_margin hF right)
  have hleft := strict_right_of_margin (reflect_mem_fits hF) left
  simpa [reflectFit] using hleft

/-- The two radii consumed by the level-set peeling argument. -/
def inFittingBalls (design : Design) (y d B K : ℝ) (n : ℕ) (F : ℝ → ℝ) : Prop :=
  weightedError design F ≤ preliminaryRadius B n ∧
    GW.LeanHalv.fitsOn F y d (fittingFloor K n)

/-- On a common measurable event, it suffices to provide the concrete
one-sided prefix margins at the eligible halving centres in both orientations. -/
theorem eventual_fitting_balls_of_prefix_margins
    (d : Observation) (design : Design) (hprob : IsProbabilityMeasure (design 1))
    (htwo : ∀ n ≠ 1, design n = 0)
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : (design 1).map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {y r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hlower : ENNReal.ofReal c • (volume : Measure ℝ).restrict (Icc (y - 2*r) (y + 2*r))
      ≤ rowMeasure design)
    (margins : ∀ B > 0, ∃ K > 0, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (rowProbability d (design 1) hprob n : Measure Outcomes) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ fits (samplePrefix n ω),
          weightedErrorSq design F ≤ 128 * ENNReal.ofReal (preliminaryRadius B n ^ 2) →
          GW.LeanHalv.fitsOn F y r (coarseRadius n) →
          ∀ k : ℕ, fittingFloor K n ≤ coarseRadius n / 2 ^ k →
            ∀ s ∈ halvingGrid n, s ∈ Icc (y - r/4) (y + r/4) →
              (∀ t ∈ Icc (s - halvingBuffer r n) (s + halvingBuffer r n),
                |F t - t| ≤ coarseRadius n / 2 ^ k) →
              let Δ := coarseRadius n / 2 ^ k
              Nonempty (SamplePrefixMargin (samplePrefix n ω) F s (s - Δ / 4)) ∧
              Nonempty (SamplePrefixMargin (reflectSample (samplePrefix n ω)) (reflectFit F)
                (1 - s) (1 - s - Δ / 4))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (rowProbability d (design 1) hprob n : Measure Outcomes) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ fits (samplePrefix n ω),
          inFittingBalls design y (r / 8) B K n F) := by
  obtain ⟨B, hB, K, hK, hball⟩ := eventual_local_fitting_balls_of_single_scale
    d design hprob htwo hj hμ hM₀ hM hr hc hlower (by
      intro B hB
      obtain ⟨K, hK, hm⟩ := margins B hB
      refine ⟨K, hK, fun ε hε => ?_⟩
      filter_upwards [hm ε hε] with n hn
      exact hn.mono le_rfl (fun _ hw F hF hglobal hc k hk s hs hy hloc => by
        obtain ⟨⟨right⟩, ⟨left⟩⟩ := hw F hF hglobal hc k hk s hs hy hloc
        exact (single_scale_of_prefix_margins hF right left).le)) hε
  refine ⟨Real.sqrt 128 * B, by positivity, 2 * K, by positivity, ?_⟩
  filter_upwards [hball, eventually_gt_atTop (1 : ℕ)] with n hn hn'
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn'
  have hb : 0 ≤ preliminaryRadius B n := by
    unfold preliminaryRadius
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg hn₁.le) _)
  refine hn.mono le_rfl (fun _ hw F hF => ?_)
  obtain ⟨hg, hl⟩ := hw F hF
  exact ⟨by simpa only [preliminaryRadius, mul_assoc] using weightedError_le hb hg,
    by simpa only [show r / 4 / 2 = r / 8 by ring, fittingFloor, mul_assoc] using hl⟩

#print axioms weightedError_le
#print axioms eventual_weighted_fitting_ball
#print axioms single_scale_of_prefix_margins
#print axioms eventual_fitting_balls_of_prefix_margins

end GW.LEANFBALL
