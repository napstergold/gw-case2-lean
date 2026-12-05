import GW.LEANJ4A.Fitting

/-! The global fitting event gives the manuscript's initial interior ball. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANJ4A

open LEANG1 LEANINT2 LEANMIX

/-- View a two-visit schedule law as the single occupied stratum of a
mixed-schedule design. -/
noncomputable def twoVisitDesign (μ : Measure (Schedule 1)) : Design := fun n =>
  if h : n = 1 then h.symm ▸ μ else 0

@[simp] theorem twoVisitDesign_at_one (μ : Measure (Schedule 1)) : twoVisitDesign μ 1 = μ := by
  simp [twoVisitDesign]

theorem twoVisitDesign_at_other (μ : Measure (Schedule 1)) {n : ℕ} (h : n ≠ 1) :
    twoVisitDesign μ n = 0 := by simp [twoVisitDesign, h]

/-- A rectangle of partner visits on the right gives a local lower bound for
the visit measure used in the weighted fitting error. -/
theorem compact_row_lower (design : Design) (htwo : ∀ n ≠ 1, design n = 0)
    {j : ℝ × ℝ → ℝ}
    (hμ : (design 1).map visitPair = originalDesign 0 1 j)
    {a b c d m : ℝ} (ha : 0 < a) (hbc : b < c) (hcd : c < d) (hd : d < 1)
    (hm : 0 < m) (hlower : ∀ p ∈ Icc a b ×ˢ Ioo c d, m ≤ j p) :
    ENNReal.ofReal (m * (d - c)) • (volume : Measure ℝ).restrict (Icc a b) ≤ rowMeasure design := by
  have hfirst : firstMeasure design = (design 1).map (fun v => v.val 0) := by
    ext s hs
    rw [firstMeasure, Measure.sum_apply _ hs, tsum_eq_single 1]
    intro n hn
    simp [htwo n hn]
  have hfst : (fun v : Schedule 1 => v.val 0) = Prod.fst ∘ visitPair := rfl
  rw [hfst, ← Measure.map_map measurable_fst visitPair_embedding.measurable, hμ] at hfirst
  trans firstMeasure design
  · rw [Measure.le_iff]
    intro s hs
    rw [hfirst, Measure.map_apply measurable_fst hs, originalDesign,
      withDensity_apply _ (measurable_fst hs), Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hs, ENNReal.ofReal_mul hm.le]
    let R : Set (ℝ × ℝ) := (s ∩ Icc a b) ×ˢ Ioo c d
    have hR : MeasurableSet R := (hs.inter measurableSet_Icc).prod measurableSet_Ioo
    have hsub : R ⊆ Prod.fst ⁻¹' s ∩ orderedTriangle 0 1 := by
      rintro p ⟨hp, hq⟩
      exact ⟨hp.1, ⟨ha.trans_le hp.2.1, hp.2.2.trans_lt (hbc.trans (hcd.trans hd))⟩,
        ⟨(ha.trans_le hp.2.1).trans (hp.2.2.trans_lt (hbc.trans hq.1)), hq.2.trans hd⟩,
        hp.2.2.trans_lt (hbc.trans hq.1)⟩
    rw [Measure.restrict_restrict (measurable_fst hs)]
    calc
      _ = ∫⁻ _ in R, ENNReal.ofReal m := by
        rw [lintegral_const, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Ioo]
        ac_rfl
      _ ≤ ∫⁻ p in R, (ENNReal.ofReal ∘ j) p := by
        apply lintegral_mono_ae
        exact (ae_restrict_mem hR).mono (fun p hp =>
          ENNReal.ofReal_le_ofReal (hlower p ⟨hp.1.2, hp.2⟩))
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono_set _ hsub) le_rfl
  · rw [rowMeasure_eq, two_visit_tail_domination design htwo, two_smul]
    exact Measure.le_add_right (Measure.le_add_right le_rfl)

/-- Continuity at a positive diagonal point supplies a uniformly positive
visit density on an interior neighborhood. -/
theorem compact_row_lower_of_diagonal (design : Design) (htwo : ∀ n ≠ 1, design n = 0)
    {j : ℝ × ℝ → ℝ}
    (hμ : (design 1).map visitPair = originalDesign 0 1 j)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hcj : ContinuousAt j (y,y)) (hp : 0 < j (y,y)) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ENNReal.ofReal c • (volume : Measure ℝ).restrict (Icc (y - 2*r) (y + 2*r)) ≤ rowMeasure design := by
  let m := j (y,y) / 2
  have hm : 0 < m := half_pos hp
  obtain ⟨η, hη, hn⟩ := Metric.continuousAt_iff.mp hcj m hm
  let r := min η (min y (1-y)) / 8
  have hr : 0 < r := div_pos (lt_min hη (lt_min hy.1 (sub_pos.mpr hy.2))) (by norm_num)
  have hrη : 4 * r < η := by dsimp [r]; linarith [min_le_left η (min y (1-y))]
  have hry : 4 * r < y := by
    dsimp [r]
    linarith [min_le_right η (min y (1-y)), min_le_left y (1-y), hy.1]
  have hr₁ : 4 * r < 1 - y := by
    dsimp [r]
    linarith [min_le_right η (min y (1-y)), min_le_right y (1-y), hy.2]
  have hlower (p : ℝ × ℝ) (h : p ∈ Icc (y - 2*r) (y + 2*r) ×ˢ Ioo (y + 3*r) (y + 4*r)) :
      m ≤ j p := by
    have h₁ : |p.1 - y| < η := abs_lt.mpr ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
    have h₂ : |p.2 - y| < η := abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
    have hdist : dist p (y,y) < η := by
      change max (dist p.1 y) (dist p.2 y) < η
      simpa only [Real.dist_eq, max_lt_iff] using And.intro h₁ h₂
    have hclose : |j p - j (y,y)| < m := by simpa only [Real.dist_eq] using hn hdist
    have he := (abs_lt.mp hclose).1
    dsimp [m] at *
    linarith
  exact ⟨r, m * ((y + 4*r) - (y + 3*r)), hr, mul_pos hm (by linarith),
    compact_row_lower design htwo hμ (by linarith) (by linarith) (by linarith)
      (by linarith) hm hlower⟩

noncomputable def coarseRadius (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 5) : ℝ)

/-- With a locally positive visit density, the full fit fiber satisfies both
the weighted ball and the manuscript's coarse interior start radius. -/
theorem eventual_coarse_fitting_balls
    (d : Observation) (design : Design) (hprob : IsProbabilityMeasure (design 1))
    (htwo : ∀ n ≠ 1, design n = 0)
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : (design 1).map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {y r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hlower : ENNReal.ofReal c • (volume : Measure ℝ).restrict (Icc (y - 2*r) (y + 2*r))
      ≤ rowMeasure design) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (rowProbability d (design 1) hprob n : Measure Outcomes) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ fits (samplePrefix n ω),
          (∫⁻ x, sqError F id x ∂rowMeasure design) ≤ 128 * ENNReal.ofReal (preliminaryRadius B n ^ 2) ∧
          GW.LeanHalv.fitsOn F y r (coarseRadius n)) := by
  obtain ⟨B, hB, hball⟩ := eventual_compact_preliminary_ball d (design 1) hprob hj hμ hM₀ hM hε
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hDzero : Tendsto coarseRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/5)).comp hn
  have hrate : Tendsto (fun n : ℕ => 128 * B ^ 2 *
      ((n : ℝ) ^ (-(1 / 15) : ℝ) * Real.log n ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
    have h := (GW.LeanHalv.power_log_vanishes (by norm_num : (-(1/15) : ℝ) < 0)
      (1 / 3)).comp hn
    simpa only [mul_zero] using h.const_mul (128 * B ^ 2)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hball, hDzero.eventually_lt_const (show 0 < 2*r by positivity),
    hrate.eventually_lt_const (show 0 < c/8 by positivity), eventually_gt_atTop (1 : ℕ)]
    with n hw hD hsmall hn'
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn'
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn₁
  have hlog := Real.log_nonneg hn₁.le
  have hD₀ : 0 < coarseRadius n := Real.rpow_pos_of_pos hn₀ _
  have hscale : 128 * preliminaryRadius B n ^ 2 =
      (128 * B ^ 2 * ((n : ℝ) ^ (-(1 / 15) : ℝ) * Real.log n ^ (1 / 3 : ℝ))) *
        coarseRadius n ^ 3 := by
    rw [preliminaryRadius, coarseRadius, mul_pow, mul_pow,
      ← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_mul_natCast hlog,
      ← Real.rpow_mul_natCast hn₀.le]
    simp only [Nat.cast_ofNat]
    rw [show (1 / 6 : ℝ) * 2 = 1 / 3 by norm_num,
      show (-(1/3) : ℝ) * 2 = -(1 / 15) + (-(1/5)) * 3 by norm_num, Real.rpow_add hn₀]
    ring
  have hsmall' : (128 : ℝ≥0∞) * ENNReal.ofReal (preliminaryRadius B n ^ 2) <
      ENNReal.ofReal ((coarseRadius n / 2) ^ 2) *
        (ENNReal.ofReal c * ENNReal.ofReal (coarseRadius n / 2)) := by
    rw [show (128 : ℝ≥0∞) = ENNReal.ofReal 128 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 128),
      ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    rw [hscale]
    have h := mul_lt_mul_of_pos_right hsmall (pow_pos hD₀ 3)
    convert h using 1
    ring
  exact (weighted_ball_of_preliminary d design hprob htwo hw).mono le_rfl (fun ω hω F hF =>
    ⟨hω F hF, LEANG3.coarse_of_weighted_ball hF.1.1 hD₀ (by linarith) hlower
      ((hω F hF).trans_lt hsmall')⟩)

/-- The bounded transported law and its positive diagonal suffice for
an interior starting ball, with a fixed radius independent of the budget. -/
theorem eventual_compact_coarse_fitting_balls
    (d : Observation) (design : Design) (hprob : IsProbabilityMeasure (design 1))
    (htwo : ∀ n ≠ 1, design n = 0)
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : (design 1).map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hcj : ContinuousAt j (y,y)) (hp : 0 < j (y,y)) :
    ∃ r > 0, ∀ ε > 0, ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (rowProbability d (design 1) hprob n : Measure Outcomes) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ fits (samplePrefix n ω),
          (∫⁻ x, sqError F id x ∂rowMeasure design) ≤ 128 * ENNReal.ofReal (preliminaryRadius B n ^ 2) ∧
          GW.LeanHalv.fitsOn F y r (coarseRadius n)) := by
  obtain ⟨r, c, hr, hc, hlow⟩ := compact_row_lower_of_diagonal design htwo hμ hy hcj hp
  exact ⟨r, hr, fun _ hε =>
    eventual_coarse_fitting_balls d design hprob htwo hj hμ hM₀ hM hr hc hlow hε⟩

#print axioms twoVisitDesign_at_one
#print axioms twoVisitDesign_at_other
#print axioms compact_row_lower
#print axioms compact_row_lower_of_diagonal
#print axioms eventual_coarse_fitting_balls
#print axioms eventual_compact_coarse_fitting_balls

end GW.LEANJ4A
