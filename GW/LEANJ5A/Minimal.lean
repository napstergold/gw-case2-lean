import GW.LEANI2.SwitchException

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANJ5A

open LEANI2 LEANG1 LEANG2 LEANINT2

/-- The boundary predicates can be controlled without strict inequalities.
A shift of the test level in each orientation supplies strictness. -/
def BoundaryBudgets (P : ℕ → ProbabilityMeasure Outcomes) (y : ℝ) : Prop :=
  ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    LEANG3.Except (P n : Measure Outcomes) (ENNReal.ofReal ε)
      (fun ω => ∀ F ∈ fits (samplePrefix n ω),
        F (y - radius n * R) ≤ LEANINT.testLevel y z n ∧
        LEANINT.testLevel y z n ≤ F (y + radius n * R))

/-- Fitting balls are a means of establishing bounds on the actual fiber.
The uniform raw score comparison can be stated directly on that fiber. -/
def ScoreBudgets (P : ℕ → ProbabilityMeasure Outcomes) (y : ℝ)
    (oracle : ℝ → ℕ → ℕ → Outcomes → ℝ → ℝ) : Prop :=
  ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
    ∀ ξ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (P n : Measure Outcomes) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ fits (samplePrefix n ω), ∀ s ∈ Icc (-(R : ℝ)) R,
          |sampleScore (observations (samplePrefix n ω)) F (LEANINT.testLevel y z n)
            y (radius n) R s - oracle z R n ω s| ≤ ξ)

theorem analyticBudgets_of_boundary_and_score
    {P : ℕ → ProbabilityMeasure Outcomes} {y : ℝ}
    {oracle : ℝ → ℕ → ℕ → Outcomes → ℝ → ℝ}
    (hboundary : BoundaryBudgets P y) (hscore : ScoreBudgets P y oracle) :
    AnalyticBudgets P y oracle := by
  intro z ε hε
  have hthird : 0 < ε / 3 := div_pos hε (by norm_num)
  filter_upwards [hboundary (z - 1) (ε / 3) hthird,
    hboundary (z + 1) (ε / 3) hthird, hscore z (ε / 3) hthird] with R hl hr hs
  intro δ ξ _ _ hξ
  filter_upwards [hl, hr, hs ξ hξ, eventually_gt_atTop (1 : ℕ)] with n hl hr hs hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hbase : 0 < (n : ℝ) * Real.log n := mul_pos (by linarith) (Real.log_pos hn')
  have hpos : 0 < radius n := inv_pos.mpr (Real.rpow_pos_of_pos hbase _)
  have hstrictL : LEANINT.testLevel y (z - 1) n < LEANINT.testLevel y z n := by
    change y + radius n * (z - 1) < y + radius n * z
    exact add_lt_add_left (mul_lt_mul_of_pos_left (by linarith) hpos) _
  have hstrictR : LEANINT.testLevel y z n < LEANINT.testLevel y (z + 1) n := by
    change y + radius n * z < y + radius n * (z + 1)
    exact add_lt_add_left (mul_lt_mul_of_pos_left (by linarith) hpos) _
  refine ⟨fun _ => True, 0, ENNReal.ofReal (ε / 3), ε / 3, ε / 3,
    hthird.le, hthird.le, ?_, ⟨∅, MeasurableSet.empty, by simp, by simp⟩, ?_, ?_, ?_⟩
  · rw [zero_add, ← ENNReal.ofReal_add (add_nonneg hthird.le hthird.le) hthird.le]
    have he : ε / 3 + ε / 3 + ε / 3 = ε := by ring
    rw [he]
  · exact hr.mono le_rfl (fun _ hw F hF => hstrictR.trans_le (hw F hF.1).2)
  · exact hl.mono le_rfl (fun _ hw F hF => sub_lt_sub_left
      ((hw F hF.1).1.trans_lt hstrictL) 1)
  · exact hs.mono le_rfl (fun _ hw F hF => hw F hF.1)

theorem boundary_and_score_of_analyticBudgets
    {P : ℕ → ProbabilityMeasure Outcomes} {y : ℝ}
    {oracle : ℝ → ℕ → ℕ → Outcomes → ℝ → ℝ}
    (h : AnalyticBudgets P y oracle) : BoundaryBudgets P y ∧ ScoreBudgets P y oracle := by
  have hfull (z ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ R : ℕ in atTop, ∀ ξ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        LEANG3.Except (P n : Measure Outcomes) (ENNReal.ofReal ε)
          (fun ω => ∀ F ∈ fits (samplePrefix n ω),
            (F (y - radius n * R) ≤ LEANINT.testLevel y z n ∧
              LEANINT.testLevel y z n ≤ F (y + radius n * R)) ∧
            ∀ s ∈ Icc (-(R : ℝ)) R,
              |sampleScore (observations (samplePrefix n ω)) F (LEANINT.testLevel y z n)
                y (radius n) R s - oracle z R n ω s| ≤ ξ) := by
    filter_upwards [h z ε hε, eventually_gt_atTop (0 : ℕ)] with R hR hRpos
    have hRpos' : 0 < (R : ℝ) := by exact_mod_cast hRpos
    intro ξ hξ
    filter_upwards [hR (R / 2) ξ (half_pos hRpos') (half_lt_self hRpos') hξ] with n hn
    obtain ⟨onBalls, bFit, bScore, eRight, eLeft, hRight, hLeft, hb,
      hfit, hr, hl, hs⟩ := hn
    have hsum := hfit.union ((hr.union hl).union hs)
    rw [← ENNReal.ofReal_add hRight hLeft] at hsum
    refine hsum.mono hb (fun ω hg F hF => ?_)
    have hf : F ∈ {F ∈ fits (samplePrefix n ω) | onBalls ω} := ⟨hF, hg.1⟩
    have hleft := hg.2.1.2 F hf
    exact ⟨⟨by linarith, (hg.2.1.1 F hf).le⟩, hg.2.2 F hf⟩
  constructor
  · intro z ε hε
    exact (hfull z ε hε).mono (fun _ hR =>
      (hR 1 one_pos).mono (fun _ hn => hn.mono le_rfl (fun _ hw F hF => (hw F hF).1)))
  · intro z ε hε
    exact (hfull z ε hε).mono (fun _ hR ξ hξ =>
      (hR ξ hξ).mono (fun _ hn => hn.mono le_rfl (fun _ hw F hF => (hw F hF).2)))

/-- For one fitted minimizer, a single oracle comparison point suffices.
Only the indicated direction of the increment error enters the proof. -/
theorem oracle_gap_excludes_of_one_comparison
    {fitted oracle : ℝ → ℝ} {window side : Set ℝ} {cut t η τ : ℝ}
    (hmin : fitted cut ≤ fitted t) (ht : t ∈ window)
    (hbounded : BddBelow (oracle '' window)) (hside : side ⊆ window)
    (happrox : oracle t ≤ sInf (oracle '' window) + η)
    (herror : oracle cut - oracle t ≤ fitted cut - fitted t + τ)
    (hgap : η + τ < sInf (oracle '' side) - sInf (oracle '' window)) :
    cut ∉ side := by
  intro hc
  have hsideBounded : BddBelow (oracle '' side) := hbounded.mono (image_mono hside)
  have hle := csInf_le hsideBounded (mem_image_of_mem oracle hc)
  have htmin := csInf_le hbounded (mem_image_of_mem oracle ht)
  linarith

/-- The two oracle sign tests use a comparison with one near-minimal oracle
point and the fitted cut. The same witness can serve both tests. -/
theorem threshold_of_one_comparison {F oracle : ℝ → ℝ} {x y r R δ η τ : ℝ}
    (h : LEANINT.SeparatedFit F x y r R δ) (hδ : δ ≤ R)
    (hbounded : BddBelow (oracle '' Icc (-R) R))
    (hcomparison :
      let cut := LEANSW.cutLocation h.coord y r R
        (LEANSW.cutCount h.count (F ∘ h.coord) x)
      let fitted := LEANSW.retainedProcess h.count h.coord h.mark x y r
      ∃ t ∈ Icc (-R) R, oracle t ≤ sInf (oracle '' Icc (-R) R) + η ∧
        oracle cut - oracle t ≤ fitted cut - fitted t + τ) :
    (η + τ < sInf (oracle '' Icc (-R) δ) - sInf (oracle '' Icc (-R) R) → F y ≤ x) ∧
    (η + τ < sInf (oracle '' Icc (-δ) R) - sInf (oracle '' Icc (-R) R) → x < F y) := by
  obtain ⟨hmin, hcut, _⟩ := LEANSW.separated_window_switch h.mono h.radius h.window
    h.lower h.upper h.sorted h.inside h.separated h.enumerated h.positive
    h.positiveAtLevel h.maximal
  obtain ⟨t, ht, hnear, herror⟩ := hcomparison
  have hinterp := LEANSW.interpolation_threshold (x := x) (δ := δ) h.mono h.radius h.window
    h.sorted (fun j hj => ⟨(h.inside j hj).1, (h.inside j hj).2⟩)
  constructor
  · intro gap
    apply hinterp.1 h.occupiedRight
    exact lt_of_not_ge fun hle =>
      (oracle_gap_excludes_of_one_comparison (hmin ht) ht hbounded
        (Icc_subset_Icc le_rfl hδ) hnear herror gap) ⟨hcut.1, hle⟩
  · intro gap
    apply hinterp.2 h.occupiedLeft
    exact lt_of_not_ge fun hle =>
      (oracle_gap_excludes_of_one_comparison (hmin ht) ht hbounded
        (Icc_subset_Icc (neg_le_neg hδ) le_rfl) hnear herror gap) ⟨hle, hcut.2⟩

/-- Model-level pointwise handoff in terms of the raw score. A comparison
at a raw minimizing cut can be supplied without constructing localized marks. -/
theorem compact_threshold_of_raw_comparison {n : ℕ} {sample : Sample n}
    {F oracle : ℝ → ℝ} {x y r R δ η τ : ℝ}
    (hF : F ∈ fits sample)
    (ha : y - r * R ∈ Ioo (0 : ℝ) 1) (hb : y + r * R ∈ Ioo (0 : ℝ) 1)
    (geometry : GoodWindow (observations sample) ∅ x y r R δ)
    (boundary : F (y - r * R) < x ∧ x < F (y + r * R))
    (hbounded : BddBelow (oracle '' Icc (-R) R))
    (hcomparison :
      let raw := sampleScore (observations sample) F x y r R
      ∀ cut ∈ Icc (-R) R, (∀ s ∈ Icc (-R) R, raw cut ≤ raw s) →
        ∃ t ∈ Icc (-R) R, oracle t ≤ sInf (oracle '' Icc (-R) R) + η ∧
          oracle cut - oracle t ≤ raw cut - raw t + τ) :
    (η + τ < sInf (oracle '' Icc (-R) δ) - sInf (oracle '' Icc (-R) R) → F y ≤ x) ∧
    (η + τ < sInf (oracle '' Icc (-δ) R) - sInf (oracle '' Icc (-R) R) → x < F y) := by
  let raw := sampleScore (observations sample) F x y r R
  have good : GoodWindow (observations sample) {F} x y r R δ :=
    { geometry with boundary := fun G hG => (mem_singleton_iff.mp hG).symm ▸ boundary }
  obtain ⟨hδ, hswitch⟩ := compact_switch_inputs_on_good (oracle := raw) (M := 0) (ξ := 0)
    (fun G hG => (mem_singleton_iff.mp hG).symm ▸ hF) ha hb good
    (fun G hG _ _ => by
      subst G
      simp [raw]) le_rfl (by simp)
  obtain ⟨h, hclose⟩ := hswitch F (mem_singleton F)
  have hsame (s : ℝ) (hs : s ∈ Icc (-R) R) :
      LEANSW.retainedProcess h.count h.coord h.mark x y r s = raw s :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hclose s hs) (abs_nonneg _)))
  apply threshold_of_one_comparison h hδ hbounded
  obtain ⟨hmin, hcut, _⟩ := LEANSW.separated_window_switch h.mono h.radius h.window
    h.lower h.upper h.sorted h.inside h.separated h.enumerated h.positive
    h.positiveAtLevel h.maximal
  obtain ⟨t, ht, hnear, herr⟩ := hcomparison _ hcut (fun s hs => by
    have hm := hmin hs
    change LEANSW.retainedProcess h.count h.coord h.mark x y r _ ≤
      LEANSW.retainedProcess h.count h.coord h.mark x y r s at hm
    simpa only [hsame _ hcut, hsame s hs] using hm)
  refine ⟨t, ht, hnear, ?_⟩
  rw [hsame _ hcut, hsame t ht]
  exact herr

/-- The measured exception for the two sign implications uses separate
budgets only for geometry, boundary signs, and the raw comparison. -/
theorem gap_exception_of_raw_comparison {n : ℕ}
    {P : Measure Outcomes} {oracle : Outcomes → ℝ → ℝ}
    {x y r R δ η τ : ℝ} {bGeom bBoundary bScore : ℝ≥0∞}
    (hgeometry : LEANG3.Except P bGeom (fun ω =>
      y - r * R ∈ Ioo (0 : ℝ) 1 ∧ y + r * R ∈ Ioo (0 : ℝ) 1 ∧
      GoodWindow (observations (samplePrefix n ω)) ∅ x y r R δ))
    (hboundary : LEANG3.Except P bBoundary (fun ω =>
      ∀ F ∈ fits (samplePrefix n ω), F (y - r * R) < x ∧ x < F (y + r * R)))
    (hscore : LEANG3.Except P bScore (fun ω =>
      BddBelow (oracle ω '' Icc (-R) R) ∧ ∀ F ∈ fits (samplePrefix n ω),
        let raw := sampleScore (observations (samplePrefix n ω)) F x y r R
        ∀ cut ∈ Icc (-R) R, (∀ s ∈ Icc (-R) R, raw cut ≤ raw s) →
          ∃ t ∈ Icc (-R) R, oracle ω t ≤ sInf (oracle ω '' Icc (-R) R) + η ∧
            oracle ω cut - oracle ω t ≤ raw cut - raw t + τ)) :
    LEANG3.Except P (bGeom + (bBoundary + bScore)) (fun ω =>
      ∀ F ∈ fits (samplePrefix n ω),
        (η + τ < sInf (oracle ω '' Icc (-R) δ) - sInf (oracle ω '' Icc (-R) R) →
          F y ≤ x) ∧
        (η + τ < sInf (oracle ω '' Icc (-δ) R) - sInf (oracle ω '' Icc (-R) R) →
          x < F y)) := by
  refine (hgeometry.union (hboundary.union hscore)).mono le_rfl ?_
  rintro ω ⟨⟨ha, hb, hgeom⟩, hends, hbounded, hraw⟩ F hF
  exact compact_threshold_of_raw_comparison hF ha hb hgeom (hends F hF) hbounded (hraw F hF)

#print axioms analyticBudgets_of_boundary_and_score
#print axioms boundary_and_score_of_analyticBudgets
#print axioms oracle_gap_excludes_of_one_comparison
#print axioms threshold_of_one_comparison
#print axioms compact_threshold_of_raw_comparison
#print axioms gap_exception_of_raw_comparison

end GW.LEANJ5A
