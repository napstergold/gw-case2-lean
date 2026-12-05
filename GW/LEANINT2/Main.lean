import GW.LEANG1.Design
import GW.LEANG3.CompactSwitch
import GW.LEANG4.Oracle
import GW.LEANG5.Window

/-!
# The compact GW limit, from model-level window and half-line Brownian inputs

The endpoint uses the actual finite-sample likelihood fiber. The cutoff
score estimates and the half-line Brownian construction remain hypotheses.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANINT2

open GW.LEANINT GW.LEANFCLT3

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]

noncomputable local instance (R : ℕ) : MeasurableSpace C(LEANG4.Window (R : ℝ), ℝ) :=
  borel _
local instance (R : ℕ) : BorelSpace C(LEANG4.Window (R : ℝ), ℝ) := ⟨rfl⟩

/-- Finite traces and outer oscillation for the oracle on a fixed window. -/
structure WindowLimit (P : ℕ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Θ)
    (R : ℕ) (score : Θ → ℝ → ℝ) (oracle : ℕ → Ω → ℝ → ℝ) : Prop where
  eval_measurable : ∀ n t, Measurable (fun ω => oracle n ω t)
  bounded : ∀ n ω, BddBelow (oracle n ω '' Icc (-(R : ℝ)) (R : ℝ))
  traces :
    ∃ X : Θ → C(LEANG4.Window (R : ℝ), ℝ), ∃ hX : Measurable X,
      (∀ᵐ ω ∂(Q : Measure Θ), ∀ t : LEANG4.Window (R : ℝ),
        X ω t = score ω t - score ω (-(R : ℝ))) ∧
      ∀ {I : Type} [Fintype I] (t : I → LEANG4.Window (R : ℝ)),
        Tendsto (fun n => (P n).map (measurable_pi_lambda _
          (fun i => eval_measurable n (t i))).aemeasurable) atTop
          (𝓝 (Q.map (measurable_pi_lambda _
            (fun i => (continuous_windowEval (t i)).measurable.comp hX)).aemeasurable))
  oscillation : ∀ a > 0, ∀ e : ℝ≥0∞, 0 < e → ∃ d > 0,
    ∀ᶠ n in atTop, (P n : Measure Ω)
      (oscFailure (fun ω (s : LEANG4.Window (R : ℝ)) => oracle n ω s) d a) ≤ e

/-- Use the same minimizer in the finite-window oracle and the final CDF
sandwich. Clipping defines the subtype-valued selector on exceptional paths. -/
theorem oracle_gaps_of_window_limit
    {P : ℕ → ProbabilityMeasure Ω} {Q : ProbabilityMeasure Θ}
    {R : ℕ} (hR : 0 < R) {score : Θ → ℝ → ℝ} {oracle : ℕ → Ω → ℝ → ℝ}
    (lim : WindowLimit P Q R score oracle)
    (hm : ∀ q : ℚ, Measurable (fun ω => score ω q))
    (hmin : ∀ᵐ ω ∂(Q : Measure Θ), ∀ x,
      (x ∈ Icc (-(R : ℝ)) (R : ℝ) ∧ ∀ t ∈ Icc (-(R : ℝ)) (R : ℝ),
        score ω x ≤ score ω t) ↔ x = windowMin R (score ω))
    (hne : ∀ᵐ ω ∂(Q : Measure Θ), windowMin R (score ω) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ξ : ℝ, 0 < δ ∧ δ < (R : ℝ) ∧ 0 < ξ ∧ ∀ᶠ n in atTop,
      (Q : Measure Θ).real {ω | 0 < windowMin R (score ω)} - ε ≤
        (P n : Measure Ω).real (oracleGapSet (oracle n) R ξ (Icc (-(R : ℝ)) δ)) ∧
      1 - (Q : Measure Θ).real {ω | 0 < windowMin R (score ω)} - ε ≤
        (P n : Measure Ω).real (oracleGapSet (oracle n) R ξ (Icc (-δ) (R : ℝ))) := by
  obtain ⟨X, hX, hmatch, htrace⟩ := lim.traces
  let u (ω : Θ) := windowMin R (score ω)
  have hu : Measurable u := measurable_windowMin hm R
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  let Y (ω : Θ) : LEANG4.Window (R : ℝ) :=
    ⟨min (max (u ω) (-(R : ℝ))) (R : ℝ),
      ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩⟩
  have hY : Measurable (fun ω => (Y ω : ℝ)) :=
    (hu.max measurable_const).min measurable_const
  have hsel : ∀ᵐ ω ∂(Q : Measure Θ), (Y ω : ℝ) = u ω := by
    filter_upwards [hmin] with ω hw
    obtain ⟨⟨ha, hb⟩, -⟩ := (hw (u ω)).2 rfl
    exact (congrArg (fun t => min t (R : ℝ)) (max_eq_left ha)).trans (min_eq_left hb)
  have hz : (Q : Measure Θ) {ω | (Y ω : ℝ) = 0} = 0 := by
    have h : ∀ᵐ ω ∂(Q : Measure Θ), (Y ω : ℝ) ≠ 0 := by
      filter_upwards [hsel, hne] with ω hs hn
      simpa only [hs] using hn
    simpa only [not_ne_iff] using ae_iff.1 h
  have hstrict : ∀ᵐ ω ∂(Q : Measure Θ), ∀ t ≠ Y ω, X ω (Y ω) < X ω t := by
    filter_upwards [hmin, hsel, hmatch] with ω hw hs hx
    intro t ht
    rw [hx, hx, hs, sub_lt_sub_iff_right]
    have hopt := ((hw (u ω)).2 rfl).2
    refine lt_of_le_of_ne (hopt t t.property) ?_
    intro he
    apply ht
    apply Subtype.ext
    rw [hs]
    exact (hw t).1 ⟨t.property, fun s h => he ▸ hopt s h⟩
  have hpos : (Q : Measure Θ).real {ω | 0 < (Y ω : ℝ)} =
      (Q : Measure Θ).real {ω | 0 < u ω} := by
    apply measureReal_congr
    filter_upwards [hsel] with ω hω
    change (0 < (Y ω : ℝ)) = (0 < u ω)
    rw [hω]
  simpa only [oracleGapSet, hpos, u] using
    LEANG4.oracle_gap_probabilities P Q hR' oracle X Y lim.eval_measurable
      hX lim.bounded hY hz hstrict htrace lim.oscillation hε

/-- Uniform fitted switch on one sample, with the manuscript's level and scale. -/
def SwitchReady {n : ℕ} (sample : LEANG1.Sample n) (y z : ℝ) (R : ℕ)
    (δ ξ : ℝ) (oracle : ℝ → ℝ) : Prop :=
  δ ≤ (R : ℝ) ∧ ∀ F ∈ LEANG1.fits sample,
    ∃ h : SeparatedFit F (testLevel y z n) y
        ((((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ))⁻¹) (R : ℝ) δ,
      ∀ s ∈ Icc (-(R : ℝ)) (R : ℝ),
        |LEANSW.retainedProcess h.count h.coord h.mark (testLevel y z n) y
          ((((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ))⁻¹) s - oracle s| ≤ ξ

open LEANG2 in
/-- Combine the common fitting-ball exception with LEANG3's four window
exceptions, using the actual likelihood fiber and the final switch scale. -/
theorem switchReady_except_of_window_budgets {n R : ℕ}
    (sample : Ω → LEANG1.Sample n) (onBalls : Ω → Prop) (oracle : Ω → ℝ → ℝ)
    {μ : Measure Ω} {y z δ ξ eRight eLeft : ℝ} {bFit bGeom bScore : ℝ≥0∞}
    (heRight : 0 ≤ eRight) (heLeft : 0 ≤ eLeft) (hξ : 0 ≤ ξ) :
    let x := testLevel y z n
    let r := (((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ))⁻¹
    LEANG3.Except μ bFit onBalls →
    LEANG3.Except μ (ENNReal.ofReal eRight)
      (fun ω => ∀ F ∈ {F ∈ LEANG1.fits (sample ω) | onBalls ω}, x < F (y + r * R)) →
    LEANG3.Except μ (ENNReal.ofReal eLeft)
      (fun ω => ∀ F ∈ {F ∈ LEANG1.fits (sample ω) | onBalls ω}, 1 - x < 1 - F (y - r * R)) →
    LEANG3.Except μ bGeom (fun ω =>
      y - r * R ∈ Ioo (0 : ℝ) 1 ∧ y + r * R ∈ Ioo (0 : ℝ) 1 ∧
        GoodWindow (observations (sample ω)) ∅ x y r R δ) →
    LEANG3.Except μ bScore
      (fun ω => ∀ F ∈ {F ∈ LEANG1.fits (sample ω) | onBalls ω}, ∀ s ∈ Icc (-(R : ℝ)) R,
        |sampleScore (observations (sample ω)) F x y r R s - oracle ω s| ≤ ξ) →
    LEANG3.Except μ (bFit + (ENNReal.ofReal (eRight + eLeft) + (bGeom + bScore)))
      (fun ω => SwitchReady (sample ω) y z R δ ξ (oracle ω)) := by
  intro x r hfit hRight hLeft hGeom hScore
  have hw := LEANG3.compact_window_exception sample (fun ω => LEANG1.fits (sample ω))
    onBalls oracle heRight heLeft hξ (fun _ _ hF => hF) hRight hLeft hGeom hScore
  exact (hfit.union hw).mono le_rfl (fun _ h => h.2 h.1)

private theorem choose_bad_family
    {P : ℕ → ProbabilityMeasure Ω} {good : ℝ → ℝ → ℕ → ℕ → Ω → Prop}
    (h : ∀ z ε, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      LEANG3.Except (P n : Measure Ω) (ENNReal.ofReal ε) (good z ε R n)) :
    ∃ bad : ℝ → ℝ → ℕ → ℕ → Set Ω,
      (∀ z ε R n ω, ω ∉ bad z ε R n → good z ε R n ω) ∧
      ∀ z ε, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        (P n : Measure Ω).real (bad z ε R n) ≤ ε := by
  classical
  have hex (z ε : ℝ) (R n : ℕ) : ∃ bad : Set Ω,
      (∀ ω ∉ bad, good z ε R n ω) ∧
      (0 < ε → LEANG3.Except (P n : Measure Ω) (ENNReal.ofReal ε) (good z ε R n) →
        (P n : Measure Ω).real bad ≤ ε) := by
    by_cases hgood : LEANG3.Except (P n : Measure Ω) (ENNReal.ofReal ε) (good z ε R n)
    · obtain ⟨bad, _, hbad, hp⟩ := hgood
      exact ⟨bad, hbad, fun he _ =>
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq (ENNReal.toReal_ofReal he.le)⟩
    · exact ⟨univ, fun ω hw => (hw (mem_univ ω)).elim, fun _ h' => (hgood h').elim⟩
  choose bad hg hp using hex
  exact ⟨bad, hg, fun z ε he => (h z ε he).mono fun R hR =>
    hR.mono fun n hn => hp z ε R n he hn⟩

/-- Conditional weak-limit assembly for the actual compact-design likelihood
fiber. The statistical inputs are finite traces, oscillation, and a common
data exception for every fixed positive switch tolerance. -/
theorem compact_design_of_window_estimates
    (P : ℕ → ProbabilityMeasure Ω) (H : Measure Θ) [IsProbabilityMeasure H]
    (B : ℝ≥0 → Θ → ℝ) (hm : ∀ t, Measurable (B t))
    (hi : LEANBM2.FiniteIndependentIncrements B H)
    (hl : ∀ s t : ℝ≥0, s ≤ t → H.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (hc : ∀ᵐ ω ∂H, Continuous (B · ω))
    (sample : (n : ℕ) → Ω → LEANG1.Sample n) (hsample : ∀ n, Measurable (sample n))
    (chooseFit : ℕ → Ω → ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hfit : ∀ n, ∀ᵐ ω ∂(P n : Measure Ω), chooseFit n ω ∈ LEANG1.fits (sample n ω))
    (hvalue : ∀ n, Measurable (fun ω => chooseFit n ω y))
    {σ j f₀ k : ℝ} (hσ : 0 < σ) (hf₀ : 0 < f₀) (hk : 0 < k)
    (hvar : σ ^ 2 = 2 * j / 3) (hdiag : j = k / f₀ ^ 2)
    (oracle : ℝ → ℕ → ℕ → Ω → ℝ → ℝ)
    (hwindow : ∀ z R, 0 < R →
      WindowLimit P ⟨H.prod H, inferInstance⟩ R (LEANG5.oracleScore (B := B) σ z) (oracle z R))
    (hswitch : ∀ z ε, 0 < ε → ∀ᶠ R : ℕ in atTop,
      ∀ δ ξ : ℝ, 0 < δ → δ < (R : ℝ) → 0 < ξ → ∀ᶠ n in atTop,
        LEANG3.Except (P n : Measure Ω) (ENNReal.ofReal ε)
          (fun ω => SwitchReady (sample n ω) y z R δ ξ (oracle z R n ω))) :
    let Z : ProbabilityMeasure ℝ :=
      ProbabilityMeasure.map (⟨H.prod H, inferInstance⟩ : ProbabilityMeasure (Θ × Θ))
        (LEANBM.measurable_chernoff (fun q => LEANBM.measurable_twoSided hm q)).aemeasurable
    let scaled := fun (n : ℕ) ω => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) * (chooseFit n ω y - y)
    let dilation := fun x : ℝ => (6 * f₀ ^ 2 / k) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => (P n).map
      (measurable_const.mul ((hvalue n).sub measurable_const) :
        Measurable (scaled n)).aemeasurable) atTop
      (𝓝 (Z.map (measurable_const.mul measurable_id : Measurable dilation).aemeasurable)) := by
  classical
  dsimp only
  let ν := (H.prod H).map (LEANBM.chernoff (LEANBM.twoSided B))
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map
    (LEANBM.measurable_chernoff (fun q => LEANBM.measurable_twoSided hm q)).aemeasurable
  letI : NoAtoms ν := LEANG5.chernoff_noAtoms hm hi hl hc
  have hj : 0 < j := by rw [hdiag]; positivity
  let Q : ProbabilityMeasure (Θ × Θ) := ⟨H.prod H, inferInstance⟩
  let score := LEANG5.oracleScore (B := B) σ
  have hall (z ε : ℝ) (R : ℕ) : 0 < ε → 0 < R →
      ∃ δ ξ : ℝ, 0 < δ ∧ δ < (R : ℝ) ∧ 0 < ξ ∧ ∀ᶠ n in atTop,
        (H.prod H).real {ω | 0 < windowMin R (score z ω)} - ε ≤
          (P n : Measure Ω).real (oracleGapSet (oracle z R n) R ξ (Icc (-(R : ℝ)) δ)) ∧
        1 - (H.prod H).real {ω | 0 < windowMin R (score z ω)} - ε ≤
          (P n : Measure Ω).real (oracleGapSet (oracle z R n) R ξ (Icc (-δ) (R : ℝ))) := by
    intro he hR
    exact oracle_gaps_of_window_limit (Q := Q) hR (hwindow z R hR)
      (fun q => LEANG5.oracleScore_measurable hm σ z q)
      (LEANG5.oracle_window_unique hm hi hl hc hσ z R)
      (LEANG5.oracle_window_nonzero hm hi hl hc hσ z hR) he
  have hex (z ε : ℝ) (R : ℕ) : ∃ δ ξ : ℝ, 0 < ε → 0 < R →
      0 < δ ∧ δ < (R : ℝ) ∧ 0 < ξ ∧ ∀ᶠ n in atTop,
        (H.prod H).real {ω | 0 < windowMin R (score z ω)} - ε ≤
          (P n : Measure Ω).real (oracleGapSet (oracle z R n) R ξ (Icc (-(R : ℝ)) δ)) ∧
        1 - (H.prod H).real {ω | 0 < windowMin R (score z ω)} - ε ≤
          (P n : Measure Ω).real (oracleGapSet (oracle z R n) R ξ (Icc (-δ) (R : ℝ))) := by
    by_cases h : 0 < ε ∧ 0 < R
    · obtain ⟨δ, ξ, hw⟩ := hall z ε R h.1 h.2
      exact ⟨δ, ξ, fun _ _ => hw⟩
    · exact ⟨0, 0, fun he hR => (h ⟨he, hR⟩).elim⟩
  choose δ ξ ht using hex
  have hpR : ∀ᶠ R : ℕ in atTop, 0 < R := eventually_gt_atTop 0
  obtain ⟨bad, hgood, hbad⟩ := choose_bad_family
    (good := fun z ε R n ω => SwitchReady (sample n ω) y z R
      (δ z ε R) (ξ z ε R) (oracle z R n ω)) (P := P) (by
        intro z ε he
        filter_upwards [hswitch z ε he, hpR] with R hR hp
        obtain ⟨hd, hdR, hx, _⟩ := ht z ε R he hp
        exact hR _ _ hd hdR hx)
  have hlaw z : (H.prod H).map (fun ω => wholeMin (score z ω)) =
      ν.map (fun x => z - (2 / σ) ^ (2 / 3 : ℝ) * x) :=
    LEANG5.oracle_whole_law hm hi hl hc hj hσ hvar z
  exact LEANINT.compact_design (fun n => (P n : Measure Ω)) (H.prod H) ν
    (fun n ω => LEANG1.fits (sample n ω)) chooseFit y hfit hvalue
    hσ hf₀ hk hvar hdiag score (fun z q => LEANG5.oracleScore_measurable hm σ z q)
    (LEANG5.oracle_paths hm hi hl hc hj hσ hvar) hlaw oracle δ ξ bad
    (fun z n => LEANG1.measurableSet_someBelow_comp (hsample n) hy (testLevel y z n))
    hgood (fun z ε he => hpR.mono fun R hR => (ht z ε R he hR).2.2.2) hbad

#print axioms oracle_gaps_of_window_limit
#print axioms switchReady_except_of_window_budgets
#print axioms compact_design_of_window_estimates

end GW.LEANINT2
