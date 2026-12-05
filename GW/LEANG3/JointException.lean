import GW.LEANHALV.Scales
import GW.LEANP11.Bracketing
import GW.LEANP13.Majorant

/-! A common measurable exception for the uniform switch in the GW proof. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANG3

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable data exception for a property that may quantify over all fits. -/
def Except (μ : Measure Ω) (budget : ℝ≥0∞) (good : Ω → Prop) : Prop :=
  ∃ bad : Set Ω, MeasurableSet bad ∧ (∀ ω ∉ bad, good ω) ∧ μ bad ≤ budget

theorem Except.of_outer {μ : Measure Ω} {budget : ℝ≥0∞} {good : Ω → Prop}
    (h : μ {ω | ¬ good ω} ≤ budget) : Except μ budget good := by
  refine ⟨toMeasurable μ {ω | ¬ good ω}, measurableSet_toMeasurable _ _, ?_, ?_⟩
  · intro ω hω
    by_contra hg
    exact hω (subset_toMeasurable _ _ hg)
  · rwa [measure_toMeasurable]

theorem Except.mono {μ : Measure Ω} {b c : ℝ≥0∞} {p q : Ω → Prop}
    (h : Except μ b p) (hbc : b ≤ c) (hpq : ∀ ω, p ω → q ω) : Except μ c q := by
  obtain ⟨S, hm, hg, hμ⟩ := h
  exact ⟨S, hm, fun ω hω => hpq ω (hg ω hω), hμ.trans hbc⟩

theorem Except.union {μ : Measure Ω} {b c : ℝ≥0∞} {p q : Ω → Prop}
    (hp : Except μ b p) (hq : Except μ c q) :
    Except μ (b + c) (fun ω => p ω ∧ q ω) := by
  obtain ⟨P, hPm, hPg, hPμ⟩ := hp
  obtain ⟨Q, hQm, hQg, hQμ⟩ := hq
  exact ⟨P ∪ Q, hPm.union hQm,
    fun ω hω => ⟨hPg ω (fun h => hω (Or.inl h)), hQg ω (fun h => hω (Or.inr h))⟩,
    (measure_union_le _ _).trans (add_le_add hPμ hQμ)⟩

/-- Halving on the common grid and rectangle events gives both fitting balls
for every representative. The coarse persistence and single-scale comparison
are pointwise deterministic inputs on the same event. -/
theorem fitting_balls {μ : Measure Ω} (fits : Ω → Set (ℝ → ℝ))
    (global : (ℝ → ℝ) → Prop) (rect bernstein : Ω → Prop)
    {gBudget rBudget bBudget : ℝ≥0∞}
    (hglobal : Except μ gBudget (fun ω => ∀ F ∈ fits ω, global F))
    (hrect : Except μ rBudget rect) (hbernstein : Except μ bBudget bernstein)
    {G : Set ℝ} {y d buffer mesh D H L : ℝ}
    (hH : 0 < H) (hD : H ≤ D) (hb : 0 ≤ buffer)
    (hmesh₁ : mesh ≤ buffer) (hmesh₂ : mesh ≤ H / 4) (hbuf : 4 * L * buffer ≤ d)
    (hsteps : ∀ k : ℕ, H ≤ D / 2 ^ k → (k : ℝ) ≤ L)
    (grid : ∀ t ∈ Icc (y - d) (y + d),
      ∃ l ∈ G, ∃ u ∈ G, l ≤ t ∧ t ≤ u ∧ t - l ≤ mesh ∧ u - t ≤ mesh)
    (hmono : ∀ ω F, F ∈ fits ω → Monotone F)
    (coarse : ∀ ω F, F ∈ fits ω → global F → GW.LeanHalv.fitsOn F y d D)
    (single : ∀ ω F, F ∈ fits ω → global F → rect ω → bernstein ω →
      ∀ j : ℕ, H ≤ D / 2 ^ j → ∀ s ∈ G, s ∈ Icc (y - d) (y + d) →
      (∀ t ∈ Icc (s - buffer) (s + buffer), |F t - t| ≤ D / 2 ^ j) →
      |F s - s| ≤ (D / 2 ^ j) / 4) :
    Except μ (gBudget + (rBudget + bBudget))
      (fun ω => ∀ F ∈ fits ω, global F ∧ GW.LeanHalv.fitsOn F y (d / 2) (2 * H)) := by
  refine (hglobal.union (hrect.union hbernstein)).mono le_rfl ?_
  intro ω h F hF
  have hg := h.1 F hF
  exact ⟨hg, GW.LeanHalv.cube_root_halving (hmono ω F hF) hH hD hb hmesh₁ hmesh₂
    hbuf hsteps grid (single ω F hF hg h.2.1 h.2.2) (coarse ω F hF hg)⟩

/-- One measurable score envelope controls all admissible fits at every cut.
The measure may vary with sample size. -/
theorem exterior_exception {Fit : Type*} {μ : Measure Ω} (fits : Ω → Set Fit)
    (window : Set ℝ) (score : Ω → Fit → ℝ → ℝ) (oracle : Ω → ℝ → ℝ)
    (M : Ω → ℝ≥0∞) (hM : Measurable M) {budget : ℝ≥0∞}
    (hmean : (∫⁻ ω, M ω ∂μ) ≤ budget)
    (hscore : ∀ ω F, F ∈ fits ω → ∀ s ∈ window,
      ENNReal.ofReal |score ω F s - oracle ω s| ≤ M ω)
    {ξ : ℝ} (hξ : 0 < ξ) :
    Except μ (budget / ENNReal.ofReal ξ)
      (fun ω => ∀ F ∈ fits ω, ∀ s ∈ window, |score ω F s - oracle ω s| ≤ ξ) := by
  let cutoff := ENNReal.ofReal ξ
  have hcut₀ : cutoff ≠ 0 := by simpa [cutoff] using hξ
  have hcutTop : cutoff ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨{ω | cutoff ≤ M ω}, measurableSet_le measurable_const hM, ?_, ?_⟩
  · intro ω hω F hF s hs
    have hlt : M ω < cutoff := lt_of_not_ge hω
    have hle : ENNReal.ofReal |score ω F s - oracle ω s| ≤ ENNReal.ofReal ξ :=
      (hscore ω F hF s hs).trans hlt.le
    exact (ENNReal.ofReal_le_ofReal_iff hξ.le).mp hle
  · exact (meas_ge_le_lintegral_div hM.aemeasurable hcut₀ hcutTop).trans
      (ENNReal.div_le_div_right hmean cutoff)

/-- Join both oriented comparisons with data geometry and uniform score
error. The boundary comparison applies to the fiber restricted to the balls. -/
theorem window_exception {Fit : Type*} {μ : Measure Ω} (fits : Ω → Set Fit)
    (onBalls geometry : Ω → Prop) (left right : Fit → ℝ) (x : ℝ)
    (scoreOK : Ω → Prop) {eRight eLeft : ℝ} {geomBudget scoreBudget : ℝ≥0∞}
    (heRight : 0 ≤ eRight) (heLeft : 0 ≤ eLeft)
    (hRight : Except μ (ENNReal.ofReal eRight)
      (fun ω => ∀ F ∈ {F ∈ fits ω | onBalls ω}, x < right F))
    (hLeft : Except μ (ENNReal.ofReal eLeft)
      (fun ω => ∀ F ∈ {F ∈ fits ω | onBalls ω}, 1 - x < 1 - left F))
    (hGeom : Except μ geomBudget geometry) (hScore : Except μ scoreBudget scoreOK) :
    Except μ (ENNReal.ofReal (eRight + eLeft) + (geomBudget + scoreBudget))
      (fun ω => onBalls ω → geometry ω ∧ scoreOK ω ∧
        ∀ F ∈ fits ω, left F < x ∧ x < right F) := by
  have hBoundary : Except μ (ENNReal.ofReal (eRight + eLeft))
      (fun ω => ∀ F ∈ {F ∈ fits ω | onBalls ω}, left F < x ∧ x < right F) :=
    GW.LEANP11.strict_window_event μ (fun ω => {F ∈ fits ω | onBalls ω})
      left right heRight heLeft hRight hLeft
  refine (hBoundary.union (hGeom.union hScore)).mono le_rfl ?_
  exact fun ω h hb => ⟨h.2.1, h.2.2, fun F hF => h.1 F ⟨hF, hb⟩⟩

/-- Choose the fitting balls for the target confidence first. The boundary
budget is made small by growing the window. The remaining error budgets
vanish with sample size at each fixed window. -/
theorem eventual_joint_exception {Ball : Type*} (P : ℕ → Measure Ω)
    (onBalls : Ball → ℕ → Ω → Prop) (ready : Ball → ℕ → ℕ → Ω → Prop)
    (boundary : Ball → ℕ → ℝ≥0∞) (remainder : Ball → ℕ → ℕ → ℝ≥0∞)
    (hfit : ∀ γ : ℝ≥0∞, 0 < γ → ∃ B : Ball,
      ∀ᶠ n in atTop, Except (P n) γ (onBalls B n))
    (hboundary : ∀ B, Tendsto (boundary B) atTop (𝓝 0))
    (hremainder : ∀ B R, Tendsto (remainder B R) atTop (𝓝 0))
    (hwindow : ∀ B, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      Except (P n) (boundary B R + remainder B R n)
        (fun ω => onBalls B n ω → ready B R n ω))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B, ∃ bad : ℕ → ℕ → Set Ω, (∀ R n, MeasurableSet (bad R n)) ∧
      (∀ R n ω, ω ∉ bad R n → onBalls B n ω ∧ ready B R n ω) ∧
      ∀ᶠ R in atTop, ∀ᶠ n in atTop, (P n).real (bad R n) ≤ ε := by
  classical
  have hthird : 0 < ε / 3 := by positivity
  let γ := ENNReal.ofReal (ε / 3)
  have hγ : 0 < γ := ENNReal.ofReal_pos.mpr hthird
  obtain ⟨B, hB⟩ := hfit γ hγ
  have hsmall : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      Except (P n) (ENNReal.ofReal ε) (fun ω => onBalls B n ω ∧ ready B R n ω) := by
    filter_upwards [hwindow B, (hboundary B).eventually_lt_const hγ] with R hR hb
    filter_upwards [hB, hR, (hremainder B R).eventually_lt_const hγ] with n hf hw hr
    have hsum : γ + (boundary B R + remainder B R n) ≤ ENNReal.ofReal ε := by
      calc
        _ ≤ γ + (γ + γ) := add_le_add_left (add_le_add hb.le hr.le) _
        _ = _ := by
          dsimp [γ]
          rw [← ENNReal.ofReal_add hthird.le hthird.le,
            ← ENNReal.ofReal_add hthird.le (by positivity)]
          congr 1
          ring
    exact (hf.union hw).mono hsum (fun ω h => ⟨h.1, h.2 h.1⟩)
  let good R n ω := onBalls B n ω ∧ ready B R n ω
  have hex (R n : ℕ) : ∃ S : Set Ω, MeasurableSet S ∧ (∀ ω ∉ S, good R n ω) ∧
      (Except (P n) (ENNReal.ofReal ε) (good R n) → (P n).real S ≤ ε) := by
    by_cases h : Except (P n) (ENNReal.ofReal ε) (good R n)
    · obtain ⟨S, hm, hg, hs⟩ := h
      refine ⟨S, hm, hg, fun _ => ?_⟩
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq
        (ENNReal.toReal_ofReal hε.le)
    · exact ⟨univ, MeasurableSet.univ, fun ω hω => (hω (mem_univ ω)).elim,
        fun hf => (h hf).elim⟩
  choose bad hm hg hprob using hex
  exact ⟨B, bad, hm, hg, hsmall.mono fun R hR => hR.mono fun n hn => hprob R n hn⟩

/-- Assemble one family with the same indices as the exception input of
the integration theorem. The consumer supplies the deterministic projection
from its window predicates to the switch data. -/
theorem switch_exception_family {Ball : Type*} (P : ℕ → Measure Ω)
    (onBalls : ℝ → Ball → ℕ → Ω → Prop)
    (ready : ℝ → ℝ → Ball → ℕ → ℕ → Ω → Prop)
    (switchReady : ℝ → ℝ → ℕ → ℕ → Ω → Prop)
    (boundary : ℝ → Ball → ℕ → ℝ≥0∞)
    (remainder : ℝ → ℝ → Ball → ℕ → ℕ → ℝ≥0∞)
    (hfit : ∀ z (γ : ℝ≥0∞), 0 < γ → ∃ B,
      ∀ᶠ n in atTop, Except (P n) γ (onBalls z B n))
    (hboundary : ∀ z B, Tendsto (boundary z B) atTop (𝓝 0))
    (hremainder : ∀ z ε B R, 0 < ε → Tendsto (remainder z ε B R) atTop (𝓝 0))
    (hwindow : ∀ z ε B, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      Except (P n) (boundary z B R + remainder z ε B R n)
        (fun ω => onBalls z B n ω → ready z ε B R n ω))
    (hswitch : ∀ z ε B R n ω, 0 < ε →
      onBalls z B n ω → ready z ε B R n ω → switchReady z ε R n ω) :
    ∃ bad : ℝ → ℝ → ℕ → ℕ → Set Ω,
      (∀ z ε R n, MeasurableSet (bad z ε R n)) ∧
      (∀ z ε R n ω, ω ∉ bad z ε R n → switchReady z ε R n ω) ∧
      ∀ z ε, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop, (P n).real (bad z ε R n) ≤ ε := by
  classical
  have hex (z ε : ℝ) : ∃ S : ℕ → ℕ → Set Ω, (∀ R n, MeasurableSet (S R n)) ∧
      (∀ R n ω, ω ∉ S R n → switchReady z ε R n ω) ∧
      (0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop, (P n).real (S R n) ≤ ε) := by
    by_cases hε : 0 < ε
    · obtain ⟨B, S, hm, hg, hp⟩ := eventual_joint_exception P (onBalls z) (ready z ε)
        (boundary z) (remainder z ε) (hfit z) (hboundary z)
        (fun B R => hremainder z ε B R hε) (fun B => hwindow z ε B hε) hε
      exact ⟨S, hm, fun R n ω hω =>
        hswitch z ε B R n ω hε (hg R n ω hω).1 (hg R n ω hω).2, fun _ => hp⟩
    · exact ⟨fun _ _ => univ, fun _ _ => MeasurableSet.univ,
        fun _ _ ω hω => (hω (mem_univ ω)).elim, fun h => (hε h).elim⟩
  choose S hm hg hp using hex
  exact ⟨S, hm, hg, hp⟩

#print axioms Except.of_outer
#print axioms Except.mono
#print axioms Except.union
#print axioms fitting_balls
#print axioms exterior_exception
#print axioms window_exception
#print axioms eventual_joint_exception
#print axioms switch_exception_family

end GW.LEANG3
