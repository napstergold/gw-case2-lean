import GW.LEANINT.Switch
import GW.LEANBM.Chernoff
import GW.LEANINT.Weak

/-!
# Compact-design integration

The endpoint is conditional on the displayed experimental and Brownian inputs.
The sample-wise switch is derived from the separated likelihood, occupancy
and exterior error. The whole-line minimizer uses the measurable selector.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace GW.LEANINT

/-- Apply the measurable leftmost maximizer to the negative oracle score. -/
noncomputable def wholeMin (score : ℝ → ℝ) : ℝ :=
  LEANBM.argmax (fun s => -score s)

theorem measurable_wholeMin {Θ : Type*} [MeasurableSpace Θ]
    {score : Θ → ℝ → ℝ} (hmeas : ∀ q : ℚ, Measurable (fun ω => score ω q)) :
    Measurable (fun ω => wholeMin (score ω)) :=
  LEANBM.measurable_argmax (fun q => (hmeas q).neg)

theorem wholeMin_optimal {score : ℝ → ℝ}
    (hcont : Continuous score) (hcoer : Tendsto score (cocompact ℝ) atTop) :
    ∀ t, score (wholeMin score) ≤ score t := by
  intro t
  exact neg_le_neg_iff.mp
    ((LEANBM.argmax_spec hcont.neg (tendsto_neg_atTop_atBot.comp hcoer)).1 t)

theorem wholeMin_unique {score : ℝ → ℝ}
    (hcont : Continuous score) (hcoer : Tendsto score (cocompact ℝ) atTop)
    (hunique : ∀ x y, (∀ t, score x ≤ score t) → (∀ t, score y ≤ score t) → x = y) :
    ∀ s, score s ≤ score (wholeMin score) → s = wholeMin score :=
  fun s hs => hunique s _ (fun t => hs.trans (wholeMin_optimal hcont hcoer t))
    (wholeMin_optimal hcont hcoer)

private noncomputable def clip (R : ℕ) (t : ℝ) : ℝ := min (max t (-(R : ℝ))) R

private theorem clip_mem (R : ℕ) (t : ℝ) : clip R t ∈ Icc (-(R : ℝ)) (R : ℝ) := by
  have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
  exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

private theorem clip_eq {R : ℕ} {t : ℝ} (h : t ∈ Icc (-(R : ℝ)) (R : ℝ)) :
    clip R t = t := by
  rw [clip, max_eq_left h.1, min_eq_left h.2]

private noncomputable def penalized (R : ℕ) (score : ℝ → ℝ) (t : ℝ) : ℝ :=
  score (clip R t) + |t - clip R t|

/-- The measurable compact-window selector minimizes a coercive extension whose
penalty is the distance to the window. -/
noncomputable def windowMin (R : ℕ) (score : ℝ → ℝ) : ℝ := wholeMin (penalized R score)

theorem measurable_windowMin {Θ : Type*} [MeasurableSpace Θ] {score : Θ → ℝ → ℝ}
    (hmeas : ∀ q : ℚ, Measurable (fun ω => score ω q)) (R : ℕ) :
    Measurable (fun ω => windowMin R (score ω)) := by
  apply measurable_wholeMin
  intro q
  let c : ℚ := min (max q (-(R : ℚ))) R
  have hcast : (c : ℝ) = clip R q := by simp [c, clip, Rat.cast_max, Rat.cast_min]
  simpa only [hcast, penalized] using (hmeas c).add_const |(q : ℝ) - clip R q|

theorem windowMin_spec {score : ℝ → ℝ} (hscore : Continuous score) (R : ℕ) :
    windowMin R score ∈ Icc (-(R : ℝ)) (R : ℝ) ∧
      ∀ s ∈ Icc (-(R : ℝ)) (R : ℝ), score (windowMin R score) ≤ score s := by
  have hclip : Continuous (clip R) :=
    (continuous_id.max continuous_const).min continuous_const
  have hcont : Continuous (penalized R score) :=
    (hscore.comp hclip).add ((continuous_id.sub hclip).abs)
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMinOn
    ⟨clip R 0, clip_mem R 0⟩ hscore.continuousOn
  have hcoer : Tendsto (penalized R score) (cocompact ℝ) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    let M := b - score y + (R : ℝ)
    filter_upwards [(isCompact_Icc (a := -M) (b := M)).compl_mem_cocompact] with t ht
    have ht' : M < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
    have htri : |t| ≤ |t - clip R t| + |clip R t| := by
      simpa only [sub_add_cancel] using abs_add_le (t - clip R t) (clip R t)
    have hbound := abs_le.mpr (clip_mem R t)
    have hy' : score y ≤ score (clip R t) := hy (clip_mem R t)
    dsimp [penalized]
    dsimp [M] at ht'
    linarith
  let u := windowMin R score
  have hu := wholeMin_optimal hcont hcoer
  have hfix : clip R u = u := by
    have hc := hu (clip R u)
    change penalized R score u ≤ penalized R score (clip R u) at hc
    simp only [penalized, clip_eq (clip_mem R u), sub_self, abs_zero, add_zero] at hc
    exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _)))).symm
  have hmem : u ∈ Icc (-(R : ℝ)) (R : ℝ) := hfix ▸ clip_mem R u
  refine ⟨hmem, fun s hs => ?_⟩
  have h := hu s
  change penalized R score u ≤ penalized R score s at h
  simpa only [penalized, hfix, clip_eq hs, sub_self, abs_zero, add_zero] using h

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]

/-- The likelihood threshold indexed by the normalized statistic's test value. -/
noncomputable def testLevel (y₀ z : ℝ) (n : ℕ) : ℝ :=
  y₀ + (((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ))⁻¹ * z

/-- The event that the score gap on a comparison interval exceeds the transfer error. -/
noncomputable def oracleGapSet (oracle : Ω → ℝ → ℝ) (R ξ : ℝ) (side : Set ℝ) : Set Ω :=
  {ω | 2 * ξ < sInf (oracle ω '' side) - sInf (oracle ω '' Icc (-R) R)}

/-- Weak convergence in Theorem 1, from the separated likelihood and oracle inputs.
The caller supplies the compact-design model through its sample laws, maximizing
fibers and quantitative event estimates. The Brownian law and path properties
also remain explicit inputs. -/
theorem compact_design
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    (fits : ℕ → Ω → Set (ℝ → ℝ))
    (chooseFit : ℕ → Ω → ℝ → ℝ) (y₀ : ℝ)
    (hfit : ∀ n, ∀ᵐ ω ∂P n, chooseFit n ω ∈ fits n ω)
    (hvalue : ∀ n, Measurable (fun ω => chooseFit n ω y₀))
    {σ j f₀ k : ℝ} (hσ : 0 < σ) (hf₀ : 0 < f₀) (hk : 0 < k)
    (variance : σ ^ 2 = 2 * j / 3) (diagonal : j = k / f₀ ^ 2)
    (score : ℝ → Θ → ℝ → ℝ)
    (score_measurable : ∀ (z : ℝ) (q : ℚ), Measurable (fun ω => score z ω q))
    (score_paths : ∀ z, ∀ᵐ ω ∂Q, Continuous (score z ω) ∧
      Tendsto (score z ω) (cocompact ℝ) atTop ∧
      ∀ x y, (∀ t, score z ω x ≤ score z ω t) →
        (∀ t, score z ω y ≤ score z ω t) → x = y)
    (argmin_law : ∀ z, Q.map (fun ω => wholeMin (score z ω)) =
      ν.map (fun x => z - (2 / σ) ^ (2 / 3 : ℝ) * x))
    (oracle : ℝ → ℕ → ℕ → Ω → ℝ → ℝ)
    (δ ξ : ℝ → ℝ → ℕ → ℝ) (bad : ℝ → ℝ → ℕ → ℕ → Set Ω)
    (some_measurable : ∀ z n, MeasurableSet
      (LEANBP.someBelow fits (fun n F => F y₀ - testLevel y₀ z n) n 0))
    (switch_inputs : ∀ z ε R n ω, ω ∉ bad z ε R n →
      δ z ε R ≤ (R : ℝ) ∧ ∀ F ∈ fits n ω,
      ∃ h : SeparatedFit F (testLevel y₀ z n) y₀
        ((((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ))⁻¹) (R : ℝ) (δ z ε R),
      ∀ s ∈ Icc (-(R : ℝ)) (R : ℝ),
        |LEANSW.retainedProcess h.count h.coord h.mark (testLevel y₀ z n) y₀
          ((((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ))⁻¹) s - oracle z R n ω s| ≤ ξ z ε R)
    (oracle_gaps : ∀ z ε, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      Q.real {ω | 0 < windowMin R (score z ω)} - ε ≤
        (P n).real (oracleGapSet (oracle z R n) R (ξ z ε R) (Icc (-(R : ℝ)) (δ z ε R))) ∧
      1 - Q.real {ω | 0 < windowMin R (score z ω)} - ε ≤
        (P n).real (oracleGapSet (oracle z R n) R (ξ z ε R) (Icc (-δ z ε R) (R : ℝ))))
    (exceptions : ∀ z ε, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      (P n).real (bad z ε R n) ≤ ε) :
    let scaled := fun (n : ℕ) ω => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (chooseFit n ω y₀ - y₀)
    let Pprob : ℕ → ProbabilityMeasure Ω := fun n => ⟨P n, inferInstance⟩
    let νprob : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
    let scaled_measurable : ∀ n, Measurable (scaled n) :=
      fun n => measurable_const.mul ((hvalue n).sub measurable_const)
    let dilation : ℝ → ℝ := fun x => (6 * f₀ ^ 2 / k) ^ (1 / 3 : ℝ) * x
    let dilation_measurable : Measurable dilation := measurable_const.mul measurable_id
    Tendsto (fun n => (Pprob n).map (scaled_measurable n).aemeasurable) atTop
      (𝓝 (νprob.map dilation_measurable.aemeasurable)) := by
  dsimp only
  apply tendsto_of_cdf
  refine LEANBP.compact_design P Q ν fits (fun F => F y₀) chooseFit y₀ hfit hvalue hσ hf₀ hk
    variance diagonal (fun z R ω => windowMin R (score z ω)) (fun z ω => wholeMin (score z ω))
    (fun z R => measurable_windowMin (score_measurable z) R)
    (fun z => measurable_wholeMin (score_measurable z)) score ?_ argmin_law ?_
  · intro z
    filter_upwards [score_paths z] with ω hpath
    exact ⟨wholeMin_unique hpath.1 hpath.2.1 hpath.2.2,
      fun R => (windowMin_spec hpath.1 R).2⟩
  · intro z ε hε
    let posGap (ε : ℝ) (R n : ℕ) :=
      oracleGapSet (oracle z R n) R (ξ z ε R) (Icc (-(R : ℝ)) (δ z ε R))
    let negGap (ε : ℝ) (R n : ℕ) :=
      oracleGapSet (oracle z R n) R (ξ z ε R) (Icc (-δ z ε R) (R : ℝ))
    have pos_switch : ∀ ε R n, posGap ε R n \ bad z ε R n ⊆
        LEANBP.allBelow fits (fun n F => F y₀ - testLevel y₀ z n) n 0 := by
      intro ε R n ω hω F hF
      obtain ⟨hδ, hdata⟩ := switch_inputs z ε R n ω hω.2
      obtain ⟨h, hclose⟩ := hdata F hF
      exact sub_nonpos.mpr ((threshold_of_oracle_gap h hδ hclose).1 hω.1)
    have neg_switch : ∀ ε R n, negGap ε R n \ bad z ε R n ⊆
        (LEANBP.someBelow fits (fun n F => F y₀ - testLevel y₀ z n) n 0)ᶜ := by
      rintro ε R n ω hω ⟨F, hF, hle⟩
      obtain ⟨hδ, hdata⟩ := switch_inputs z ε R n ω hω.2
      obtain ⟨h, hclose⟩ := hdata F hF
      exact (not_lt_of_ge (sub_nonpos.mp hle)) ((threshold_of_oracle_gap h hδ hclose).2 hω.1)
    simpa only [LEANBP.allBelow, LEANBP.someBelow, sub_nonpos, testLevel] using
      LEANBP.uniform_switch P fits (fun n F => F y₀ - testLevel y₀ z n) 0
        (fun R => Q.real {ω | 0 < windowMin R (score z ω)})
        posGap negGap (bad z) (some_measurable z) pos_switch neg_switch
        (oracle_gaps z) (exceptions z) ε hε

#print axioms measurable_wholeMin
#print axioms wholeMin_optimal
#print axioms wholeMin_unique
#print axioms measurable_windowMin
#print axioms windowMin_spec
#print axioms compact_design

end GW.LEANINT
