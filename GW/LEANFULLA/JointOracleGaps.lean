import GW.LEANFULLA.JointGapMargin

/-! Simultaneous gap bounds for the occupied mixed-schedule oracle. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANG5 LEANH3
open LEANG4 (Window)
open LEANINT (windowMin oracleGapSet)
open private measurableEmbedding_mixed_row mixed_oracle_window_bounded from GW.LEANFULLA.FixedOracleWindow

private theorem jointBrownian_ae {d : ℕ} {p : Fin d → LEANI1.BrownianPair → Prop}
    (h : ∀ j, ∀ᵐ w ∂(LEANI1.brownianProbability : Measure LEANI1.BrownianPair), p j w) :
    ∀ᵐ w ∂(jointBrownianProbability d : Measure (Fin d → LEANI1.BrownianPair)), ∀ j, p j (w j) := by
  apply eventually_all.mpr
  intro j
  have hp : MeasurePreserving (fun w : Fin d → LEANI1.BrownianPair => w j)
      (jointBrownianProbability d : Measure (Fin d → LEANI1.BrownianPair))
      (LEANI1.brownianProbability : Measure LEANI1.BrownianPair) :=
    ⟨measurable_pi_apply j, jointBrownian_eval d j⟩
  exact hp.quasiMeasurePreserving.ae (h j)

/-- The product of the probabilities of the positive signs on the fixed windows. -/
def jointPositiveWindowProbability {d : ℕ} (R : ℕ) (σ z : Fin d → ℝ) : ℝ :=
  ∏ j, LEANI1.brownianProbability.toMeasure.real
    {w | 0 < windowMin R (oracleScore (B := continuousDyadic) (σ j) (z j) w)}

private theorem joint_positive_window_prob {d R : ℕ} (σ z : Fin d → ℝ) :
    (jointBrownianProbability d).toMeasure.real {w |
      ∀ j, 0 < windowMin R (oracleScore (B := continuousDyadic) (σ j) (z j) (w j))} =
      jointPositiveWindowProbability R σ z := by
  classical
  let S (j : Fin d) := {w | 0 < windowMin R (oracleScore (B := continuousDyadic) (σ j) (z j) w)}
  change ((Measure.pi fun _ : Fin d => LEANI1.brownianProbability.toMeasure) {w | ∀ j, w j ∈ S j}).toReal =
    ∏ j, (LEANI1.brownianProbability.toMeasure (S j)).toReal
  rw [show {w | ∀ j, w j ∈ S j} = univ.pi S by ext w; simp, Measure.pi_pi, ENNReal.toReal_prod]

private theorem window_restrict_range {R : ℕ} (f : ℝ → ℝ) :
    range (fun s : Window (R : ℝ) => f s) = f '' Icc (-(R : ℝ)) R := by
  ext v
  exact ⟨fun ⟨s, hs⟩ => ⟨s, s.property, hs⟩, fun ⟨s, hs, hv⟩ => ⟨⟨s, hs⟩, hv⟩⟩

set_option maxHeartbeats 700000 in
/-- On the same finite sample, all positive oracle gaps have asymptotic
lower probability given by the Brownian product of positive signs.
The union of negative gaps has the complementary lower bound. -/
theorem eventual_mixed_joint_oracle_gaps {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {d : ℕ}
    {y z : Fin d → ℝ} (hy : ∀ j, y j ∈ Ioo 0 1) (hyinj : Injective y)
    (hJ : ∀ j, 0 < J (y j,y j)) {R : ℕ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    let p := jointPositiveWindowProbability R (fun j => Real.sqrt (2*J (y j,y j)/3)) z
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ ∀ᶠ n in atTop,
      p - ε ≤ (cellSampleLaw μ n).real {w | ∀ j,
        w ∈ oracleGapSet (mixedOracleWindow (y j) (5/12) (z j) R n) R δ (Icc (-(R:ℝ)) δ)} ∧
      1 - p - ε ≤ (cellSampleLaw μ n).real {w | ∃ j,
        w ∈ oracleGapSet (mixedOracleWindow (y j) (5/12) (z j) R n) R δ (Icc (-δ) R)} := by
  intro p
  let P := mixedOracleRowsProbability hμ
  let Q := jointBrownianProbability d
  let σ (j : Fin d) := Real.sqrt (2*J (y j,y j)/3)
  let score (j : Fin d) := oracleScore (B := continuousDyadic) (σ j) (z j)
  let u (w : Fin d → LEANI1.BrownianPair) (j : Fin d) := windowMin R (score j (w j))
  let F (_ : ℕ) (w : MixedOracleRows) (v : JointWindow d R) :=
    mixedOracleWindow (y v.target) (5/12) (z v.target) R w.1 w.2 v.cut
  obtain ⟨X, hX, hmatch, G, hG, hw, herr⟩ := mixed_joint_oracle_reconstruction hμ hy hyinj
    (z := z) (by norm_num : (1 : ℝ)/3 < 5/12) (by norm_num : (5 : ℝ)/12 < 1) hR
  have hσ (j : Fin d) : 0 < σ j := by
    unfold σ
    have := hJ j
    positivity
  have huniq := jointBrownian_ae (fun j => oracle_window_unique measurable_continuousDyadic
    continuousDyadic_finiteIndependentIncrements (fun _ _ => continuousDyadic_increment_law)
    ae_continuous_continuousDyadic (hσ j) (z j) R)
  have hzero : ∀ᵐ w ∂(Q : Measure (Fin d → LEANI1.BrownianPair)), ∀ j, u w j ≠ 0 :=
    jointBrownian_ae (fun j => oracle_window_nonzero measurable_continuousDyadic
      continuousDyadic_finiteIndependentIncrements (fun _ _ => continuousDyadic_increment_law)
      ae_continuous_continuousDyadic (hσ j) (z j) hR)
  have hrad : 0 < (R : ℝ) := by exact_mod_cast hR
  let Y (w : Fin d → LEANI1.BrownianPair) (j : Fin d) : Window (R : ℝ) :=
    ⟨min (max (u w j) (-(R : ℝ))) R,
      ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩⟩
  have hsel : ∀ᵐ w ∂(Q : Measure (Fin d → LEANI1.BrownianPair)), ∀ j, (Y w j : ℝ) = u w j := by
    filter_upwards [huniq] with w h j
    obtain ⟨⟨ha, hb⟩, -⟩ := (h j (u w j)).2 rfl
    exact (congrArg (fun t => min t (R : ℝ)) (max_eq_left ha)).trans (min_eq_left hb)
  have hstrict : ∀ᵐ w ∂(Q : Measure (Fin d → LEANI1.BrownianPair)), ∀ j s, s ≠ Y w j →
      restrictJointPath j (X w) (Y w j) < restrictJointPath j (X w) s := by
    filter_upwards [huniq, hsel] with w h hs j s hne
    change X w ⟨j,Y w j⟩ < X w ⟨j,s⟩
    rw [hmatch, hmatch]
    change score j (w j) (Y w j : ℝ) - score j (w j) (-(R : ℝ)) <
      score j (w j) s - score j (w j) (-(R : ℝ))
    rw [hs j, sub_lt_sub_iff_right]
    have hopt := ((h j (u w j)).2 rfl).2
    refine lt_of_le_of_ne (hopt s s.property) ?_
    intro he
    apply hne
    apply Subtype.ext
    rw [hs j]
    refine (h j s).1 ⟨s.property, fun t ht => ?_⟩
    change score j (w j) s ≤ score j (w j) t
    rw [← he]
    exact hopt t ht
  have hb (n : ℕ) (w : MixedOracleRows) (j : Fin d) :
      BddBelow (range (fun s => F n w ⟨j,s⟩)) := by
    rw [show (fun s => F n w ⟨j,s⟩) = (fun s : Window (R : ℝ) =>
        mixedOracleWindow (y j) (5/12) (z j) R w.1 w.2 s) by rfl, window_restrict_range]
    exact mixed_oracle_window_bounded _ _ _ _ _ _
  obtain ⟨δ, hδ, hδR, hgaps⟩ :=
    eventually_joint_two_gaps hR P Q hG hX hw hb herr Y hstrict hε
  have hp : (Q : Measure (Fin d → LEANI1.BrownianPair)).real {w | ∀ j, 0 < (Y w j : ℝ)} = p := by
    change _ = jointPositiveWindowProbability R σ z
    rw [← joint_positive_window_prob (R := R) σ z]
    apply measureReal_congr
    filter_upwards [hsel] with w hs
    change (∀ j, 0 < (Y w j : ℝ)) = (∀ j, 0 < u w j)
    simp_rw [hs]
  have hn : (Q : Measure (Fin d → LEANI1.BrownianPair)).real {w | ∃ j, (Y w j : ℝ) < 0} = 1 - p := by
    let S : Set (Fin d → LEANI1.BrownianPair) := {w | ∀ j, 0 < (Y w j : ℝ)}
    have hm : MeasurableSet S := by
      change MeasurableSet {w | ∀ j, 0 < (Y w j : ℝ)}
      rw [show {w | ∀ j, 0 < (Y w j : ℝ)} =
        ⋂ j, {w | 0 < (Y w j : ℝ)} by ext; simp]
      apply MeasurableSet.iInter
      intro j
      apply measurableSet_lt measurable_const
      have hu : Measurable fun w => u w j :=
        (LEANINT.measurable_windowMin (fun q => oracleScore_measurable
          measurable_continuousDyadic (σ j) (z j) q) R).comp (measurable_pi_apply j)
      exact (hu.max measurable_const).min measurable_const
    rw [← hp, ← measureReal_univ_eq_one (μ := (Q : Measure (Fin d → LEANI1.BrownianPair))),
      ← measureReal_compl hm]
    apply measureReal_congr
    filter_upwards [hsel, hzero] with w hwy hwz
    change (∃ j, (Y w j : ℝ) < 0) = (¬ ∀ j, 0 < (Y w j : ℝ))
    simp only [not_forall, not_lt]
    apply propext
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, hj.le⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, lt_of_le_of_ne hj (hwy j ▸ hwz j)⟩
  have hleft (f : ℝ → ℝ) :
      (fun s : Window (R : ℝ) => f s) '' {s | (s : ℝ) ≤ δ} = f '' Icc (-(R : ℝ)) δ := by
    ext v
    exact ⟨fun ⟨s, hs, he⟩ => ⟨s, ⟨s.property.1, hs⟩, he⟩,
      fun ⟨s, hs, he⟩ => ⟨⟨s, ⟨hs.1, hs.2.trans hδR.le⟩⟩, hs.2, he⟩⟩
  have hright (f : ℝ → ℝ) :
      (fun s : Window (R : ℝ) => f s) '' {s | -(s : ℝ) ≤ δ} = f '' Icc (-δ) R := by
    ext v
    exact ⟨fun ⟨s, hs, he⟩ => ⟨s, ⟨neg_le.mp hs, s.property.2⟩, he⟩,
      fun ⟨s, hs, he⟩ => ⟨⟨s, ⟨(neg_le_neg hδR.le).trans hs.1, hs.2⟩⟩, neg_le.mpr hs.1, he⟩⟩
  refine ⟨δ, hδ, hδR, ?_⟩
  filter_upwards [hgaps] with n hh
  rw [hp, hn] at hh
  change p - ε ≤ ((cellSampleLaw μ n).map (Sigma.mk n)).real _ ∧
    1 - p - ε ≤ ((cellSampleLaw μ n).map (Sigma.mk n)).real _ at hh
  simpa only [Measure.real, (measurableEmbedding_mixed_row n).map_apply, mem_preimage,
    mem_setOf_eq, F, hleft, hright, window_restrict_range, oracleGapSet] using hh

#print axioms jointPositiveWindowProbability
#print axioms eventual_mixed_joint_oracle_gaps

end GW.LEANFULLA
