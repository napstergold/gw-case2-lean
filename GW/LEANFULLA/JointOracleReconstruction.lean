import GW.LEANFULLA.JointOracleTrace
import GW.LEANFULLA.JointOracleOscillation

/-! Continuous reconstruction on the finite union of the target windows. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open private measurableEmbedding_mixed_row measurable_mixed_row_iff from GW.LEANFULLA.FixedOracleWindow

structure JointWindow (d R : ℕ) where
  target : Fin d
  cut : LEANG4.Window (R : ℝ)

private def windowCoordinates {d R : ℕ} (p : JointWindow d R) : ℕ × LEANG4.Window (R : ℝ) :=
  (p.target.val, p.cut)

/-- The target index has the distance inherited from the natural numbers. -/
scoped instance jointWindowMetric (d R : ℕ) : MetricSpace (JointWindow d R) :=
  MetricSpace.induced windowCoordinates (by
    rintro ⟨j,s⟩ ⟨l,t⟩ he
    obtain ⟨hj, hs⟩ := Prod.mk.inj he
    have hj' : j = l := Fin.val_injective hj
    change s = t at hs
    cases hj'
    cases hs
    rfl) inferInstance

private theorem jointWindow_dist {d R : ℕ} (p q : JointWindow d R) :
    dist p q = max (dist (p.target : ℕ) (q.target : ℕ)) (dist p.cut q.cut) := rfl

private theorem jointWindow_same_target {d R : ℕ} {p q : JointWindow d R} (h : dist p q < 1) :
    p.target = q.target := by
  rw [jointWindow_dist] at h
  apply Fin.val_injective
  have h' : |(p.target.val : ℝ) - q.target.val| < 1 := by
    rw [← Nat.dist_eq]
    exact (le_max_left _ _).trans_lt h
  have hi : -(1 : ℤ) < (p.target.val : ℤ) - (q.target.val : ℤ) := by
    exact_mod_cast (abs_lt.mp h').1
  have hj : (p.target.val : ℤ) - (q.target.val : ℤ) < 1 := by
    exact_mod_cast (abs_lt.mp h').2
  omega

private theorem continuous_jointWindow_target {d R : ℕ} :
    Continuous (JointWindow.target (d := d) (R := R)) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hc : ContinuousAt (fun _ : JointWindow d R => p.target) p := continuousAt_const
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds p zero_lt_one] with q hq
  exact jointWindow_same_target hq

private theorem continuous_jointWindow_cut {d R : ℕ} :
    Continuous (JointWindow.cut (d := d) (R := R)) :=
  (show LipschitzWith 1 (JointWindow.cut (d := d) (R := R)) from by
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    simpa only [jointWindow_dist, NNReal.coe_one, one_mul] using
      (le_max_right (dist (p.target : ℕ) (q.target : ℕ)) (dist p.cut q.cut))).continuous

scoped instance jointWindowCompact (d R : ℕ) : CompactSpace (JointWindow d R) := by
  have hslice (j : Fin d) : Continuous (JointWindow.mk (R := R) j) :=
    (show LipschitzWith 1 (JointWindow.mk (R := R) j) from by
      rw [lipschitzWith_iff_dist_le_mul]
      intro s t
      simp [jointWindow_dist, dist_nonneg]).continuous
  refine ⟨?_⟩
  have he : (univ : Set (JointWindow d R)) = ⋃ j : Fin d, range (JointWindow.mk j) := by
    ext p
    simp only [mem_univ, true_iff, mem_iUnion, mem_range]
    exact ⟨p.target,p.cut, by cases p; rfl⟩
  rw [he]
  exact isCompact_iUnion fun j => isCompact_range (hslice j)

scoped instance jointPathsMeasurable (d R : ℕ) :
    MeasurableSpace C(JointWindow d R, ℝ) := borel _
scoped instance jointPathsBorel (d R : ℕ) : BorelSpace C(JointWindow d R, ℝ) := ⟨rfl⟩

local instance (R : ℕ) : MeasurableSpace C(LEANG4.Window (R : ℝ), ℝ) := borel _
local instance (R : ℕ) : BorelSpace C(LEANG4.Window (R : ℝ), ℝ) := ⟨rfl⟩

private theorem continuous_join_windows {d R : ℕ} (f : Fin d → C(LEANG4.Window (R : ℝ), ℝ)) :
    Continuous (fun p : JointWindow d R => f p.target p.cut) :=
  (continuous_of_discreteTopology.comp continuous_jointWindow_target).eval continuous_jointWindow_cut

set_option maxHeartbeats 600000 in
/-- A continuous path on the finite union has one restriction for each
target. The simultaneous reconstruction errors tend to zero in outer probability. -/
theorem mixed_joint_oracle_reconstruction {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {d : ℕ}
    {y z : Fin d → ℝ} (hy : ∀ j, y j ∈ Ioo 0 1) (hyinj : Injective y)
    {α : ℝ} (hα : 1/3 < α) (hα' : α < 1) {R : ℕ} (hR : 0 < R) :
    let P := mixedOracleRowsProbability hμ
    let Q := jointBrownianProbability d
    let σ := fun j => Real.sqrt (2*J (y j,y j)/3)
    let score := fun j => LEANG5.oracleScore (B := LEANH3.continuousDyadic) (σ j) (z j)
    ∃ (X : (Fin d → LEANI1.BrownianPair) → C(JointWindow d R, ℝ)) (hX : Measurable X),
      (∀ w p, X w p = score p.target (w p.target) p.cut - score p.target (w p.target) (-(R : ℝ))) ∧
      ∃ (G : ℕ → MixedOracleRows → C(JointWindow d R, ℝ)) (hG : ∀ n, Measurable (G n)),
        Tendsto (fun n => (P n).map (hG n).aemeasurable) atTop (𝓝 (Q.map hX.aemeasurable)) ∧
        ∀ a > 0, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop,
          (P n : Measure MixedOracleRows) {w | ∃ p : JointWindow d R,
            a < dist (G n w p) (mixedOracleWindow (y p.target) α (z p.target) R w.1 w.2 p.cut)} ≤ ε := by
  classical
  intro P Q σ score
  let W := LEANG4.Window (R : ℝ)
  let F (w : MixedOracleRows) (p : JointWindow d R) :=
    mixedOracleWindow (y p.target) α (z p.target) R w.1 w.2 p.cut
  have hF (p : JointWindow d R) : Measurable (fun w => F w p) := by
    exact (measurable_mixed_row_iff _).mpr fun n =>
      measurable_mixedOracleWindow (y p.target) α (z p.target) R n p.cut
  choose Y hY hYeq using fun j : Fin d => LEANI1.measurable_brownian_window R (σ j) (z j)
  let join (f : Fin d → C(W, ℝ)) : C(JointWindow d R, ℝ) :=
    ⟨fun p => f p.target p.cut, continuous_join_windows f⟩
  have hjoin : Continuous join := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    let U := (Fin d → C(W, ℝ)) × JointWindow d R
    have hi : Continuous (fun p : U => p.2.target) := continuous_jointWindow_target.comp continuous_snd
    have hselect : Continuous (fun p : U => p.1 p.2.target) := by
      rw [continuous_iff_continuousAt]
      intro p
      have hc : Continuous (fun x : U => x.1 p.2.target) := (continuous_apply _).comp continuous_fst
      refine hc.continuousAt.congr_of_eventuallyEq ?_
      have he : ∀ᶠ x in 𝓝 p, x.2.target = p.2.target :=
        hi.continuousAt.eventually (mem_nhds_discrete.mpr (mem_singleton _))
      exact he.mono fun x hx => by
        change x.1 x.2.target = x.1 p.2.target
        rw [hx]
    exact hselect.eval (continuous_jointWindow_cut.comp continuous_snd)
  let X (w : Fin d → LEANI1.BrownianPair) := join (fun j => Y j (w j))
  have hX : Measurable X := hjoin.measurable.comp
    (measurable_pi_lambda _ fun j => (hY j).comp (measurable_pi_apply j))
  have hmatch (w : Fin d → LEANI1.BrownianPair) (p : JointWindow d R) :
      X w p = score p.target (w p.target) p.cut - score p.target (w p.target) (-(R : ℝ)) := hYeq p.target _ _
  refine ⟨X, hX, hmatch, ?_⟩
  apply LEANFCLT3.exists_reconstruction_tendsto P Q (fun _ => F) X (fun _ => hF) hX
  · intro I _ p
    let q (_ : Fin d) (i : I) : W := (p i).cut
    have htraces := tendsto_mixed_joint_oracle_traces hμ (z := z) hy hyinj hα hα'
      (Nat.cast_nonneg R) q
    let read (u : (Σ _ : Fin d, I) → ℝ) (i : I) := u ⟨(p i).target,i⟩
    have hread : Continuous read := continuous_pi fun i =>
      continuous_apply (π := fun _ : (Σ _ : Fin d, I) => ℝ) ⟨(p i).target,i⟩
    have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ htraces hread
    convert hmap using 1
    · funext n
      apply Subtype.ext
      change Measure.map (fun w i => F w (p i)) (Measure.map (Sigma.mk n) (cellSampleLaw μ n)) =
        Measure.map read (Measure.map (fun w (i : Σ _ : Fin d, I) =>
          mixedOracleWindow (y i.1) α (z i.1) R n w (q i.1 i.2)) (cellSampleLaw μ n))
      rw [Measure.map_map (measurable_pi_lambda _ (fun i => hF (p i)))
        (measurableEmbedding_mixed_row n).measurable]
      rw [Measure.map_map hread.measurable (measurable_pi_lambda _ (fun i =>
        measurable_mixedOracleWindow (y i.1) α (z i.1) R n (q i.1 i.2)))]
      rfl
    · congr 1
      apply Subtype.ext
      change Measure.map (fun w i => X w (p i)) (Q : Measure (Fin d → LEANI1.BrownianPair)) =
        Measure.map read (Measure.map (fun w (i : Σ _ : Fin d, I) =>
          score i.1 (w i.1) (q i.1 i.2) - score i.1 (w i.1) (-(R : ℝ))) (Q : Measure (Fin d → LEANI1.BrownianPair)))
      have hm : Measurable (fun (w : Fin d → LEANI1.BrownianPair) (i : Σ _ : Fin d, I) =>
          score i.1 (w i.1) (q i.1 i.2) - score i.1 (w i.1) (-(R : ℝ))) :=
        measurable_pi_lambda _ fun i =>
          (((LEANG5.oracleScore_measurable LEANH3.measurable_continuousDyadic (σ i.1) (z i.1) (q i.1 i.2)).sub
            (LEANG5.oracleScore_measurable LEANH3.measurable_continuousDyadic (σ i.1) (z i.1) (-(R : ℝ)))).comp
              (measurable_pi_apply i.1))
      rw [Measure.map_map hread.measurable hm]
      exact Measure.map_congr (ae_of_all _ fun w => funext (fun i => hmatch w (p i)))
  · intro a ha ε hε
    obtain ⟨r, hr, hbound⟩ := eventual_mixed_joint_oracle_oscillation hμ (z := z) hy hα hα' hR ha hε
    refine ⟨min 1 r, lt_min zero_lt_one hr, ?_⟩
    filter_upwards [hbound] with n hn
    refine (measure_mono ?_).trans hn
    intro w hw
    refine Classical.byContradiction fun hg => ?_
    apply hw
    intro p₁ p₂ hp
    have heq := jointWindow_same_target (hp.trans_le (min_le_left ..))
    have hp₂ : dist p₁.cut p₂.cut < r := by
      rw [jointWindow_dist] at hp
      exact ((le_max_right _ _).trans_lt hp).trans_le (min_le_right ..)
    have hgood : w ∉ LEANFCLT3.oscFailure
        (fun w t => F w ⟨p₁.target,t⟩) r a := fun hw' => hg (mem_iUnion.2 ⟨p₁.target,hw'⟩)
    have hgood' : ∀ s t : W, dist s t < r →
        dist (F w ⟨p₁.target,s⟩) (F w ⟨p₁.target,t⟩) ≤ a := not_not.mp hgood
    rcases p₁ with ⟨j,s⟩
    rcases p₂ with ⟨l,t⟩
    change j = l at heq
    subst l
    exact hgood' s t hp₂

#print axioms mixed_joint_oracle_reconstruction

end GW.LEANFULLA
