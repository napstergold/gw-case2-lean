import GW.LEANFULLA.JointOracleReconstruction

/-! Open gap tests on a common reconstruction of all the windows. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open private jointWindow_dist from GW.LEANFULLA.JointOracleReconstruction
open private beats_of_close from GW.LEANG4.Oracle
open LEANG4 (Beats Window)

/-- At least one of the listed collections of coordinate tests must pass.
One collection containing all indices gives intersection. The collection
of singletons gives union. -/
def Passes {ι : Type*} (tests : Set (Finset ι)) (p : ι → Prop) : Prop :=
  ∃ s ∈ tests, ∀ j ∈ s, p j

theorem Passes.mono {ι : Type*} {tests : Set (Finset ι)} {p q : ι → Prop}
    (h : Passes tests p) (hle : ∀ j, p j → q j) : Passes tests q := by
  obtain ⟨s, hs, hp⟩ := h
  exact ⟨s, hs, fun j hj => hle j (hp j hj)⟩

def restrictJointPath {d R : ℕ} (j : Fin d) (f : C(JointWindow d R, ℝ)) :
    C(Window (R : ℝ), ℝ) :=
  f.comp ⟨JointWindow.mk j, by
    apply LipschitzWith.continuous (K := 1)
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    simp [jointWindow_dist, dist_nonneg]⟩

theorem continuous_restrictJointPath {d R : ℕ} (j : Fin d) :
    Continuous (restrictJointPath (R := R) j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hslice : Continuous (JointWindow.mk (R := R) j) :=
    (show LipschitzWith 1 (JointWindow.mk (R := R) j) from by
      rw [lipschitzWith_iff_dist_le_mul]
      intro s t
      simp [jointWindow_dist, dist_nonneg]).continuous
  exact continuous_fst.eval (hslice.comp continuous_snd)

private theorem isOpen_joint_beats {d R : ℕ} (tests : Set (Finset (Fin d)))
    (side : Fin d → Set (Window (R : ℝ))) (a : ℝ) :
    IsOpen {f : C(JointWindow d R, ℝ) |
      Passes tests (fun j => Beats (side j) a (restrictJointPath j f))} := by
  have he : {f : C(JointWindow d R, ℝ) |
      Passes tests (fun j => Beats (side j) a (restrictJointPath j f))} =
      ⋃ s ∈ tests, ⋂ j ∈ s, (restrictJointPath j) ⁻¹' {g | Beats (side j) a g} := by
    ext f
    simp [Passes]
  rw [he]
  exact isOpen_iUnion fun s => isOpen_iUnion fun _ =>
    isOpen_biInter_finset fun j _ =>
      (LEANG4.isOpen_beats (side j) a).preimage (continuous_restrictJointPath j)

set_option maxHeartbeats 500000 in
/-- Portmanteau gives simultaneous gap bounds, with a single error
budget for the reconstruction on the common sample. -/
theorem eventually_joint_gap_of_reconstruction
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {d R : ℕ} (P : ℕ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Θ)
    {F : ℕ → Ω → JointWindow d R → ℝ}
    {G : ℕ → Ω → C(JointWindow d R, ℝ)} {X : Θ → C(JointWindow d R, ℝ)}
    (hG : ∀ n, Measurable (G n)) (hX : Measurable X)
    (hw : Tendsto (fun n => (P n).map (hG n).aemeasurable) atTop
      (𝓝 (Q.map hX.aemeasurable)))
    (hb : ∀ n w (j : Fin d), BddBelow (range (fun s => F n w ⟨j, s⟩)))
    (tests : Set (Finset (Fin d))) {side : Fin d → Set (Window (R : ℝ))}
    (hside : ∀ j, (side j).Nonempty) {a η ε : ℝ} (hε : 0 < ε)
    (herr : ∀ᶠ n in atTop, (P n : Measure Ω)
      {w | ∃ p, η < dist (G n w p) (F n w p)} ≤ ENNReal.ofReal (ε / 2)) :
    ∀ᶠ n in atTop,
      (Q : Measure Θ).real {w | Passes tests (fun j =>
        Beats (side j) (a + 2 * η) (restrictJointPath j (X w)))} - ε ≤
      (P n : Measure Ω).real {w | Passes tests (fun j =>
        a < sInf ((fun s => F n w ⟨j, s⟩) '' side j) - sInf (range (fun s => F n w ⟨j, s⟩)))} := by
  let U : Set C(JointWindow d R, ℝ) := {f | Passes tests (fun j =>
    Beats (side j) (a + 2 * η) (restrictJointPath j f))}
  have ho : IsOpen U := isOpen_joint_beats _ _ _
  let q := (Q : Measure Θ).real (X ⁻¹' U)
  by_cases hq : q ≤ ε
  · exact Eventually.of_forall fun _ => (sub_nonpos.mpr hq).trans measureReal_nonneg
  have hm (n : ℕ) : ((P n).map (hG n).aemeasurable : Measure C(JointWindow d R, ℝ)) U =
      (P n : Measure Ω) ((G n) ⁻¹' U) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hG n) ho.measurableSet]
  have hmQ : (Q.map hX.aemeasurable : Measure C(JointWindow d R, ℝ)) U =
      (Q : Measure Θ) (X ⁻¹' U) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hX ho.measurableSet]
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw ho
  simp_rw [hm, hmQ] at hlim
  have hlt : ENNReal.ofReal (q - ε / 2) < (Q : Measure Θ) (X ⁻¹' U) := by
    rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < q)).mpr (by linarith)
  filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hlim), herr] with n hn he
  let A : Set Ω := {w | Passes tests fun j =>
    a < sInf ((fun s => F n w ⟨j, s⟩) '' side j) - sInf (range (fun s => F n w ⟨j, s⟩))}
  let B : Set Ω := {w | ∃ p, η < dist (G n w p) (F n w p)}
  have hsub : G n ⁻¹' U ⊆ A ∪ B := by
    intro w hw
    by_cases hbad : w ∈ B
    · exact Or.inr hbad
    exact Or.inl ((show Passes tests _ from hw).mono fun j hj =>
      LEANG4.beats_imp_gap (hside j) (hb n w j) (beats_of_close hj fun s =>
        le_of_not_gt (fun hs => hbad ⟨⟨j, s⟩, hs⟩)))
  have hmass := (measure_mono (μ := (P n : Measure Ω)) hsub).trans (measure_union_le A B)
  have hn' := ENNReal.toReal_mono (measure_ne_top _ _) hn.le
  have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  have hm' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmass
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q - ε / 2)] at hn'
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 2)] at he'
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hm'
  change q - ε ≤ ((P n : Measure Ω) A).toReal
  linarith

#print axioms Passes.mono
#print axioms continuous_restrictJointPath
#print axioms eventually_joint_gap_of_reconstruction

end GW.LEANFULLA
