import GW.LEANFULLA.JointCDFBounds
import GW.LEANFULLA.JointGrid

/-! The ordinary mixed-schedule likelihood fiber has the Chernoff rectangle limits. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

abbrev ChernoffProduct (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => LEANINT3.chernoffLaw.toMeasure

/-- The fixed-window product of sign probabilities tends to the joint
Chernoff probability of the corresponding lower rectangle. -/
theorem tendsto_joint_window_sign {d : ℕ} {y z : Fin d → ℝ} {J : ℝ × ℝ → ℝ}
    (hJ : ∀ j, 0 < J (y j,y j)) :
    Tendsto (fun R : ℕ => jointPositiveWindowProbability R
      (fun j => Real.sqrt (2*J (y j,y j)/3)) z) atTop
      (𝓝 ((ChernoffProduct d).real {u | ∀ j, mixedFactor J (y j) * u j ≤ z j})) := by
  classical
  let A (j : Fin d) := {u | mixedFactor J (y j) * u ≤ z j}
  have hA : {u : Fin d → ℝ | ∀ j, mixedFactor J (y j) * u j ≤ z j} = univ.pi A := by
    ext u
    simp only [mem_setOf_eq, Set.mem_pi, mem_univ, true_implies, A]
  rw [hA, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  apply tendsto_finset_prod
  intro j _
  have hm : Measurable (fun u : ℝ => mixedFactor J (y j) * u) := measurable_const.mul measurable_id
  have hmap : (LEANINT3.chernoffLaw.toMeasure.map (fun u => mixedFactor J (y j) * u)).real (Iic (z j)) =
      (LEANINT3.chernoffLaw.toMeasure (A j)).toReal := by
    rw [Measure.real, Measure.map_apply hm measurableSet_Iic]
    rfl
  simpa only [hmap] using tendsto_mixed_window_sign (hJ j) (z j)

set_option maxHeartbeats 600000 in
/-- Both rectangle probabilities converge for the ordinary mixed
likelihood, even when different maximizing CDFs are used at different sample sizes. -/
theorem tendsto_mixed_joint_rectangles {a b : ℝ} {d : ℕ} {t z : Fin d → ℝ}
    (ht : ∀ j, t j ∈ Ioo a b) (htinj : Function.Injective t)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f s₀ s₁ : ℝ → ℝ}
    (hν : SmoothEventLaw a b ν f) {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {J : ℝ × ℝ → ℝ} (hd : SmoothMixedDesign η (cdf ν) s₀ s₁ J)
    (hJ : ∀ j, 0 < J (cdf ν (t j), cdf ν (t j))) :
    let y := fun j => cdf ν (t j)
    let p := ChernoffProduct d {u | ∀ j, mixedFactor J (y j) * u j ≤ z j}
    let P := sampleLaw η ν
    let v := fun n (F : ℝ → ℝ) j => scale n * (F (t j) - y j)
    Tendsto (fun n => P n {w | ∀ F ∈ maximizingFits likelihood w, ∀ j, v n F j ≤ z j}) atTop (𝓝 p) ∧
    Tendsto (fun n => P n {w | ∃ F ∈ maximizingFits likelihood w, ∀ j, v n F j ≤ z j}) atTop (𝓝 p) := by
  intro y p P v
  obtain ⟨s, -⟩ := nonempty_of_measure_ne_zero (μ := η) (s := univ) (by simp)
  have hab := (s.2.property.2 0).1.trans (s.2.property.2 0).2
  letI (n : ℕ) : IsProbabilityMeasure (P n) := by dsimp [P]; infer_instance
  let A (n : ℕ) := {w : Sample a b n | ∀ F ∈ maximizingFits likelihood w, ∀ j, v n F j ≤ z j}
  let S (n : ℕ) := {w : Sample a b n | ∃ F ∈ maximizingFits likelihood w, ∀ j, v n F j ≤ z j}
  have hAS (n : ℕ) : (P n).real (A n) ≤ (P n).real (S n) := by
    refine measureReal_mono (fun w hw => ?_) (measure_ne_top _ _)
    obtain ⟨F,hF⟩ := maximizingFits_nonempty hab w
    exact ⟨F,hF,hw F hF⟩
  let window (R : ℕ) := jointPositiveWindowProbability R (fun j => Real.sqrt (2*J (y j,y j)/3)) z
  have hw : Tendsto window atTop (𝓝 p.toReal) := tendsto_joint_window_sign hJ
  have hnear {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
      p.toReal - ε < (P n).real (A n) ∧ (P n).real (S n) < p.toReal + ε := by
    have hw' := Metric.tendsto_atTop.mp hw (ε / 2) (half_pos hε)
    obtain ⟨R₀, hR₀⟩ := hw'
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
      (eventual_mixed_joint_cdf_bounds (z := z) ht htinj hν hd hJ (half_pos hε))
    let R := max R₀ R₁
    have hclose : |window R - p.toReal| < ε / 2 := by
      simpa only [Real.dist_eq] using hR₀ R (le_max_left _ _)
    filter_upwards [hR₁ R (le_max_right _ _), eventually_ge_atTop (2 : ℕ)] with n hb hn
    have hn' (u : ℝ → ℝ) (j : Fin d) :
        v n u j ≤ z j ↔ u (t j) ≤ y j + LEANI1.scale n * z j :=
      LEANBP.normalized_le_iff hn (u (t j)) (y j) (z j)
    have hnorm : window R - ε / 2 ≤ (P n).real (A n) ∧
        (P n).real (S n) ≤ window R + ε / 2 := by
      simpa only [A,S,hn'] using hb
    exact ⟨by linarith [hnorm.1,(abs_lt.mp hclose).1],
      by linarith [hnorm.2,(abs_lt.mp hclose).2]⟩
  have hreal : Tendsto (fun n => (P n).real (A n)) atTop (𝓝 p.toReal) ∧
      Tendsto (fun n => (P n).real (S n)) atTop (𝓝 p.toReal) := by
    rw [Metric.tendsto_atTop, Metric.tendsto_atTop]
    constructor
    · intro ε hε
      rw [← eventually_atTop]
      filter_upwards [hnear hε] with n h
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [h.1], by linarith [(hAS n).trans_lt h.2]⟩
    · intro ε hε
      rw [← eventually_atTop]
      filter_upwards [hnear hε] with n h
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [h.1.trans_le (hAS n)], by linarith [h.2]⟩
  have hp : p ≠ ⊤ := measure_ne_top _ _
  have hr (n : ℕ) (U : Set (Sample a b n)) : ENNReal.ofReal ((P n).real U) = P n U :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  exact ⟨by simpa only [Function.comp_def, hr, ENNReal.ofReal_toReal hp]
    using (ENNReal.continuous_ofReal.tendsto p.toReal).comp hreal.1,
    by simpa only [Function.comp_def, hr, ENNReal.ofReal_toReal hp]
      using (ENNReal.continuous_ofReal.tendsto p.toReal).comp hreal.2⟩

#print axioms tendsto_joint_window_sign
#print axioms tendsto_mixed_joint_rectangles

end GW.LEANFULLA
