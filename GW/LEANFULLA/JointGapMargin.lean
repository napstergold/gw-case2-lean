import GW.LEANFULLA.JointGapTransfer

/-! Shrinking a common cut margin around finitely many strict minima. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANG4 (Beats Window)

private def gapMargin (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem gapMargin_pos (k : ℕ) : 0 < gapMargin k := by
  unfold gapMargin
  positivity

private theorem gapMargin_antitone : Antitone gapMargin := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (by exact_mod_cast hij) 1)

private theorem tendsto_gapMargin : Tendsto gapMargin atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem eventually_beats_near_strict_min {R : ℕ}
    (c : Window (R : ℝ) → ℝ) (hc : Continuous c) (hside : ∃ s, c s ≤ 0)
    (f : C(Window (R : ℝ), ℝ)) (u : Window (R : ℝ)) (hu : 0 < c u)
    (hmin : ∀ s ≠ u, f u < f s) :
    ∀ᶠ k in atTop, Beats {s | c s ≤ gapMargin k} (4 * gapMargin k) f := by
  let S := {s | c s ≤ c u / 2}
  have hS : IsCompact S := (isClosed_le hc continuous_const).isCompact
  obtain ⟨s, hs⟩ := hside
  have hne : S.Nonempty := ⟨s, hs.trans (half_pos hu).le⟩
  obtain ⟨v, hv, hvmin⟩ := hS.exists_isMinOn hne f.continuous.continuousOn
  have hvu : v ≠ u := by
    intro he
    have hv' : c v ≤ c u / 2 := hv
    rw [he] at hv'
    linarith
  have hgap := sub_pos.mpr (hmin v hvu)
  filter_upwards [tendsto_gapMargin.eventually_lt_const (half_pos hu),
    tendsto_gapMargin.eventually_lt_const (show 0 < (f v - f u) / 4 by positivity)] with k hk hm
  refine ⟨u, f v - f u, by linarith, fun t ht => ?_⟩
  have hvt : f v ≤ f t := hvmin (show c t ≤ c u / 2 from ht.trans hk.le)
  linarith

/-- Intersections and unions of strict pointwise sign tests are approached
from below by tests with a common positive cut and score margin. -/
theorem eventually_joint_beats_margin {Θ : Type*} [MeasurableSpace Θ]
    {d R : ℕ} (Q : ProbabilityMeasure Θ) (X : Θ → C(JointWindow d R, ℝ))
    (Y : Θ → Fin d → Window (R : ℝ)) (c : Fin d → Window (R : ℝ) → ℝ)
    (hc : ∀ j, Continuous (c j)) (hside : ∀ j, ∃ s, c j s ≤ 0)
    (hmin : ∀ᵐ w ∂(Q : Measure Θ), ∀ j s, s ≠ Y w j →
      restrictJointPath j (X w) (Y w j) < restrictJointPath j (X w) s)
    (tests : Set (Finset (Fin d))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      (Q : Measure Θ).real {w | Passes tests (fun j => 0 < c j (Y w j))} - ε ≤
      (Q : Measure Θ).real {w | Passes tests (fun j =>
        Beats {s | c j s ≤ gapMargin k} (4 * gapMargin k) (restrictJointPath j (X w)))} := by
  let E (k : ℕ) : Set Θ := {w | Passes tests (fun j =>
    Beats {s | c j s ≤ gapMargin k} (4 * gapMargin k) (restrictJointPath j (X w)))}
  have hmono : Monotone E := by
    intro k l hkl w hw
    exact (show Passes tests _ from hw).mono fun j hj => by
      obtain ⟨s, m, hm, hb⟩ := hj
      have hle := gapMargin_antitone hkl
      exact ⟨s, m, by linarith, fun t ht => hb t (ht.trans hle)⟩
  have hle : (Q : Measure Θ) {w | Passes tests (fun j => 0 < c j (Y w j))} ≤
      (Q : Measure Θ) (⋃ k, E k) := by
    apply measure_mono_ae
    filter_upwards [hmin] with w hw ⟨s, hs, hsign⟩
    have he : ∀ᶠ k in atTop, ∀ j : s, Beats {u | c j u ≤ gapMargin k}
        (4 * gapMargin k) (restrictJointPath j (X w)) :=
      eventually_all.mpr fun j => eventually_beats_near_strict_min (c j) (hc j)
        (hside j) _ (Y w j) (hsign j j.property) (hw j)
    obtain ⟨k, hk⟩ := he.exists
    exact mem_iUnion.mpr ⟨k, s, hs, fun j hj => hk ⟨j, hj⟩⟩
  have ht : Tendsto (fun k => (Q : Measure Θ).real (E k)) atTop
      (𝓝 ((Q : Measure Θ).real (⋃ k, E k))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)
  exact (ht.eventually_const_lt ((sub_lt_self _ hε).trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) hle))).mono fun _ h => h.le

set_option maxHeartbeats 500000 in
/-- Joint left and right gap tests can use the same cut margin and the
same reconstruction error. -/
theorem eventually_joint_two_gaps
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {d R : ℕ} (hR : 0 < R) (P : ℕ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Θ)
    {F : ℕ → Ω → JointWindow d R → ℝ}
    {G : ℕ → Ω → C(JointWindow d R, ℝ)} {X : Θ → C(JointWindow d R, ℝ)}
    (hG : ∀ n, Measurable (G n)) (hX : Measurable X)
    (hw : Tendsto (fun n => (P n).map (hG n).aemeasurable) atTop
      (𝓝 (Q.map hX.aemeasurable)))
    (hb : ∀ n w (j : Fin d), BddBelow (range (fun s => F n w ⟨j, s⟩)))
    (herr : ∀ a > 0, ∀ e : ℝ≥0∞, 0 < e → ∀ᶠ n in atTop, (P n : Measure Ω)
      {w | ∃ p, a < dist (G n w p) (F n w p)} ≤ e)
    (Y : Θ → Fin d → Window (R : ℝ))
    (hmin : ∀ᵐ w ∂(Q : Measure Θ), ∀ j s, s ≠ Y w j →
      restrictJointPath j (X w) (Y w j) < restrictJointPath j (X w) s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ ∀ᶠ n in atTop,
      (Q : Measure Θ).real {w | ∀ j, 0 < (Y w j : ℝ)} - ε ≤
        (P n : Measure Ω).real {w | ∀ j, 2 * δ <
          sInf ((fun s => F n w ⟨j, s⟩) '' {s | (s : ℝ) ≤ δ}) -
            sInf (range (fun s => F n w ⟨j, s⟩))} ∧
      (Q : Measure Θ).real {w | ∃ j, (Y w j : ℝ) < 0} - ε ≤
        (P n : Measure Ω).real {w | ∃ j, 2 * δ <
          sInf ((fun s => F n w ⟨j, s⟩) '' {s | -(s : ℝ) ≤ δ}) -
            sInf (range (fun s => F n w ⟨j, s⟩))} := by
  classical
  have hrad : 0 < (R : ℝ) := by exact_mod_cast hR
  let origin : Window (R : ℝ) := ⟨0, ⟨by linarith, hrad.le⟩⟩
  let c₁ (_ : Fin d) (s : Window (R : ℝ)) := (s : ℝ)
  let c₂ (_ : Fin d) (s : Window (R : ℝ)) := -(s : ℝ)
  have hc₁ (j : Fin d) : Continuous (c₁ j) := continuous_subtype_val
  have hc₂ (j : Fin d) : Continuous (c₂ j) := continuous_subtype_val.neg
  have hs₁ (j : Fin d) : ∃ s, c₁ j s ≤ 0 := ⟨origin, le_rfl⟩
  have hs₂ (j : Fin d) : ∃ s, c₂ j s ≤ 0 := ⟨origin, by simp [c₂, origin]⟩
  let all : Set (Finset (Fin d)) := {Finset.univ}
  let some : Set (Finset (Fin d)) := range fun j : Fin d => ({j} : Finset (Fin d))
  have ha (p : Fin d → Prop) : Passes all p ↔ ∀ j, p j := by simp [Passes, all]
  have hs (p : Fin d → Prop) : Passes some p ↔ ∃ j, p j := by simp [Passes, some]
  have he : 0 < ε / 2 := half_pos hε
  obtain ⟨k, hkR, hk₁, hk₂⟩ := (show ∀ᶠ k in atTop, gapMargin k < R ∧ _ ∧ _ from
    (tendsto_gapMargin.eventually_lt_const hrad).and
      ((eventually_joint_beats_margin Q X Y c₁ hc₁ hs₁ hmin all he).and
        (eventually_joint_beats_margin Q X Y c₂ hc₂ hs₂ hmin some he))).exists
  let δ := gapMargin k
  have hd := gapMargin_pos k
  refine ⟨δ, hd, hkR, ?_⟩
  have hgap (c : Fin d → Window (R : ℝ) → ℝ) (hside : ∀ j, ∃ s, c j s ≤ 0)
      (tests : Set (Finset (Fin d)))
      (hbudget : (Q : Measure Θ).real {w | Passes tests (fun j => 0 < c j (Y w j))} - ε / 2 ≤
        (Q : Measure Θ).real {w | Passes tests (fun j =>
          Beats {s | c j s ≤ δ} (4 * δ) (restrictJointPath j (X w)))}) :
      ∀ᶠ n in atTop,
        (Q : Measure Θ).real {w | Passes tests (fun j => 0 < c j (Y w j))} - ε ≤
        (P n : Measure Ω).real {w | Passes tests (fun j => 2 * δ <
          sInf ((fun s => F n w ⟨j, s⟩) '' {s | c j s ≤ δ}) -
            sInf (range (fun s => F n w ⟨j, s⟩)))} := by
    have hn j : ({s | c j s ≤ δ} : Set (Window (R : ℝ))).Nonempty := by
      obtain ⟨s, hs⟩ := hside j
      exact ⟨s, hs.trans hd.le⟩
    have hv := eventually_joint_gap_of_reconstruction P Q hG hX hw hb tests hn
      (a := 2 * δ) (η := δ) he (herr δ hd _ (ENNReal.ofReal_pos.mpr (half_pos he)))
    rw [show 2 * δ + 2 * δ = 4 * δ by ring] at hv
    filter_upwards [hv] with n hv
    linarith
  filter_upwards [hgap c₁ hs₁ all hk₁, hgap c₂ hs₂ some hk₂] with n h₁ h₂
  exact ⟨by simpa only [ha, c₁] using h₁, by simpa only [hs, c₂, neg_pos] using h₂⟩

#print axioms eventually_joint_beats_margin
#print axioms eventually_joint_two_gaps

end GW.LEANFULLA
