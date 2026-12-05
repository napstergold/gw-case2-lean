import GW.LEANFCLT.Modulus
import GW.LEANFCLT3.Reconstruction

/-! Transfer of the prefix fourth-moment budget to the oscillation hypothesis
used by the reconstruction. The means can be restored by uniform convergence. -/

open Filter Set MeasureTheory Metric
open scoped ENNReal Topology

namespace GW.LEANFCLT3

theorem measure_oscFailure_le_of_prefix_fourth
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} {grid : ℕ → ℝ} (hgrid : Monotone grid) {W : Set ℝ}
    (hcover : ∀ s ∈ W, ∃ i : Fin m, s ∈ Icc (grid i) (grid (i.val + 1)))
    {r : ℝ} (hstep : ∀ k : Fin m, k.val + 1 < m → r ≤ grid (k.val + 1) - grid k)
    {F : Ω → ℝ → ℝ} {V : Fin m → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    (hprefix : ∀ i : Fin m, ∀ ω, ∀ x ∈ Icc (grid i) (grid (i.val + 1)),
      |F ω x - F ω (grid i)| ≤ V i ω)
    (budget : Fin m → ℝ≥0∞)
    (hmoment : ∀ i, (∫⁻ ω, ENNReal.ofReal (V i ω ^ 4) ∂P) ≤ budget i)
    {a : ℝ} (ha : 0 < a) :
    P (oscFailure (fun ω (s : W) ↦ F ω s) r a) ≤
      ∑ i, budget i / ENNReal.ofReal ((a / 3) ^ 4) := by
  refine (measure_mono ?_).trans (GW.LEANFCLT.measure_window_oscillation_le P hgrid
    hcover hstep hV hprefix budget hmoment (u := a / 3) (by positivity))
  intro ω hω
  change ¬ ∀ s t : W, dist s t < r → dist (F ω s) (F ω t) ≤ a at hω
  push_neg at hω
  obtain ⟨s, t, hst, hlarge⟩ := hω
  refine ⟨t, t.2, s, s.2, ?_, ?_⟩
  · simpa only [Subtype.dist_eq, Real.dist_eq] using hst
  · simpa only [show 3 * (a / 3) = a by ring, Real.dist_eq] using hlarge

/-- The mesh estimate in the oracle proof has order r + ζₙ². Its two
limits give the outer oscillation hypothesis for continuous reconstruction. -/
theorem osc_control_of_vanishing_mesh_bound {Ω : Type*} {T : Type}
    [MeasurableSpace Ω] [MetricSpace T] (P : ℕ → ProbabilityMeasure Ω)
    (F : ℕ → Ω → T → ℝ) {ζ : ℕ → ℝ} (hζ : Tendsto ζ atTop (𝓝 0))
    (hbound : ∀ a > 0, ∃ C ≥ (0 : ℝ), ∀ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ n in atTop,
      (P n : Measure Ω) (oscFailure (F n) r a) ≤ ENNReal.ofReal (C * (r + ζ n ^ 2))) :
    ∀ a > 0, ∀ e : ℝ≥0∞, 0 < e → ∃ r > 0, ∀ᶠ n in atTop,
      (P n : Measure Ω) (oscFailure (F n) r a) ≤ e := by
  intro a ha e he
  obtain ⟨C, hC, hCbound⟩ := hbound a ha
  obtain ⟨b, hb, hbe⟩ := exists_between he
  have hb₀ : 0 < b.toReal := ENNReal.toReal_pos hb.ne' (ne_top_of_lt hbe)
  let r := min 1 (b.toReal / (2 * (C + 1)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hCr : C * r ≤ b.toReal / 2 := by
    calc
      C * r ≤ C * (b.toReal / (2 * (C + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hC
      _ ≤ b.toReal / 2 := by
        have hden : 0 < 2 * (C + 1) := by positivity
        rw [← mul_div_assoc, div_le_iff₀ hden]
        nlinarith
  have hζ' : Tendsto (fun n ↦ C * ζ n ^ 2) atTop (𝓝 0) := by
    simpa using (hζ.pow 2).const_mul C
  refine ⟨r, hr, ?_⟩
  filter_upwards [hCbound r ⟨hr, min_le_left _ _⟩,
    hζ'.eventually_le_const (show 0 < b.toReal / 2 by positivity)] with n hn hz
  refine hn.trans ?_
  calc
    _ ≤ ENNReal.ofReal b.toReal := ENNReal.ofReal_le_ofReal (by linarith [mul_add C r (ζ n ^ 2)])
    _ = b := ENNReal.ofReal_toReal (ne_top_of_lt hbe)
    _ ≤ e := hbe.le

/-- Restoring a uniformly convergent deterministic drift preserves the outer
oscillation criterion. The centered scores themselves need no path law. -/
theorem osc_control_add_drift {Ω : Type*} {T : Type} [MeasurableSpace Ω] [MetricSpace T]
    [CompactSpace T] (P : ℕ → ProbabilityMeasure Ω) (F : ℕ → Ω → T → ℝ)
    (d : ℕ → T → ℝ) (D : C(T, ℝ))
    (hD : ∀ a > 0, ∀ᶠ n in atTop, ∀ t, dist (d n t) (D t) ≤ a)
    (hF : ∀ a > 0, ∀ e : ℝ≥0∞, 0 < e → ∃ r > 0, ∀ᶠ n in atTop,
      (P n : Measure Ω) (oscFailure (F n) r a) ≤ e) :
    ∀ a > 0, ∀ e : ℝ≥0∞, 0 < e → ∃ r > 0, ∀ᶠ n in atTop,
      (P n : Measure Ω) (oscFailure (fun ω (t : T) ↦ F n ω t + d n t) r a) ≤ e := by
  intro a ha e he
  have ha' : 0 < a / 4 := by positivity
  obtain ⟨r, hr, hosc⟩ := hF (a / 4) ha' e he
  obtain ⟨r', hr', hunif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous D.continuous) (a / 4) ha'
  refine ⟨min r r', lt_min hr hr', ?_⟩
  filter_upwards [hosc, hD (a / 4) ha'] with n hn hd
  refine (measure_mono ?_).trans hn
  intro ω hbad hgood
  apply hbad
  intro s t hst
  have hs := hd s
  have ht := hd t
  have hDt := hunif (hst.trans_le (min_le_right _ _))
  have hFt := hgood s t (hst.trans_le (min_le_left _ _))
  have hsum := dist_triangle (d n s) (D s) (d n t)
  have hd' := dist_triangle (D s) (D t) (d n t)
  have hds : dist (d n s) (d n t) ≤ 3 * (a / 4) := by
    rw [dist_comm (D t) (d n t)] at hd'
    linarith
  calc
    dist (F n ω s + d n s) (F n ω t + d n t) ≤
        dist (F n ω s) (F n ω t) + dist (d n s) (d n t) := dist_add_add_le _ _ _ _
    _ ≤ a := by linarith

#print axioms measure_oscFailure_le_of_prefix_fourth
#print axioms osc_control_add_drift
#print axioms osc_control_of_vanishing_mesh_bound

end GW.LEANFCLT3
