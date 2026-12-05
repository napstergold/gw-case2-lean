import GW.LEANFCLT2.Transfer
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Finite-mesh reconstruction for possibly discontinuous scores. Only the
finitely many sampled coordinates are involved in the measurability proof. -/

open Filter Set MeasureTheory Metric
open scoped ENNReal Topology

namespace GW.LEANFCLT3

variable {T : Type} [MetricSpace T] [CompactSpace T]

private theorem exists_mesh_reconstruction {δ : ℝ} (hδ : 0 < δ) :
    ∃ (I : Type) (_ : Fintype I) (t : I → T) (rebuild : (I → ℝ) → C(T, ℝ)),
      Continuous rebuild ∧
      ∀ (f : T → ℝ) {a : ℝ}, 0 ≤ a →
        (∀ s u, dist s u < δ → dist (f s) (f u) ≤ a) →
        ∀ x, dist (rebuild (fun i ↦ f (t i)) x) (f x) ≤ a := by
  classical
  obtain ⟨S, -, hS, hcover⟩ := isCompact_univ.finite_cover_balls hδ (s := (univ : Set T))
  letI : Fintype S := hS.fintype
  let w (i : S) (x : T) : ℝ := max 0 (δ - dist x i)
  have hw i : Continuous (w i) := continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  let total (x : T) : ℝ := ∑ i, w i x
  have htotal : Continuous total := continuous_finset_sum _ fun i _ ↦ hw i
  have hpos x : 0 < total x := by
    have hx := hcover (mem_univ x)
    simp only [mem_iUnion, mem_ball] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have hypos : 0 < w ⟨y, hy⟩ x := lt_max_of_lt_right (sub_pos.mpr hxy)
    exact hypos.trans_le (Finset.single_le_sum (f := fun i : S ↦ w i x)
      (fun i _ ↦ le_max_left 0 _) (Finset.mem_univ (⟨y, hy⟩ : S)))
  let W (i : S) : C(T, ℝ) := ⟨fun x ↦ w i x / total x, (hw i).div htotal fun x ↦ (hpos x).ne'⟩
  let rebuild (z : S → ℝ) : C(T, ℝ) := ∑ i, z i • W i
  refine ⟨S, inferInstance, Subtype.val, rebuild, ?_, ?_⟩
  · exact continuous_finset_sum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  · intro f a ha hf x
    rw [dist_eq_norm]
    have hsum : ∑ i, W i x = 1 := by
      change ∑ i, w i x / total x = 1
      rw [← Finset.sum_div, show (∑ i, w i x) = total x from rfl, div_self (hpos x).ne']
    have hw0 i : 0 ≤ W i x := div_nonneg (le_max_left _ _) (hpos x).le
    have hreduce : (rebuild fun i ↦ f i) x - f x =
        ∑ i, W i x * (f i - f x) := by
      simp only [rebuild, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    change ‖(rebuild fun i ↦ f i) x - f x‖ ≤ a
    rw [hreduce]
    calc
      _ ≤ ∑ i, ‖W i x * (f i - f x)‖ := norm_sum_le _ _
      _ ≤ ∑ i, W i x * a := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Real.norm_of_nonneg (hw0 i)]
        by_cases hi : dist x i < δ
        · apply mul_le_mul_of_nonneg_left _ (hw0 i)
          rw [← dist_eq_norm, dist_comm]
          exact hf x i hi
        · have hz : W i x = 0 := by
            change max 0 (δ - dist x i) / total x = 0
            rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hi)), zero_div]
          simp [hz]
      _ = a := by rw [← Finset.sum_mul, hsum, one_mul]

theorem continuous_windowEval (t : T) : Continuous (fun f : C(T, ℝ) ↦ f t) := by
  apply (show LipschitzWith 1 (fun f : C(T, ℝ) ↦ f t) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    ContinuousMap.norm_coe_le_norm (f - g) t

/-- An outer-measure oscillation event, defined directly on the scores. -/
def oscFailure {Ω : Type*} (F : Ω → T → ℝ) (r a : ℝ) : Set Ω :=
  {ω | ¬ ∀ s t, dist s t < r → dist (F ω s) (F ω t) ≤ a}

private theorem target_osc {Θ : Type*} [MeasurableSpace Θ] (Q : ProbabilityMeasure Θ)
    [MeasurableSpace C(T, ℝ)] [BorelSpace C(T, ℝ)]
    {X : Θ → C(T, ℝ)} (hX : Measurable X) {a : ℝ} (ha : 0 < a)
    {e : ℝ≥0∞} (he : 0 < e) :
    ∃ r > 0, (Q : Measure Θ) (oscFailure (fun ω t ↦ X ω t) r a) ≤ e := by
  let A (n : ℕ) := oscFailure (fun ω t ↦ X ω t) (1 / ((n : ℝ) + 1)) a
  have hmeas (n : ℕ) : MeasurableSet (A n) := by
    let G : Set C(T, ℝ) :=
      ⋂ s : T, ⋂ t : T, ⋂ (_ : dist s t < 1 / ((n : ℝ) + 1)),
        {f | dist (f s) (f t) ≤ a}
    have hG : IsClosed G := isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
      isClosed_iInter fun _ ↦ isClosed_le
        ((continuous_windowEval s).dist (continuous_windowEval t)) continuous_const
    have hEq : A n = X ⁻¹' Gᶜ := by ext; simp [A, G, oscFailure]
    rw [hEq]
    exact hG.measurableSet.compl.preimage hX
  have hanti : Antitone A := by
    intro i j hij ω hω hgood
    exact hω (fun s t hst ↦ hgood s t (hst.trans_le (by gcongr)))
  have hempty : (⋂ n, A n) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro ω hω
    obtain ⟨r, hr, hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (X ω).continuous) a ha
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    exact (mem_iInter.mp hω n) (fun s t hst ↦ (hu (hst.trans hn)).le)
  have hlim := tendsto_measure_iInter_atTop (μ := (Q : Measure Θ))
    (fun n ↦ (hmeas n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const he).exists
  exact ⟨_, by positivity, hn⟩

/-- Reconstruct continuous random paths with uniformly small errors in outer
probability. Their laws converge to the continuous target from trace convergence
and oscillation control for the original, potentially discontinuous, scores. -/
theorem exists_reconstruction_tendsto {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] [MeasurableSpace C(T, ℝ)] [BorelSpace C(T, ℝ)]
    [TopologicalSpace.SeparableSpace C(T, ℝ)]
    (P : ℕ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Θ)
    (F : ℕ → Ω → T → ℝ) (X : Θ → C(T, ℝ))
    (hF : ∀ n t, Measurable (fun ω ↦ F n ω t)) (hX : Measurable X)
    (hfd : ∀ {I : Type} [Fintype I] (t : I → T),
      Tendsto (fun n ↦ (P n).map (measurable_pi_lambda _
        (fun i ↦ hF n (t i))).aemeasurable) atTop
        (𝓝 (Q.map (measurable_pi_lambda _
          (fun i ↦ (continuous_windowEval (t i)).measurable.comp hX)).aemeasurable)))
    (hOsc : ∀ a > 0, ∀ e : ℝ≥0∞, 0 < e → ∃ r > 0,
      ∀ᶠ n in atTop, (P n : Measure Ω) (oscFailure (F n) r a) ≤ e) :
    ∃ (G : ℕ → Ω → C(T, ℝ)) (hG : ∀ n, Measurable (G n)),
      Tendsto (fun n ↦ (P n).map (hG n).aemeasurable) atTop (𝓝 (Q.map hX.aemeasurable)) ∧
      ∀ a > 0, ∀ e : ℝ≥0∞, 0 < e → ∀ᶠ n in atTop,
        (P n : Measure Ω) {ω | ∃ t, a < dist (G n ω t) (F n ω t)} ≤ e := by
  classical
  choose I inst t build hbuild herror using
    fun n : ℕ ↦ exists_mesh_reconstruction (T := T)
      (δ := 1 / ((n : ℝ) + 1)) (by positivity)
  letI : ∀ n, Fintype (I n) := inst
  let G (n : ℕ) (ω : Ω) : C(T, ℝ) := build n (fun i ↦ F n ω (t n i))
  have hG n : Measurable (G n) :=
    (hbuild n).measurable.comp (measurable_pi_lambda _ fun i ↦ hF n (t n i))
  have herr : ∀ a > 0, ∀ e : ℝ≥0∞, 0 < e → ∀ᶠ n in atTop,
      (P n : Measure Ω) {ω | ∃ s, a < dist (G n ω s) (F n ω s)} ≤ e := by
    intro a ha e he
    obtain ⟨r, hr, hosc⟩ := hOsc a ha e he
    have hsmall := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)
    filter_upwards [hosc, hsmall] with n hn hrs
    refine (measure_mono ?_).trans hn
    rintro ω ⟨s, hs⟩ hgood
    exact (not_lt_of_ge (herror n (F n ω) ha.le
      (fun u v huv ↦ hgood u v (huv.trans hrs)) s)) hs
  refine ⟨G, hG, ?_, herr⟩
  apply GW.LEANFCLT2.tendsto_law_of_approximating_laws
  intro ε hε
  let a := ε / 2
  let e := ENNReal.ofReal a
  have ha : 0 < a := by dsimp [a]; positivity
  have he : 0 < e := ENNReal.ofReal_pos.mpr ha
  obtain ⟨r, hr, hosc⟩ := hOsc a ha e he
  obtain ⟨r', hr', htarget⟩ := target_osc Q hX ha he
  obtain ⟨J, _, u, B, hB, hBerr⟩ := exists_mesh_reconstruction (T := T) (lt_min hr hr')
  let F' (n : ℕ) (ω : Ω) : C(T, ℝ) := B (fun i ↦ F n ω (u i))
  let X' (ω : Θ) : C(T, ℝ) := B (fun i ↦ X ω (u i))
  have hmF n : Measurable (F' n) :=
    hB.measurable.comp (measurable_pi_lambda _ fun i ↦ hF n (u i))
  have hmX : Measurable X' := hB.measurable.comp (measurable_pi_lambda _
    fun i ↦ (continuous_windowEval (u i)).measurable.comp hX)
  refine ⟨fun n ↦ (P n).map (hmF n).aemeasurable, Q.map hmX.aemeasurable, ?_, ?_, ?_⟩
  · convert ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hfd u) hB using 2 <;>
      apply Subtype.ext <;>
      simp [ProbabilityMeasure.toMeasure_map, Measure.map_map, hB.measurable,
        measurable_pi_lambda, hF, F', X', (continuous_windowEval _).measurable.comp hX,
        Function.comp_def]
    have hm : Measurable (fun c i ↦ X c (u i)) := measurable_pi_lambda _
      fun i ↦ (continuous_windowEval (u i)).measurable.comp hX
    rw [Measure.map_map hB.measurable hm]
    rfl
  · filter_upwards [hosc, herr a ha e he] with n hn hg
    simp only [ProbabilityMeasure.toMeasure_map]
    apply GW.LEANFCLT2.levyProkhorovDist_le_of_coupling (hG n) (hmF n) hε.le
    refine (measure_mono (t := {ω | ∃ s, a < dist (G n ω s) (F n ω s)} ∪
      oscFailure (F n) r a) ?_).trans
      ((measure_union_le _ _).trans ((add_le_add hg hn).trans ?_))
    · intro ω hω
      change ε < dist (G n ω) (F' n ω) at hω
      by_cases hbad : (∃ s, a < dist (G n ω s) (F n ω s)) ∨
          ω ∈ oscFailure (F n) r a
      · exact hbad
      exfalso
      have hbad' := not_or.mp hbad
      apply (not_lt_of_ge ?_) hω
      rw [dist_eq_norm]
      apply (ContinuousMap.norm_le _ hε.le).mpr
      intro s
      change ‖G n ω s - F' n ω s‖ ≤ ε
      rw [← dist_eq_norm]
      have h₁ : dist (G n ω s) (F n ω s) ≤ a :=
        le_of_not_gt (fun hs ↦ hbad'.1 ⟨s, hs⟩)
      have h₂ : dist (F' n ω s) (F n ω s) ≤ a :=
        hBerr (F n ω) ha.le (fun v w hvw ↦
          not_not.mp hbad'.2 v w (hvw.trans_le (min_le_left _ _))) s
      calc
        _ ≤ dist (G n ω s) (F n ω s) + dist (F' n ω s) (F n ω s) := dist_triangle_right _ _ _
        _ ≤ ε := by dsimp [a] at *; linarith
    · dsimp [e, a]
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε / 2) (by positivity), add_halves]
  · simp only [ProbabilityMeasure.toMeasure_map]
    apply GW.LEANFCLT2.levyProkhorovDist_le_of_coupling hmX hX hε.le
    refine (measure_mono ?_).trans
      (htarget.trans (ENNReal.ofReal_le_ofReal (by dsimp [a]; linarith)))
    intro ω hω hgood
    change ε < dist (X' ω) (X ω) at hω
    apply (not_lt_of_ge ?_) hω
    rw [dist_eq_norm]
    apply (ContinuousMap.norm_le _ hε.le).mpr
    intro s
    change ‖X' ω s - X ω s‖ ≤ ε
    rw [← dist_eq_norm]
    exact (hBerr (X ω) ha.le (fun v w hvw ↦ hgood v w (hvw.trans_le
      (min_le_right _ _))) s).trans (by dsimp [a]; linarith)

#print axioms continuous_windowEval
#print axioms exists_reconstruction_tendsto

end GW.LEANFCLT3
