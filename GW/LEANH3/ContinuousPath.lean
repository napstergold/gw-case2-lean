import GW.LEANH3.Interpolation

/-! Measurable continuous extension of the pinned dyadic paths. -/

open Set MeasureTheory Filter
open scoped NNReal Topology BoundedContinuousFunction

namespace GW.LEANH3

open GW.LEANG5

private def good : Set DyadicNoise :=
  {ω | ∀ R : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ k : ℕ, k < R * 2 ^ n → |ω (.inr (n, k))| ≤ noiseEnvelope n}

private theorem measurable_good : MeasurableSet good := by
  unfold good
  simp only [setOf_forall, setOf_exists]
  refine MeasurableSet.iInter fun (R : ℕ) => MeasurableSet.iUnion fun (N : ℕ) =>
    MeasurableSet.iInter fun (n : ℕ) => MeasurableSet.iInter fun (_ : N ≤ n) =>
    MeasurableSet.iInter fun (k : ℕ) => MeasurableSet.iInter fun (_ : k < R * 2 ^ n) => ?_
  have hm : Measurable (fun ω : DyadicNoise => ω (.inr (n, k))) :=
    measurable_pi_apply _
  exact hm.abs (measurableSet_Iic (a := noiseEnvelope n))

private theorem ae_good : ∀ᵐ ω ∂dyadicNoiseMeasure, ω ∈ good := by
  filter_upwards [ae_eventually_noiseEnvelope] with ω hω
  exact fun R => eventually_atTop.mp (hω R)

private theorem polygon_agree_of_le (R S n : ℕ) (hRS : R ≤ S)
    (ω : DyadicNoise) (t : ℝ) (ht : t ≤ R) :
    polygon R n ω t = polygon S n ω t := by
  apply Finset.sum_subset (Finset.range_mono (Nat.mul_le_mul_right _ hRS))
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  have h : (2 : ℝ) ^ n * t ≤ k := by
    have h₁ : (R : ℝ) * 2 ^ n ≤ k := by exact_mod_cast hk
    rw [mul_comm] at h₁
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans h₁
  unfold ramp
  rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h)), zero_mul]

private theorem polygon_agree (R S n : ℕ) (ω : DyadicNoise) (t : ℝ) (hR : t ≤ R) (hS : t ≤ S) :
    polygon R n ω t = polygon S n ω t := by
  rcases le_total R S with h | h
  · exact polygon_agree_of_le R S n h ω t hR
  · exact (polygon_agree_of_le S R n h ω t hS).symm

private theorem good_uniform (ω : DyadicNoise) (hω : ω ∈ good) (R : ℕ) :
    ∃ f : ℝ →ᵇ ℝ, TendstoUniformly (fun n => polygon R n ω) f atTop := by
  obtain ⟨f, hf⟩ := polygon_converges R ω (eventually_atTop.mpr (hω R))
  exact ⟨f, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf⟩

private noncomputable def bound (t : ℝ≥0) : ℕ := Nat.ceil (t : ℝ) + 1

private theorem lt_bound (t : ℝ≥0) : (t : ℝ) < (bound t : ℝ) := by
  unfold bound
  push_cast
  linarith [Nat.le_ceil (t : ℝ)]

/-- The half-line extension. The zero path is used on the exceptional event. -/
noncomputable def continuousDyadic (t : ℝ≥0) (ω : DyadicNoise) : ℝ := by
  classical
  exact if ω ∈ good then limUnder atTop (fun n => polygon (bound t) n ω t) else 0

private theorem tendsto_continuousDyadic {ω : DyadicNoise} (hω : ω ∈ good)
    (R : ℕ) (t : ℝ≥0) (ht : (t : ℝ) ≤ R) :
    Tendsto (fun n => polygon R n ω t) atTop (𝓝 (continuousDyadic t ω)) := by
  obtain ⟨f, hf⟩ := good_uniform ω hω R
  have hR := hf.tendsto_at (x := (t : ℝ))
  have hb : Tendsto (fun n => polygon (bound t) n ω t) atTop (𝓝 (f t)) := by
    convert hR using 1
    funext n
    exact polygon_agree _ _ _ _ _ (lt_bound t).le ht
  simpa only [continuousDyadic, if_pos hω, hb.limUnder_eq] using hR

theorem measurable_continuousDyadic (t : ℝ≥0) : Measurable (continuousDyadic t) := by
  classical
  refine measurable_of_tendsto_metrizable
    (f := fun n ω => if ω ∈ good then polygon (bound t) n ω t else 0) ?_ ?_
  · intro n
    exact (measurable_polygon _ _ _).piecewise measurable_good measurable_const
  · apply tendsto_pi_nhds.mpr
    intro ω
    by_cases hω : ω ∈ good
    · simpa only [if_pos hω] using tendsto_continuousDyadic hω _ t (lt_bound t).le
    · simpa only [continuousDyadic, if_neg hω] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

theorem continuous_continuousDyadic (ω : DyadicNoise) :
    Continuous (fun t => continuousDyadic t ω) := by
  classical
  by_cases hω : ω ∈ good
  · apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨f, hf⟩ := good_uniform ω hω (bound t)
    apply (f.continuous.comp NNReal.continuous_coe).continuousAt.congr
    filter_upwards [IsOpen.mem_nhds (isOpen_lt NNReal.continuous_coe continuous_const)
      (lt_bound t)] with s hs
    exact tendsto_nhds_unique (hf.tendsto_at (x := (s : ℝ)))
      (tendsto_continuousDyadic hω _ s (le_of_lt hs))
  · simpa only [continuousDyadic, if_neg hω] using
      (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))

private theorem scaled_vertex (p k j : ℕ) (ω : DyadicNoise) :
    dyadicValue (p + j) (k * 2 ^ j) ω = dyadicValue p k ω := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (k * 2 ^ j) 2, ← Nat.add_assoc,
      dyadicValue_refine, ih]

/-- The continuous extension agrees almost surely with every original dyadic evaluation. -/
theorem ae_continuousDyadic_at_vertex :
    ∀ᵐ ω ∂dyadicNoiseMeasure, ∀ p k : ℕ,
      continuousDyadic ((k : ℝ≥0) / 2 ^ p) ω = dyadicValue p k ω := by
  filter_upwards [ae_good] with ω hω p k
  let t : ℝ≥0 := (k : ℝ≥0) / 2 ^ p
  let R := bound t
  have hR := tendsto_continuousDyadic hω R t (lt_bound t).le
  have he : ∀ᶠ n : ℕ in atTop, polygon R n ω t = dyadicValue p k ω := by
    refine eventually_atTop.mpr ⟨p, ?_⟩
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have ht : (t : ℝ) = (↑(k * 2 ^ j) : ℝ) / 2 ^ (p + j) := by
      push_cast [t, pow_add]
      field_simp
      ring
    have hle : k * 2 ^ j ≤ R * 2 ^ (p + j) := by
      have h := (lt_bound t).le
      rw [ht, div_le_iff₀ (by positivity)] at h
      exact_mod_cast h
    rw [ht, polygon_at_vertex R _ _ hle, scaled_vertex]
  exact tendsto_nhds_unique hR (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))

theorem continuousDyadic_zero (ω : DyadicNoise) : continuousDyadic 0 ω = 0 := by
  classical
  by_cases hω : ω ∈ good
  · have h := tendsto_continuousDyadic hω 0 0 (by simp)
    have he (n : ℕ) : polygon 0 n ω 0 = 0 := by simp [polygon]
    simp only [NNReal.coe_zero, he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · simp [continuousDyadic, hω]

#print axioms measurable_continuousDyadic
#print axioms continuous_continuousDyadic
#print axioms ae_continuousDyadic_at_vertex
#print axioms continuousDyadic_zero

end GW.LEANH3
