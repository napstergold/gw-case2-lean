import GW.LEANH3.Envelope
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! Uniform convergence of the dyadic polygonal paths on compact intervals. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BigOperators

namespace GW.LEANH3

open GW.LEANG5

noncomputable def ramp (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _

private theorem ramp_le_one (x : ℝ) : ramp x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem ramp_le_zero {x : ℝ} (h : x ≤ 0) : ramp x = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

private theorem ramp_ge_one {x : ℝ} (h : 1 ≤ x) : ramp x = 1 := by
  simp [ramp, min_eq_left h]

private noncomputable def tent (x : ℝ) : ℝ := ramp (2 * x) - ramp (2 * x - 1)

private theorem tent_nonneg (x : ℝ) : 0 ≤ tent x :=
  sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl (by linarith)))

private theorem tent_le_one (x : ℝ) : tent x ≤ 1 :=
  (sub_le_self _ (ramp_nonneg _)).trans (ramp_le_one _)

private theorem tent_eq_zero {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) : tent x = 0 := by
  rcases h with h | h
  · rw [tent, ramp_le_zero (by linarith), ramp_le_zero (by linarith), sub_self]
  · rw [tent, ramp_ge_one (by linarith), ramp_ge_one (by linarith), sub_self]

private theorem ramp_split (x : ℝ) : ramp (2 * x) + ramp (2 * x - 1) = 2 * ramp x := by
  unfold ramp
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Polygonal grid interpolation on the first R units, held constant beyond that interval. -/
noncomputable def polygon (R n : ℕ) (ω : DyadicNoise) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (R * 2 ^ n), ramp (2 ^ n * t - k) * dyadicIncrement n k ω

theorem continuous_polygon (R n : ℕ) (ω : DyadicNoise) :
    Continuous (polygon R n ω) := by
  unfold polygon ramp
  fun_prop

theorem measurable_polygon (R n : ℕ) (t : ℝ) :
    Measurable (fun ω => polygon R n ω t) :=
  Finset.measurable_sum _ fun k _ => (dyadicIncrement_measurable n k).const_mul _

/-- The polygon agrees with the exact dyadic recursion at every grid vertex in its window. -/
theorem polygon_at_vertex (R n k : ℕ) (hk : k ≤ R * 2 ^ n) (ω : DyadicNoise) :
    polygon R n ω ((k : ℝ) / 2 ^ n) = dyadicValue n k ω := by
  unfold polygon dyadicValue
  rw [show (2 : ℝ) ^ n * ((k : ℝ) / 2 ^ n) = k by field_simp]
  calc
    _ = ∑ j ∈ Finset.range k, ramp ((k : ℝ) - j) * dyadicIncrement n j ω := by
      symm
      refine Finset.sum_subset (Finset.range_mono hk) ?_
      intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [ramp_le_zero (sub_nonpos.mpr (by exact_mod_cast hj)), zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have h : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      rw [ramp_ge_one (by linarith), one_mul]

private theorem sum_paired (F : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), F k =
      ∑ k ∈ Finset.range m, (F (2 * k) + F (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]

private theorem polygon_difference (R n : ℕ) (ω : DyadicNoise) (t : ℝ) :
    polygon R (n + 1) ω t - polygon R n ω t =
      ∑ k ∈ Finset.range (R * 2 ^ n),
        tent (2 ^ n * t - k) * (ω (.inr (n, k)) / 2) := by
  unfold polygon
  rw [show R * 2 ^ (n + 1) = 2 * (R * 2 ^ n) by rw [pow_succ]; ring, sum_paired,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have ha : (2 * k) / 2 = k := by omega
  have hb : (2 * k + 1) / 2 = k := by omega
  have hc : (2 * k) % 2 = 0 := by omega
  have hd : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [dyadicIncrement, ha, hb, hc, hd, if_true, if_false, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, pow_succ]
  let x := (2 : ℝ) ^ n * t - k
  rw [show (2 : ℝ) ^ n * 2 * t - 2 * k = 2 * x by dsimp [x]; ring,
    show (2 : ℝ) ^ n * 2 * t - (2 * k + 1) = 2 * x - 1 by dsimp [x]; ring]
  change ramp (2 * x) * _ + ramp (2 * x - 1) * _ - ramp x * _ = tent x * _
  unfold tent
  linear_combination (dyadicIncrement n k ω / 2) * ramp_split x

private theorem only_one_tent (z : ℝ) {i j : ℕ} (hi : tent (z - i) ≠ 0)
    (hj : tent (z - j) ≠ 0) : i = j := by
  have hpos (k : ℕ) (hk : tent (z - k) ≠ 0) : (k : ℝ) < z ∧ z < k + 1 := by
    constructor <;> by_contra! h
    · exact hk (tent_eq_zero (.inl (by linarith)))
    · exact hk (tent_eq_zero (.inr (by linarith)))
  rcases hpos i hi with ⟨hi₀, hi₁⟩
  rcases hpos j hj with ⟨hj₀, hj₁⟩
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    linarith

/-- At most one midpoint correction is active at a time, giving a uniform bound. -/
theorem polygon_step_bound (R n : ℕ) (ω : DyadicNoise) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ k < R * 2 ^ n, |ω (.inr (n, k))| ≤ b) (t : ℝ) :
    dist (polygon R (n + 1) ω t) (polygon R n ω t) ≤ b / 2 := by
  rw [Real.dist_eq, polygon_difference]
  let z := (2 : ℝ) ^ n * t
  by_cases hex : ∃ k ∈ Finset.range (R * 2 ^ n), tent (z - k) ≠ 0
  · obtain ⟨k, hk, hn⟩ := hex
    rw [Finset.sum_eq_single_of_mem k hk]
    · rw [abs_mul, abs_of_nonneg (tent_nonneg _), abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ 1 * (|ω (.inr (n, k))| / 2) :=
          mul_le_mul_of_nonneg_right (tent_le_one _) (by positivity)
        _ ≤ b / 2 := by
          simpa using div_le_div_of_nonneg_right (h k (Finset.mem_range.mp hk))
            (by norm_num : (0 : ℝ) ≤ 2)
    · intro j _ hj
      have hz : tent (z - j) = 0 := by
        by_contra hne
        exact hj (only_one_tent z hne hn)
      simp [z] at hz
      rw [hz, zero_mul]
  · have hz : ∀ k ∈ Finset.range (R * 2 ^ n), tent (2 ^ n * t - k) = 0 := by
      intro k hk
      by_contra hne
      exact hex ⟨k, hk, hne⟩
    rw [Finset.sum_eq_zero (fun k hk => by rw [hz k hk, zero_mul]), abs_zero]
    exact div_nonneg hb (by norm_num)

open scoped BoundedContinuousFunction

private noncomputable def boundedPolygon (R n : ℕ) (ω : DyadicNoise) : ℝ →ᵇ ℝ := by
  refine ⟨⟨polygon R n ω, continuous_polygon R n ω⟩, ?_⟩
  let C := ∑ k ∈ Finset.range (R * 2 ^ n), |dyadicIncrement n k ω|
  have hC (t : ℝ) : |polygon R n ω t| ≤ C := by
    unfold polygon
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul, abs_of_nonneg (ramp_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (ramp_le_one _)
  exact ⟨C + C, fun x y => (abs_sub _ _).trans (add_le_add (hC x) (hC y))⟩

theorem polygon_converges (R : ℕ) (ω : DyadicNoise)
    (hω : ∀ᶠ n in atTop, ∀ k < R * 2 ^ n, |ω (.inr (n, k))| ≤ noiseEnvelope n) :
    ∃ f : ℝ →ᵇ ℝ, Tendsto (fun n => boundedPolygon R n ω) atTop (𝓝 f) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  apply cauchySeq_tendsto_of_complete
  rw [← cauchySeq_shift N]
  apply cauchySeq_of_dist_le_of_summable (fun n => noiseEnvelope (n + N) / 2)
  · intro n
    have hp : 0 ≤ noiseEnvelope (n + N) / 2 := by unfold noiseEnvelope; positivity
    apply (BoundedContinuousFunction.dist_le hp).mpr
    intro t
    rw [dist_comm, show n.succ + N = n + N + 1 by omega]
    exact polygon_step_bound R (n + N) ω _ (by unfold noiseEnvelope; positivity)
      (hN _ (by omega)) t
  · exact (((summable_nat_add_iff N).mpr summable_noiseEnvelope).div_const 2)

/-- Almost surely the polygons converge uniformly on each bounded window. -/
theorem ae_polygon_uniform :
    ∀ᵐ ω ∂dyadicNoiseMeasure, ∀ R : ℕ, ∃ f : ℝ →ᵇ ℝ,
      TendstoUniformly (fun n => polygon R n ω) f atTop := by
  filter_upwards [ae_eventually_noiseEnvelope] with ω hω R
  obtain ⟨f, hf⟩ := polygon_converges R ω (hω R)
  exact ⟨f, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf⟩

#print axioms polygon_at_vertex
#print axioms polygon_step_bound
#print axioms ae_polygon_uniform

end GW.LEANH3
