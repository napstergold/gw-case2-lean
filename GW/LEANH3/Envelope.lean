import GW.LEANH3.GridLaw
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! A summable almost-sure envelope for the midpoint noise on every compact interval. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators

namespace GW.LEANH3

open GW.LEANG5

noncomputable def noiseEnvelope (n : ℕ) : ℝ :=
  4 * ((n : ℝ) + 1) * Real.sqrt (gridVariance n)

theorem summable_noiseEnvelope : Summable noiseEnvelope := by
  have h (n : ℕ) : Real.sqrt (gridVariance n) = (Real.sqrt (1 / 2)) ^ n := by
    induction n with
    | zero => simp [gridVariance]
    | succ n ih =>
      simp only [gridVariance, NNReal.coe_pow] at ih ⊢
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
      norm_cast
  have hr : ‖Real.sqrt (1 / 2 : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsum := ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
    (summable_geometric_of_norm_lt_one hr)).mul_left (4 : ℝ)
  refine hsum.congr fun n => ?_
  rw [noiseEnvelope, h, pow_one]
  ring

private theorem noise_tail (n k : ℕ) :
    dyadicNoiseMeasure {ω | noiseEnvelope n < |ω (.inr (n, k))|} ≤
      2 * ENNReal.ofReal (Real.exp (-2 * n)) := by
  let X (ω : DyadicNoise) := ω (.inr (n, k))
  let v := gridVariance n
  have hv : (0 : ℝ) < v := by
    change (0 : ℝ) < (↑((1 / 2 : ℝ≥0) ^ n) : ℝ)
    positivity
  have hl : dyadicNoiseMeasure.map X = gaussianReal 0 v := noise_coordinate_law (.inr (n, k))
  have hln : dyadicNoiseMeasure.map (-X) = gaussianReal 0 v := by
    letI : MeasureSpace DyadicNoise := ⟨dyadicNoiseMeasure⟩
    have h := gaussianReal_const_mul (X := X) hl (-1)
    simpa [Pi.neg_def] using h
  have bound (Y : DyadicNoise → ℝ) (hY : dyadicNoiseMeasure.map Y = gaussianReal 0 v) :
      dyadicNoiseMeasure {ω | noiseEnvelope n ≤ Y ω} ≤
        ENNReal.ofReal (Real.exp (-2 * n)) := by
    have hg : HasSubgaussianMGF Y v dyadicNoiseMeasure := by
      constructor
      · intro t
        apply mgf_pos_iff.mp
        rw [mgf_gaussianReal hY]
        positivity
      · intro t
        rw [mgf_gaussianReal hY]
        simp
    have hb := hg.measure_ge_le (ε := noiseEnvelope n) (by unfold noiseEnvelope; positivity)
    have hs : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt hv.le
    have he : -(noiseEnvelope n) ^ 2 / (2 * (v : ℝ)) ≤ -2 * n := by
      change -(4 * ((n : ℝ) + 1) * Real.sqrt (v : ℝ)) ^ 2 / (2 * (v : ℝ)) ≤ _
      rw [div_le_iff₀ (by positivity)]
      rw [mul_pow, hs]
      have hsq : 16 * ((n : ℝ) + 1) ^ 2 ≥ 4 * n := by
        nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
      nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hsq)]
    have hb' := hb.trans (Real.exp_le_exp.mpr he)
    rw [← ENNReal.ofReal_toReal (measure_ne_top dyadicNoiseMeasure _)]
    exact ENNReal.ofReal_le_ofReal hb'
  calc
    _ ≤ dyadicNoiseMeasure ({ω | noiseEnvelope n ≤ X ω} ∪ {ω | noiseEnvelope n ≤ (-X) ω}) := by
      apply measure_mono
      intro ω h
      change noiseEnvelope n < |X ω| at h
      rw [lt_abs] at h
      exact h.elim (fun hp => Or.inl hp.le) (fun hp => Or.inr (by simpa [Pi.neg_def, neg_le] using hp.le))
    _ ≤ _ := (measure_union_le _ _).trans (by rw [two_mul]; exact add_le_add (bound X hl) (bound (-X) hln))

/-- On every bounded grid, all sufficiently late rows have small noise,
simultaneously for all cells in the row. -/
theorem ae_eventually_noiseEnvelope :
    ∀ᵐ ω ∂dyadicNoiseMeasure, ∀ R : ℕ, ∀ᶠ n in atTop,
      ∀ k < R * 2 ^ n, |ω (.inr (n, k))| ≤ noiseEnvelope n := by
  rw [ae_all_iff]
  intro R
  let bad (n : ℕ) : Set DyadicNoise :=
    ⋃ k : Fin (R * 2 ^ n), {ω | noiseEnvelope n < |ω (.inr (n, k))|}
  have hb (n : ℕ) : dyadicNoiseMeasure (bad n) ≤
      (2 * R : ℝ≥0∞) * (2 * ENNReal.ofReal (Real.exp (-2))) ^ n := by
    calc
      _ ≤ ∑ k : Fin (R * 2 ^ n), dyadicNoiseMeasure
            {ω | noiseEnvelope n < |ω (.inr (n, k))|} := by
        exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
      _ ≤ ∑ _ : Fin (R * 2 ^ n), 2 * ENNReal.ofReal (Real.exp (-2 * n)) :=
        Finset.sum_le_sum fun k _ => noise_tail n k
      _ = _ := by
        rw [show (-2 : ℝ) * n = (n : ℝ) * (-2) by ring, Real.exp_nat_mul,
          ENNReal.ofReal_pow (Real.exp_nonneg _)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _), mul_pow]
        ring
  have hrate : (2 * ENNReal.ofReal (Real.exp (-2)) : ℝ≥0∞) < 1 := by
    have he : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have h := Real.add_one_le_exp (2 : ℝ)
      norm_num at *
      linarith
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
  have hsum : (∑' n, dyadicNoiseMeasure (bad n)) ≠ ∞ :=
    ne_top_of_le_ne_top (by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hrate).ne'))
      (ENNReal.tsum_le_tsum hb)
  filter_upwards [ae_eventually_not_mem hsum] with ω hω
  filter_upwards [hω] with n hn k hk
  exact le_of_not_gt (fun h => hn (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, h⟩))

#print axioms summable_noiseEnvelope
#print axioms ae_eventually_noiseEnvelope

end GW.LEANH3
