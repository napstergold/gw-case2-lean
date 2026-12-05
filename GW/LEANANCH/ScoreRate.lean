import GW.LEANC3.Score
import GW.LEANANCH.Scales

open Set MeasureTheory

namespace GW.LEANANCH

/-- The actual LEANC3 rectangle discrepancy fits the anchor's weak-score
rate. The linear Bernstein term is bounded by the same rate. -/
theorem compact_rectangle_anchor_rate {n : ℝ} (hn : 2 ≤ n) :
    let T := 20 * Real.log (n + 1)
    (2 * Real.sqrt (n * T) + 5 * T) / n ≤ 214 * (n ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) := by
  intro T
  have hn₀ : 0 < n := by linarith
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hT : T ≤ 40 * Real.log n := by
    have hlog := Real.log_le_log (by linarith : 0 < n + 1)
      (show n + 1 ≤ n ^ 2 by nlinarith [mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ n - 2 by linarith)])
    rw [Real.log_pow] at hlog
    norm_num at hlog
    dsimp [T]
    linarith
  have hscale : 0 ≤ Real.log n / n := div_nonneg hL hn₀.le
  have hscale₁ : Real.log n / n ≤ 1 := (div_le_one hn₀).mpr
    ((Real.log_le_sub_one_of_pos hn₀).trans (by linarith))
  have hsqrt : Real.log n / n ≤ Real.sqrt (Real.log n / n) :=
    (Real.le_sqrt hscale hscale).mpr (by nlinarith [mul_nonneg hscale (sub_nonneg.mpr hscale₁)])
  have hroot : Real.sqrt (n * T) / n ≤ 7 * Real.sqrt (Real.log n / n) := by
    have he : n * T / n ^ 2 = T / n := by field_simp [hn₀.ne']; ring
    have hs : Real.sqrt (n * T / n ^ 2) = Real.sqrt (n * T) / n := by
      rw [Real.sqrt_div' _ (sq_nonneg n), Real.sqrt_sq hn₀.le]
    rw [← hs, he]
    calc
      _ ≤ Real.sqrt (40 * (Real.log n / n)) := by
        apply Real.sqrt_le_sqrt
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hT hn₀.le
      _ ≤ _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 40)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)
  have hlinear : T / n ≤ 40 * Real.sqrt (Real.log n / n) := by
    calc
      _ ≤ 40 * (Real.log n / n) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hT hn₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
  have hr : Real.sqrt (Real.log n / n) = n ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_div hL, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, neg_div,
      Real.rpow_neg hn₀.le, div_eq_mul_inv, mul_comm]
  rw [add_div, mul_div_assoc, mul_div_assoc, ← hr]
  linarith only [hroot, hlinear]

open LEANG1 LEANMIX LEANK1B

/-- The marked score on the compact sample satisfies the scale required
by the anchor. Here `D` converts the integrated visit error to the
chosen row energy normalization. -/
theorem compact_marked_anchor_score
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {n : ℕ} {w : Sample n} {F φ : ℝ → ℝ} {T D E : ℝ}
    (hn : 2 ≤ n) (hF : F ∈ fits w) (hφ : ContDiff ℝ 3 φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 0) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hbound : ∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv j φ x| ≤ T)
    (hcount : let L := 20 * Real.log ((n : ℝ) + 1)
      ∀ R : LEANEMP2.TaggedRectangle 3,
        |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (LEANC3.taggedObservation (w i))) -
          n * ((observationLaw μ id).map LEANC3.taggedObservation).real R.event| ≤
          n * ((2 * Real.sqrt (n * L) + 5 * L) / n))
    (henergy : (∫ o, visitEnergy F o.1 ∂observationBase μ) ≤ D * E ^ 2) :
    |∫ o, (LEANH1.density F o - LEANH1.density id o) *
      weakScore (dividedDifference (deriv φ)) id (reduce o) ∂observationBase μ| ≤
      (2568 + 2 * D) * T *
        (E ^ 2 + (n : ℝ) ^ (-1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by
  let L := 20 * Real.log ((n : ℝ) + 1)
  let B := (2 * Real.sqrt ((n : ℝ) * L) + 5 * L) / n
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h := LEANC3.weak_score_of_marked_rectangles μ (by omega : 0 < n) hF hφ h0 h1 hT
    hB hbound hcount
  have hr := compact_rectangle_anchor_rate hn'
  let p := (n : ℝ) ^ (-1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)
  have hp : 0 ≤ p := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hb : B ≤ 214 * p := hr
  refine h.trans ?_
  have hdisc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : 0 ≤ (12 : ℝ))) hT
  have hquad := mul_le_mul_of_nonneg_left henergy (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hT)
  change 12 * B * T + 2 * T * (∫ o, visitEnergy F o.1 ∂observationBase μ) ≤
    (2568 + 2 * D) * T * (E ^ 2 + p)
  nlinarith only [hdisc, hquad, mul_nonneg (mul_nonneg hD hT) hp,
    mul_nonneg hT (sq_nonneg E)]

#print axioms compact_rectangle_anchor_rate
#print axioms compact_marked_anchor_score

end GW.LEANANCH
