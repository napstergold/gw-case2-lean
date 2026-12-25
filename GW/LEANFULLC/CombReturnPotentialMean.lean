import GW.LEANFULLC.CombReturnDyadic
import Mathlib.Data.Real.Pi.Bounds

/-! The two directions and four terms per direction in the potential bound. -/

open MeasureTheory
open scoped BigOperators

namespace GW.LEANFULLC

noncomputable section

/-- Once both directions have their conditional crossing estimates on
the observation space, their eight penalized maxima have total mean
at most `2 * 10^8 / s`. The processes may use overlapping rows. -/
theorem comb_return_potential_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z : (Fin 2 × Option (Fin 3)) → ℕ → Ω → ℝ)
    (n : Fin 2 × Option (Fin 3) → ℕ)
    (hZ : ∀ i m, Measurable (Z i m)) (hzero : ∀ i w, Z i 0 w = 0)
    (htail : ∀ i, CombReturnPrefixTail μ (Z i) (n i)) {s : ℝ} (hs : 0 < s) :
    Integrable (fun w => ∑ i, combReturnPrefixMax (Z i) (n i) (s/64) w) μ ∧
    (∫ w, ∑ i, combReturnPrefixMax (Z i) (n i) (s/64) w ∂μ) ≤ 200000000/s := by
  have h (i : Fin 2 × Option (Fin 3)) :=
    comb_return_prefix_penalty_mean (hZ i) (hzero i) (htail i) (show 0 < s/64 by positivity)
  refine ⟨integrable_finset_sum _ fun i _ => (h i).1, ?_⟩
  rw [integral_finset_sum _ fun i _ => (h i).1]
  calc
    _ ≤ ∑ _i : Fin 2 × Option (Fin 3), 108000*Real.pi/(s/64) :=
      Finset.sum_le_sum fun i _ => (h i).2
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_option,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
      calc
        _ = 55296000*Real.pi/s := by field_simp [ne_of_gt hs]; ring
        _ ≤ _ := (div_le_div_iff_of_pos_right hs).2 (by nlinarith only [Real.pi_lt_d2])

#print axioms comb_return_potential_mean

end

end GW.LEANFULLC
