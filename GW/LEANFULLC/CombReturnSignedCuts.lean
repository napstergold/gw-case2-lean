import GW.LEANFULLC.CombReturnPrefixMean
import Mathlib.Data.Fin.Tuple.Sort

/-! The signed half-line counts can be read as prefixes of a sorted tuple. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace GW.LEANFULLC

open private subgaussian_of_centered_envelope from GW.LEANFULLC.CombReturnScoreMGF

noncomputable section

/-- The law of one fair sign, represented by a Boolean. -/
def combReturnCoin : Measure Bool :=
  (1/2 : ℝ≥0∞) • Measure.dirac false + (1/2 : ℝ≥0∞) • Measure.dirac true

instance : IsProbabilityMeasure combReturnCoin := ⟨by
  simpa [combReturnCoin, Measure.add_apply, Measure.smul_apply] using ENNReal.add_halves 1⟩

def combReturnSign (b : Bool) : ℝ := if b then 1 else -1

theorem comb_return_sign_abs (b : Bool) : |combReturnSign b| = 1 := by
  cases b <;> norm_num [combReturnSign]

private theorem signed_weight_mean (c : ℝ) :
    (∫ b, combReturnSign b * c ∂combReturnCoin) = 0 := by
  have hi (b : Bool) : Integrable (fun s => combReturnSign s*c) (Measure.dirac b) :=
    integrable_dirac
  rw [combReturnCoin, integral_add_measure ((hi false).smul_measure (by simp))
    ((hi true).smul_measure (by simp))]
  simp only [integral_smul_measure, integral_dirac, combReturnSign, Bool.false_eq_true,
    ↓reduceIte, one_mul, neg_one_mul, smul_eq_mul]
  ring

/-- The signed supremum for one fixed set of observations. A zero weight
excludes a row and the same cut includes or excludes all rows tied there. -/
def combReturnSignedCuts {n : ℕ} (x c : Fin n → ℝ) (s : Fin n → Bool) : ℝ :=
  ⨆ q : ℚ, |∑ j : Fin n, if x j ≤ (q : ℝ) then combReturnSign (s j)*c j else 0|

private theorem signed_sum_bound {n : ℕ} (x c : Fin n → ℝ) (s : Fin n → Bool)
    (hc : ∀ j, |c j| ≤ 1) (q : ℚ) :
    |∑ j : Fin n, if x j ≤ (q : ℝ) then combReturnSign (s j)*c j else 0| ≤ n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
      split_ifs
      · simpa only [abs_mul, comb_return_sign_abs, one_mul] using hc j
      · simp
    _ = _ := by simp

theorem comb_return_signed_cuts_bound {n : ℕ} (x c : Fin n → ℝ)
    (s : Fin n → Bool) (hc : ∀ j, |c j| ≤ 1) :
    combReturnSignedCuts x c s ∈ Icc 0 (n : ℝ) :=
  ⟨(abs_nonneg _).trans (le_ciSup
      (show BddAbove (range (fun q : ℚ =>
        |∑ j : Fin n, if x j ≤ (q : ℝ) then combReturnSign (s j)*c j else 0|)) from
        ⟨n, fun _ ⟨q, hq⟩ => hq ▸ signed_sum_bound x c s hc q⟩) 0),
    ciSup_le (signed_sum_bound x c s hc)⟩

/-- The sorting step in (S10.10). The largest absolute signed prefix
bounds the half-line supremum after the visits have been sorted. -/
theorem comb_return_signed_cuts_mean {n : ℕ} (x c : Fin n → ℝ) (hc : ∀ j, |c j| ≤ 1)
    {H : ℝ} (hH : (n : ℝ) ≤ H) (hH0 : 0 < H) :
    (∫ s, combReturnSignedCuts x c s ∂Measure.pi (fun _ => combReturnCoin)) ≤
      3*Real.sqrt H := by
  let μ := Measure.pi (fun _ : Fin n => combReturnCoin)
  let e := Tuple.sort x
  let p := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Bool) e
  let X (j : Fin n) (b : Bool) := combReturnSign b * c (e j)
  have hX : ∀ j, Measurable (X j) := fun _ => Measurable.of_discrete
  have hb (j : Fin n) (b : Bool) : |X j b| ≤ 1 := by
    simpa only [X, abs_mul, comb_return_sign_abs, one_mul] using hc (e j)
  have hE (j : Fin n) : HasSubgaussianMGF (X j) 1 combReturnCoin := by
    simpa only [one_pow] using subgaussian_of_centered_envelope (hX j)
      (by norm_num : (0 : ℝ≥0) < 1) (ae_of_all _ (hb j)) (signed_weight_mean _)
  have hp : MeasurePreserving p μ μ := measurePreserving_piCongrLeft (fun _ : Fin n => combReturnCoin) e
  have hp_apply (s : Fin n → Bool) (j : Fin n) : p s (e j) = s j := by
    simp [p, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hpoint (s : Fin n → Bool) :
      combReturnSignedCuts x c (p s) ≤ ⨆ m : Fin (n+1), |combReturnPrefix X m s| := by
    apply ciSup_le
    intro q
    let a := Fintype.card {j : Fin n // x (e j) ≤ (q : ℝ)}
    have ha : a ≤ n := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
    let m : Fin (n+1) := ⟨a, Nat.lt_succ_of_le ha⟩
    have hcut (j : Fin n) : j.val < m.val ↔ x (e j) ≤ (q : ℝ) :=
      Tuple.lt_card_le_iff_apply_le_of_monotone (x ∘ e) (q : ℝ) (Tuple.monotone_sort x) j
    have heq :
        (∑ j : Fin n, if x j ≤ (q : ℝ) then combReturnSign (p s j)*c j else 0) =
          combReturnPrefix X m s := by
      rw [← Equiv.sum_comp e (fun j => if x j ≤ (q : ℝ) then combReturnSign (p s j)*c j else 0)]
      simp only [combReturnPrefix, hcut, hp_apply, X]
    rw [heq]
    exact le_ciSup (Finite.bddAbove_range (fun k : Fin (n+1) => |combReturnPrefix X k s|)) m
  have hiS : Integrable (fun s => combReturnSignedCuts x c (p s)) μ := by
    apply (integrable_const (n : ℝ)).mono'
    · exact Measurable.of_discrete.aestronglyMeasurable
    · exact ae_of_all _ fun s => by
        have h := comb_return_signed_cuts_bound x c (p s) hc
        simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hiM : Integrable (fun s => ⨆ m : Fin (n+1), |combReturnPrefix X m s|) μ := by
    apply (integrable_const (n : ℝ)).mono'
    · exact Measurable.of_discrete.aestronglyMeasurable
    · apply ae_of_all
      intro s
      obtain ⟨m, hm⟩ := exists_eq_ciSup_of_finite
        (f := fun m : Fin (n+1) => |combReturnPrefix X m s|)
      rw [← hm, Real.norm_eq_abs, abs_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          split_ifs
          · exact hb j (s j)
          · simp
        _ = _ := by simp
  calc
    _ = ∫ s, combReturnSignedCuts x c (p s) ∂μ :=
      (hp.integral_comp' (combReturnSignedCuts x c)).symm
    _ ≤ ∫ s, ⨆ m : Fin (n+1), |combReturnPrefix X m s| ∂μ := integral_mono hiS hiM hpoint
    _ ≤ _ := comb_return_signed_prefix_mean _ hX hE hb hH hH0

#print axioms comb_return_signed_cuts_mean

end

end GW.LEANFULLC
