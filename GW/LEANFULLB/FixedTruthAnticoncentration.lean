import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! A finite counting bound for the separated score signs in S15.4. -/

open Finset Set
open scoped BigOperators

namespace GW.LEANFULLB

noncomputable section

/-- With every increment greater than one, the choices whose sums fall
in a closed unit interval form an antichain. -/
theorem fixed_truth_unit_interval_antichain {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 1 < w i) (a b : ℝ) :
    IsAntichain (· ⊆ ·)
      ({s : Finset ι | b + ∑ i ∈ s, w i ∈ Icc a (a+1)} : Set (Finset ι)) := by
  classical
  intro s hs t ht hne hst
  have hproper : s ⊂ t := Finset.ssubset_iff_subset_ne.mpr ⟨hst, hne⟩
  obtain ⟨i, hit, his⟩ := Finset.exists_of_ssubset hproper
  have hdiff : 1 < ∑ j ∈ t \ s, w j := (hw i).trans_le <|
    Finset.single_le_sum (f := w) (fun j _ => (zero_lt_one.trans (hw j)).le)
      (Finset.mem_sdiff.mpr ⟨hit, his⟩)
  have hsplit := Finset.sum_sdiff (f := w) hst
  change a ≤ b + ∑ i ∈ s, w i ∧ b + ∑ i ∈ s, w i ≤ a+1 at hs
  change a ≤ b + ∑ i ∈ t, w i ∧ b + ∑ i ∈ t, w i ≤ a+1 at ht
  linarith [hs.1, ht.2]

/-- The number of choices in a unit interval is bounded by the largest
layer of the subset lattice. -/
theorem fixed_truth_unit_interval_subset_count {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 1 < w i) (a b : ℝ) :
    ((univ : Finset (Finset ι)).filter
      (fun s => b + ∑ i ∈ s, w i ∈ Icc a (a+1))).card ≤
        (Fintype.card ι).choose (Fintype.card ι / 2) := by
  classical
  apply IsAntichain.sperner
  intro s hs t ht hne hst
  exact fixed_truth_unit_interval_antichain w hw a b
    (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2 hne hst

private theorem centralBinom_fraction_step (n : ℕ) :
    (n.centralBinom : ℝ) / 4^n * (2*(n : ℝ)+1) / (2*(n : ℝ)+2) =
      ((n+1).centralBinom : ℝ) / 4^(n+1) := by
  have h := Nat.succ_mul_centralBinom_succ n
  have hcast : ((n : ℝ)+1) * ((n+1).centralBinom : ℝ) =
      2 * (2*(n : ℝ)+1) * (n.centralBinom : ℝ) := by exact_mod_cast h
  have hp : (4 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hd : (2*(n : ℝ)+2) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [hp, hd]
  linear_combination -(2*4^n) * hcast

private theorem centralBinom_fraction_sq (n : ℕ) :
    (2*(n : ℝ)+1) * ((n.centralBinom : ℝ) / 4^n)^2 ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hd : 0 < 2*(n : ℝ)+2 := by positivity
    have hcomparison : (2*(n : ℝ)+3) * ((2*(n : ℝ)+1)/(2*(n : ℝ)+2))^2 ≤
        2*(n : ℝ)+1 := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hd)]
      nlinarith only [show 0 ≤ 2*(n : ℝ)+1 by positivity]
    rw [← centralBinom_fraction_step]
    push_cast
    calc
      _ = ((2*(n : ℝ)+3) * ((2*(n : ℝ)+1)/(2*(n : ℝ)+2))^2) *
          ((n.centralBinom : ℝ)/4^n)^2 := by ring
      _ ≤ (2*(n : ℝ)+1) * ((n.centralBinom : ℝ)/4^n)^2 :=
        mul_le_mul_of_nonneg_right hcomparison (sq_nonneg _)
      _ ≤ 1 := ih

private theorem odd_middle_choose (n : ℕ) :
    2 * (2*n+1).choose n = (n+1).centralBinom := by
  rw [Nat.centralBinom_eq_two_mul_choose, show 2*(n+1) = (n+1+n)+1 by omega,
    Nat.choose_succ_succ' (n+1+n) n, Nat.choose_symm_add]
  rw [show n+1+n = 2*n+1 by omega, two_mul]

/-- The largest layer among the (2^m) subsets has fraction at most
(1/\sqrt{m+1}). -/
theorem fixed_truth_middle_layer_fraction (m : ℕ) :
    ((m.choose (m/2) : ℕ) : ℝ) / 2^m ≤ 1 / Real.sqrt ((m : ℝ)+1) := by
  have hsquare : ((m : ℝ)+1) * ((m.choose (m/2) : ℝ) / 2^m)^2 ≤ 1 := by
    let n := m/2
    have nh : m/2 = n := rfl
    have hm : m = 2*n ∨ m = 2*n+1 := by dsimp [n]; omega
    rcases hm with hm | hm
    · rw [nh, hm, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
      push_cast
      norm_num
      exact centralBinom_fraction_sq n
    · have hratio : ((2*n+1).choose n : ℝ) / 2^(2*n+1) =
          ((n+1).centralBinom : ℝ) / 4^(n+1) := by
        have hc : 2 * ((2*n+1).choose n : ℝ) = ((n+1).centralBinom : ℝ) := by
          exact_mod_cast odd_middle_choose n
        rw [← hc, pow_succ, pow_mul, pow_succ]
        norm_num
        ring
      rw [nh, hm, hratio]
      push_cast
      have h := centralBinom_fraction_sq (n+1)
      push_cast at h
      calc
        _ ≤ (2*((n : ℝ)+1)+1) * (((n+1).centralBinom : ℝ)/4^(n+1))^2 := by
          gcongr
          linarith
        _ ≤ 1 := h
  have hm : 0 < (m : ℝ)+1 := by positivity
  have hroot := Real.sqrt_pos.2 hm
  have hprod : 0 ≤ ((m.choose (m/2) : ℝ)/2^m) * Real.sqrt ((m : ℝ)+1) := by
    positivity
  apply (le_div_iff₀ hroot).mpr
  have hprod_sq : (((m.choose (m/2) : ℝ)/2^m) * Real.sqrt ((m : ℝ)+1))^2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hm.le, mul_comm]
    exact hsquare
  nlinarith

/-- The uniform subset probability of a closed unit interval under
separated increments. -/
theorem fixed_truth_unit_interval_subset_fraction {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 1 < w i) (a b : ℝ) :
    ((((univ : Finset (Finset ι)).filter
      (fun s => b + ∑ i ∈ s, w i ∈ Icc a (a+1))).card : ℕ) : ℝ) / 2^(Fintype.card ι)
      ≤ 1 / Real.sqrt ((Fintype.card ι : ℝ)+1) := by
  calc
    _ ≤ ((Fintype.card ι).choose (Fintype.card ι / 2) : ℝ) / 2^(Fintype.card ι) := by
      gcongr
      exact_mod_cast fixed_truth_unit_interval_subset_count w hw a b
    _ ≤ _ := fixed_truth_middle_layer_fraction _

/-- A longer interval costs at most its length plus one in the fair
subset bound. Closed endpoints are allowed at both ends. -/
theorem fixed_truth_interval_subset_fraction {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 1 < w i) (a b d : ℝ) (hd : 0 ≤ d) :
    ((((univ : Finset (Finset ι)).filter
      (fun s => b + ∑ i ∈ s, w i ∈ Icc a (a+d))).card : ℕ) : ℝ) / 2^(Fintype.card ι)
      ≤ (d+1) / Real.sqrt ((Fintype.card ι : ℝ)+1) := by
  classical
  let value (s : Finset ι) := b + ∑ i ∈ s, w i
  let block (k : ℕ) := (univ : Finset (Finset ι)).filter
    (fun s => value s ∈ Icc (a+(k : ℝ)) (a+(k : ℝ)+1))
  let F := (univ : Finset (Finset ι)).filter (fun s => value s ∈ Icc a (a+d))
  let M := ⌊d⌋₊+1
  have hcover : F ⊆ (Finset.range M).biUnion block := by
    intro s hs
    have hs' : a ≤ value s ∧ value s ≤ a+d := (Finset.mem_filter.mp hs).2
    have hnonneg : 0 ≤ value s-a := sub_nonneg.mpr hs'.1
    let k := ⌊value s-a⌋₊
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    · exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [hs'.2]))
    · exact ⟨by linarith [Nat.floor_le hnonneg], by
        linarith [(Nat.lt_floor_add_one (value s-a)).le]⟩
  have hM : (M : ℝ) ≤ d+1 := by
    dsimp [M]
    push_cast
    linarith [Nat.floor_le hd]
  have hcount := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcount' : (F.card : ℝ) ≤ ∑ k ∈ Finset.range M, ((block k).card : ℝ) := by
    exact_mod_cast hcount
  change (F.card : ℝ) / 2^(Fintype.card ι) ≤ _
  calc
    _ ≤ (∑ k ∈ Finset.range M, ((block k).card : ℝ)) / 2^(Fintype.card ι) :=
      div_le_div_of_nonneg_right hcount' (by positivity)
    _ = ∑ k ∈ Finset.range M, ((block k).card : ℝ) / 2^(Fintype.card ι) :=
      Finset.sum_div _ _ _
    _ ≤ ∑ _k ∈ Finset.range M, (1 / Real.sqrt ((Fintype.card ι : ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro k _
      exact fixed_truth_unit_interval_subset_fraction w hw (a+k) b
    _ = (M : ℝ) / Real.sqrt ((Fintype.card ι : ℝ)+1) := by
      simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right hM (Real.sqrt_nonneg _)

/-- Summing the reciprocal square-root gap bound over the possible
distances from one endpoint costs at most twice the square root of
the number of distances. -/
theorem fixed_truth_endpoint_gap_sum (J : ℕ) :
    (∑ k ∈ Finset.range J, 1 / Real.sqrt ((k : ℝ)+1)) ≤ 2 * Real.sqrt J := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hnonneg : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
    have hnext : 0 < (J : ℝ)+1 := by positivity
    have hroot := Real.sqrt_pos.2 hnext
    have hmono : Real.sqrt (J : ℝ) ≤ Real.sqrt ((J : ℝ)+1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hstep : 1 / Real.sqrt ((J : ℝ)+1) ≤
        2 * (Real.sqrt ((J : ℝ)+1) - Real.sqrt (J : ℝ)) := by
      apply (div_le_iff₀ hroot).2
      nlinarith only [Real.sq_sqrt hnonneg, Real.sq_sqrt hnext.le,
        mul_nonneg (sub_nonneg.mpr hmono) (sub_nonneg.mpr hmono)]
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

/-- A pairwise estimate proportional to the reciprocal square root
of the separation can be summed over all ordered endpoint pairs.
The endpoints here are indexed from zero through `J`. -/
theorem fixed_truth_endpoint_pair_bound (J : ℕ) (p : ℕ → ℕ → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hp : ∀ i k : ℕ, i < J → k < J-i →
      p i (i+k+1) ≤ A / Real.sqrt ((k : ℝ)+1)) :
    (∑ i ∈ Finset.range J, ∑ k ∈ Finset.range (J-i), p i (i+k+1)) ≤
      2*A*(J : ℝ)*Real.sqrt J := by
  calc
    _ ≤ ∑ i ∈ Finset.range J, ∑ k ∈ Finset.range (J-i),
        A / Real.sqrt ((k : ℝ)+1) := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.sum_le_sum fun k hk =>
        hp i k (Finset.mem_range.mp hi) (Finset.mem_range.mp hk)
    _ ≤ ∑ _i ∈ Finset.range J, 2*A*Real.sqrt J := by
      apply Finset.sum_le_sum
      intro i _
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
      have h := fixed_truth_endpoint_gap_sum (J-i)
      simp only [one_div] at h
      have hj : (J-i : ℝ) ≤ J := by linarith
      have hj' : ((J-i : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.sub_le J i
      calc
        _ ≤ A*(2*Real.sqrt ((J-i : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h hA
        _ ≤ A*(2*Real.sqrt J) := by gcongr
        _ = _ := by ring
    _ = _ := by simp; ring

end

end GW.LEANFULLB
