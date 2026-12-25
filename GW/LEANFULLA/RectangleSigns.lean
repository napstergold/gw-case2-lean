import GW.LEANJ3.Mesh

/-! Maximal bounds for signed rectangle counts on a fixed finite row. -/

open Finset

noncomputable section

namespace GW.LEANFULLA

open Classical
open private maskSign sum_masks_succ from GW.LEANJ3.Mesh

private def keepMask {ι : Type*} (S : Set ι) (e d : ι → Bool) : ι → Bool :=
  fun i => if i ∈ S then e i else d i

private def swapOutside {ι : Type*} (S : Set ι) :
    Equiv.Perm ((ι → Bool) × (ι → Bool)) where
  toFun p := (keepMask S p.1 p.2, keepMask S p.2 p.1)
  invFun p := (keepMask S p.1 p.2, keepMask S p.2 p.1)
  left_inv p := Prod.ext
    (funext fun i => by by_cases hi : i ∈ S <;> simp [keepMask, hi])
    (funext fun i => by by_cases hi : i ∈ S <;> simp [keepMask, hi])
  right_inv p := Prod.ext
    (funext fun i => by by_cases hi : i ∈ S <;> simp [keepMask, hi])
    (funext fun i => by by_cases hi : i ∈ S <;> simp [keepMask, hi])

/-- Average over the signs at indices outside the revealed set. -/
private def maskAverage {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set ι)
    (H : (ι → Bool) → ℝ) (e : ι → Bool) : ℝ :=
  (∑ d, H (keepMask S e d)) / Fintype.card (ι → Bool)

private theorem maskAverage_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set ι)
    {H : (ι → Bool) → ℝ} (hH : ∀ e, 0 ≤ H e) (e : ι → Bool) :
    0 ≤ maskAverage S H e :=
  div_nonneg (Finset.sum_nonneg fun _ _ => hH _) (by positivity)

private theorem maskAverage_congr {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set ι)
    (H : (ι → Bool) → ℝ) {e e' : ι → Bool}
    (he : ∀ i ∈ S, e i = e' i) : maskAverage S H e = maskAverage S H e' := by
  unfold maskAverage
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  ext i
  by_cases hi : i ∈ S
  · simp [keepMask, hi, he i hi]
  · simp [keepMask, hi]

private theorem sum_mul_maskAverage {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set ι)
    (D H : (ι → Bool) → ℝ)
    (hD : ∀ e d, D (keepMask S e d) = D e) :
    (∑ e, D e * maskAverage S H e) = ∑ e, D e * H e := by
  have hc : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by positivity
  unfold maskAverage
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, div_eq_iff hc]
  let f (p : (ι → Bool) × (ι → Bool)) := D p.1 * H p.1
  calc
    _ = ∑ p, f (swapOutside S p) := by
      rw [Fintype.sum_prod_type]
      simp [f, swapOutside, hD]
    _ = ∑ p, f p := Equiv.sum_comp (swapOutside S) f
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      exact mul_comm _ _

private def runningMax {E : Type*} (X : ℕ → E → ℝ) : ℕ → E → ℝ
  | 0, _ => 0
  | k+1, e => max (runningMax X k e) (X k e)

private theorem runningMax_nonneg {E : Type*} (X : ℕ → E → ℝ) (k : ℕ) (e : E) :
    0 ≤ runningMax X k e := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (le_max_left _ _)

private theorem runningMax_mono {E : Type*} (X : ℕ → E → ℝ) (e : E) :
    Monotone (fun k => runningMax X k e) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

/-- The finite squared maximal inequality for successive sign revelations.
It applies to any terminal nonnegative function of the signs. -/
private theorem sum_runningMax_maskAverage_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℕ → Set ι) (hS : Monotone S) (H : (ι → Bool) → ℝ)
    (hH : ∀ e, 0 ≤ H e) (m : ℕ) :
    (∑ e, runningMax (fun k => maskAverage (S k) H) m e ^ 2) ≤
      4 * ∑ e, H e ^ 2 := by
  let X k := maskAverage (S k) H
  let M k := runningMax X k
  have hM (k : ℕ) : (∑ e, M k e ^ 2) ≤ 2 * ∑ e, M k e * H e := by
    induction k with
    | zero => simp [M, runningMax]
    | succ k ih =>
      let D e := M (k+1) e - M k e
      have hfix (e d : ι → Bool) : D (keepMask (S k) e d) = D e := by
        have hX (j : ℕ) (hj : j ≤ k) : X j (keepMask (S k) e d) = X j e :=
          maskAverage_congr (S j) H fun i hi => by
            simp [keepMask, hS hj hi]
        have hkeep (j : ℕ) (hj : j ≤ k + 1) :
            M j (keepMask (S k) e d) = M j e := by
          induction j with
          | zero => rfl
          | succ j ih =>
            simp only [M, runningMax] at ih ⊢
            rw [ih (by omega), hX j (by omega)]
        dsimp only [D]
        rw [hkeep _ le_rfl, hkeep _ (Nat.le_succ _)]
      have hstep (e : ι → Bool) :
          M (k+1) e ^ 2 ≤ M k e ^ 2 + 2 * (D e * X k e) := by
        simp only [D, M, runningMax]
        rcases le_total (X k e) (runningMax X k e) with h | h
        · simp [max_eq_left h]
        · rw [max_eq_right h]
          nlinarith [sq_nonneg (X k e - runningMax X k e)]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun e _ => hstep e
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_mul_maskAverage (S k) D H hfix]
        at hsum
      calc
        _ ≤ (∑ e, M k e ^ 2) + 2 * ∑ e, D e * H e := hsum
        _ ≤ 2 * (∑ e, M k e * H e) + 2 * ∑ e, D e * H e := by linarith
        _ = _ := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro e _
          dsimp [D]
          ring
  let A := ∑ e, M m e ^ 2
  let B := ∑ e, H e ^ 2
  let C := ∑ e, M m e * H e
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun e _ =>
    mul_nonneg (runningMax_nonneg X m e) (hH e)
  have hCA : A ≤ 2 * C := hM m
  have hCS : C ^ 2 ≤ A * B :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M m) H
  change A ≤ 4 * B
  apply le_of_not_gt
  intro hbad
  have hpos : 0 < A := lt_of_le_of_lt (by positivity : 0 ≤ 4 * B) hbad
  have hsq := pow_le_pow_left₀ hA hCA 2
  nlinarith [mul_pos hpos (sub_pos.mpr hbad)]

#print axioms sum_runningMax_maskAverage_sq_le

private def signedSum {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (S : Set ι)
    (e : ι → Bool) : ℝ :=
  ∑ i, if i ∈ S then maskSign (e i) * a i else 0

private theorem signedSum_maskAverage {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (S T : Set ι) (e : ι → Bool) :
    maskAverage S (signedSum a T) e = signedSum a (S ∩ T) e := by
  let τ : Equiv.Perm (ι → Bool) :=
    ⟨fun d i => !(d i), fun d i => !(d i),
      fun d => funext fun i => Bool.not_not _, fun d => funext fun i => Bool.not_not _⟩
  have hpair (d : ι → Bool) :
      signedSum a T (keepMask S e d) + signedSum a T (keepMask S e (τ d)) =
        2 * signedSum a (S ∩ T) e := by
    simp only [signedSum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
    · simp [keepMask, hS, hT, two_mul]
    · simp [hT]
    · cases hd : d i <;> simp [τ, keepMask, maskSign, hS, hT, hd]
    · simp [hT]
  have hs := congrArg (fun F : (ι → Bool) → ℝ => ∑ d, F d) (funext hpair)
  dsimp only at hs
  rw [Finset.sum_add_distrib, Equiv.sum_comp τ (fun d => signedSum a T (keepMask S e d))]
    at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold maskAverage
  rw [div_eq_iff (by positivity : (Fintype.card (ι → Bool) : ℝ) ≠ 0)]
  nlinarith

private theorem abs_signedSum_inter_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (S T : Set ι) {H : (ι → Bool) → ℝ} (hH : ∀ d, |signedSum a T d| ≤ H d)
    (e : ι → Bool) :
    |signedSum a (S ∩ T) e| ≤ maskAverage S H e := by
  rw [← signedSum_maskAverage]
  unfold maskAverage
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card (ι → Bool) : ℝ))]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  exact Finset.sum_le_sum fun d _ => hH _

private theorem sum_terminal_sq {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :
    (∑ e : Fin n → Bool, (x + ∑ i, maskSign (e i) * a i) ^ 2) =
      (2 : ℝ)^n * (x^2 + ∑ i, (a i)^2) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [sum_masks_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc]
    change (∑ e : Fin n → Bool, ((x + maskSign false * a 0) +
      ∑ i, maskSign (e i) * Fin.tail a i) ^ 2) +
      (∑ e : Fin n → Bool, ((x + maskSign true * a 0) +
      ∑ i, maskSign (e i) * Fin.tail a i) ^ 2) = _
    rw [ih, ih]
    simp only [Fin.tail, pow_succ (2 : ℝ) n, maskSign, Bool.false_eq_true,
      if_false, if_true, one_mul, neg_mul]
    ring

set_option maxHeartbeats 1000000 in
/-- Two applications of the sign maximal inequality control all intersections
of initial segments of two fixed orders. The weights may vanish outside a parent. -/
theorem signed_intersection_maximal_sq {n : ℕ} (a : Fin n → ℝ)
    (S T : ℕ → Set (Fin n)) (hS : Monotone S) (hT : Monotone T) (m : ℕ) :
    ∃ V : (Fin n → Bool) → ℝ,
      (∀ e k l, k < m → l < m → |signedSum a (S k ∩ T l) e| ≤ V e) ∧
      (∑ e, V e ^ 2) ≤ (Fintype.card (Fin n → Bool) : ℝ) * (16 * ∑ i, a i ^ 2) := by
  let H e := |signedSum a Set.univ e|
  have hH e : 0 ≤ H e := abs_nonneg _
  let U := runningMax (fun k => maskAverage (T k) H) m
  have hU e : 0 ≤ U e := runningMax_nonneg _ _ _
  have hep (X : ℕ → (Fin n → Bool) → ℝ) (e : Fin n → Bool) (k : ℕ) (hk : k < m) :
      X k e ≤ runningMax X m e := by
    have hfirst : X k e ≤ runningMax X (k + 1) e := le_max_right _ _
    exact hfirst.trans (runningMax_mono X e (show k + 1 ≤ m from hk))
  have hUT (e : Fin n → Bool) (l : ℕ) (hl : l < m) :
      |signedSum a (T l) e| ≤ U e := by
    have h := abs_signedSum_inter_le a (T l) Set.univ (H := H) (fun _ => le_rfl) e
    rw [Set.inter_univ] at h
    exact h.trans (hep (fun k => maskAverage (T k) H) e l hl)
  let V := runningMax (fun k => maskAverage (S k) U) m
  refine ⟨V, ?_, ?_⟩
  · intro e k l hk hl
    exact (abs_signedSum_inter_le a (S k) (T l) (fun d => hUT d l hl) e).trans
      (hep (fun k => maskAverage (S k) U) e k hk)
  · have hV : (∑ e, V e ^ 2) ≤ 4 * ∑ e, U e ^ 2 :=
      sum_runningMax_maskAverage_sq_le S hS U hU m
    have hUbound : (∑ e, U e ^ 2) ≤ 4 * ∑ e, H e ^ 2 :=
      sum_runningMax_maskAverage_sq_le T hT H hH m
    have hterm : (∑ e, H e ^ 2) = (Fintype.card (Fin n → Bool) : ℝ) * ∑ i, a i ^ 2 := by
      simpa only [H, sq_abs, signedSum, Set.mem_univ, if_true, zero_add, show (0 : ℝ) ^ 2 = 0 by norm_num,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
        using sum_terminal_sq a 0
    rw [hterm] at hUbound
    refine hV.trans ((mul_le_mul_of_nonneg_left hUbound (by norm_num)).trans_eq ?_)
    ring

#print axioms signed_intersection_maximal_sq

private theorem sorted_lower_cut {n : ℕ} (x : Fin n → ℝ) (A : Set ℝ)
    (hA : IsLowerSet A) :
    ∃ k ≤ n, ∀ i, x i ∈ A ↔ ((Tuple.sort x).symm i : ℕ) < k := by
  let σ := Tuple.sort x
  let D := Finset.univ.filter fun i => x (σ i) ∈ A
  have hs : Monotone (x ∘ σ) := Tuple.monotone_sort x
  have hD : D.card ≤ n := by simpa [D] using Finset.card_filter_le Finset.univ (fun i => x (σ i) ∈ A)
  refine ⟨D.card, hD, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := σ.surjective i
  change x (σ j) ∈ A ↔ (↑(σ.symm (σ j)) : ℕ) < D.card
  rw [σ.symm_apply_apply]
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ D := fun l hl =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hA (hs (Finset.mem_Iic.mp hl)) hj⟩
    have h := Finset.card_le_card hsub
    rwa [Fin.card_Iic] at h
  · intro hj
    by_contra h
    have hsub : D ⊆ Finset.Iio j := fun l hl => by
      apply Finset.mem_Iio.mpr
      by_contra! hlj
      exact h (hA (hs hlj) (Finset.mem_filter.mp hl).2)
    have hh := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hh
    exact (not_lt_of_ge hh) hj

/-- Every lower orthant is an intersection of two initial rank segments.
Membership at a tied value is governed by the chosen lower sets. -/
theorem signed_orthant_maximal_sq {n : ℕ} (x y a : Fin n → ℝ) :
    ∃ V : (Fin n → Bool) → ℝ,
      (∀ e (A B : Set ℝ), IsLowerSet A → IsLowerSet B →
        |∑ i, if x i ∈ A ∧ y i ∈ B then maskSign (e i) * a i else 0| ≤ V e) ∧
      (∑ e, V e ^ 2) ≤ (Fintype.card (Fin n → Bool) : ℝ) * (16 * ∑ i, a i ^ 2) := by
  let S (k : ℕ) : Set (Fin n) := {i | ((Tuple.sort x).symm i : ℕ) < k}
  let T (k : ℕ) : Set (Fin n) := {i | ((Tuple.sort y).symm i : ℕ) < k}
  obtain ⟨V, hV, hbound⟩ := signed_intersection_maximal_sq a S T
    (fun _ _ h _ hi => lt_of_lt_of_le hi h) (fun _ _ h _ hi => lt_of_lt_of_le hi h) (n+1)
  refine ⟨V, ?_, hbound⟩
  intro e A B hA hB
  obtain ⟨k, hk, hxa⟩ := sorted_lower_cut x A hA
  obtain ⟨l, hl, hyb⟩ := sorted_lower_cut y B hB
  simpa only [signedSum, Set.mem_inter_iff, Set.mem_setOf_eq, S, T, ← hxa, ← hyb]
    using hV e k l (Nat.lt_succ_of_le hk) (Nat.lt_succ_of_le hl)

#print axioms signed_orthant_maximal_sq

end GW.LEANFULLA
