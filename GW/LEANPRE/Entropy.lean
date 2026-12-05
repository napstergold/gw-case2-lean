import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Tree.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Counting grid endpoints, integration over gaps, and the entropy integral. -/

open MeasureTheory Set
open scoped BigOperators

namespace GW.LEANPRE

private def shapeCode : Tree Unit → List Bool
  | .nil => [false]
  | .node _ l r => true :: (shapeCode l ++ shapeCode r)

private theorem shapeCode_length (t : Tree Unit) :
    (shapeCode t).length = 2 * t.numNodes + 1 := by
  induction t with
  | nil => rfl
  | node _ l r hl hr => simp [shapeCode, hl, hr]; omega

private theorem shapeCode_unique (t s : Tree Unit) (xs ys : List Bool)
    (h : shapeCode t ++ xs = shapeCode s ++ ys) : t = s ∧ xs = ys := by
  induction t generalizing s xs ys with
  | nil => cases s <;> simp_all [shapeCode]
  | node u l r hl hr =>
    cases u
    cases s with
    | nil => simp [shapeCode] at h
    | node v l' r' =>
      cases v
      simp only [shapeCode, List.cons_append, List.cons.injEq, true_and,
        List.append_assoc] at h
      obtain ⟨rfl, hright⟩ := hl l' _ _ h
      obtain ⟨rfl, rfl⟩ := hr r' _ _ hright
      exact ⟨rfl, rfl⟩

/-- A bounded dyadic partition shape fits into a fixed-length preorder code.
Padding preserves injectivity because a complete tree code consumes its own prefix. -/
theorem bounded_tree_count (k : ℕ) :
    ∃ n ≤ 2^(2*k+1), Nonempty ({t : Tree Unit // t.numNodes ≤ k} ↪ Fin n) := by
  let encode (t : {t : Tree Unit // t.numNodes ≤ k}) : List.Vector Bool (2*k+1) :=
    ⟨shapeCode t.val ++ List.replicate (2*k+1-(shapeCode t.val).length) false, by
      simp only [List.length_append, List.length_replicate, shapeCode_length]
      have := t.property
      omega⟩
  have hinj : Function.Injective encode := by
    intro t s h
    apply Subtype.ext
    exact (shapeCode_unique t.val s.val _ _ (congrArg Subtype.val h)).1
  refine ⟨Fintype.card (List.Vector Bool (2*k+1)), ?_,
    ⟨(⟨encode, hinj⟩ : _ ↪ _).trans (Fintype.equivFin _).toEmbedding⟩⟩
  simp [card_vector]

theorem monotone_grid_count (k m : ℕ) :
    Fintype.card {f : Fin k → Fin m // Monotone f} ≤ 2^(k+m) := by
  classical
  let T := {f : Fin k → Fin m // Monotone f}
  let shift (f : T) (i : Fin k) : Fin (k+m) :=
    ⟨i.val + (f.val i).val, by have := i.isLt; have := (f.val i).isLt; omega⟩
  have hm (f : T) : StrictMono (shift f) := by
    intro i j hij
    have h := f.property hij.le
    change (i:ℕ) + (f.val i).val < (j:ℕ) + (f.val j).val
    exact Nat.add_lt_add_of_lt_of_le hij h
  let encode (f : T) : Finset (Fin (k+m)) := Finset.univ.image (shift f)
  have hinj : Function.Injective encode := by
    intro f g h
    have hrange : Set.range (shift f) = Set.range (shift g) := by
      simpa [encode] using congrArg (fun s : Finset (Fin (k+m)) => (s : Set (Fin (k+m)))) h
    have heq : shift f = shift g := ((hm f).range_inj (hm g)).mp hrange
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val (congrFun heq i))
  simpa using Fintype.card_le_of_injective encode hinj

/-- The full combinatorial code consists of one shape and two monotone
grid words. Shorter words can use terminal padding at the top grid level. -/
theorem bracket_code_count (k m : ℕ) :
    let G := {f : Fin k → Fin m // Monotone f}
    ∃ n ≤ 2^(2*k+1+2*(k+m)),
      Nonempty (({t : Tree Unit // t.numNodes ≤ k} × G × G) ↪ Fin n) := by
  classical
  dsimp only
  obtain ⟨s, hs, ⟨shape⟩⟩ := bounded_tree_count k
  let G := {f : Fin k → Fin m // Monotone f}
  let words := Fin s × G × G
  refine ⟨Fintype.card words, ?_,
    ⟨(shape.prodMap (Function.Embedding.refl (G × G))).trans
      (Fintype.equivFin words).toEmbedding⟩⟩
  have hg : Fintype.card G ≤ 2^(k+m) := monotone_grid_count k m
  have hpow : (2:ℕ)^(2*k+1) * (2^(k+m) * 2^(k+m)) = 2^(2*k+1+2*(k+m)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  simpa [words, hpow] using Nat.mul_le_mul hs (Nat.mul_le_mul hg hg)

theorem gap_integral {w : ℝ → ℝ} {e : ℝ}
    (he : 0 < e) (he' : e ≤ 1)
    (hnear : IntervalIntegrable w volume 0 e) (hfar : IntervalIntegrable w volume e 1)
    (hs : ∀ d ∈ Icc 0 e, w d ≤ 2*e)
    (hl : ∀ d ∈ Icc e 1, w d ≤ 4*e^2/d) :
    (∫ d in (0:ℝ)..1, w d) ≤ e^2 * (2+4*Real.log (1/e)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hnear hfar]
  have hinv : IntervalIntegrable (fun d : ℝ => d⁻¹) volume e 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le he']
    apply continuousOn_id.inv₀
    intro x hx
    exact (he.trans_le hx.1).ne'
  have h₁ := intervalIntegral.integral_mono_on he.le hnear
    (intervalIntegrable_const (c := 2*e)) hs
  have h₂ := intervalIntegral.integral_mono_on he' hfar (hinv.const_mul (4*e^2))
    (fun d hd => by simpa [div_eq_mul_inv] using hl d hd)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos he zero_lt_one] at h₂
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h₁
  linarith [add_le_add h₁ h₂]

/-- Invert the middle-mark width estimate at a target root width. The
factor that multiplies inverse width in the entropy bound is explicit. -/
theorem middle_mark_resolution {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hL : 1 ≤ Real.log (4/η)) :
    let L := Real.log (4/η)
    let e := η/(4*Real.sqrt L)
    0 < e ∧ e ≤ 1 ∧ e^2*(2+4*Real.log (1/e)) ≤ η^2 ∧
      1/e = 4*Real.sqrt L/η := by
  dsimp only
  let L := Real.log (4/η)
  let s := Real.sqrt L
  let e := η/(4*s)
  change 1 ≤ L at hL
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hs : 0 < s := Real.sqrt_pos.2 hL₀
  have hs₁ : 1 ≤ s := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ s := Real.sqrt_le_sqrt hL
  have hs₂ : s^2 = L := Real.sq_sqrt hL₀.le
  have he : 0 < e := div_pos hη (by positivity)
  have he₁ : e ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hinv : 1/e = 4*s/η := by dsimp [e]; field_simp
  have hlog : Real.log (1/e) ≤ L + L/2 := by
    rw [hinv, show 4*s/η = (4/η)*s by ring,
      Real.log_mul (by positivity : (4/η:ℝ) ≠ 0) hs.ne']
    have hlogs : 2*Real.log s = Real.log L := by rw [← hs₂, Real.log_pow]; norm_num
    have hb := Real.log_le_sub_one_of_pos hL₀
    change L + Real.log s ≤ L + L/2
    linarith only [hlogs, hb]
  change 0 < e ∧ e ≤ 1 ∧ e^2*(2+4*Real.log (1/e)) ≤ η^2 ∧ 1/e = 4*s/η
  refine ⟨he, he₁, ?_, hinv⟩
  calc
    _ ≤ e^2*(16*L) := mul_le_mul_of_nonneg_left (by linarith only [hL, hlog]) (sq_nonneg _)
    _ = η^2 := by
      rw [← hs₂]
      dsimp [e]
      field_simp
      ring

/-- A power envelope for the truncated entropy integral. The logarithm is
bounded using log t ≤ t−1, and the resulting integrable power is u^(−3/4). -/
theorem entropy_integral {H : ℝ → ℝ} {a R C E : ℝ}
    (ha : 0 < a) (haR : a ≤ R) (hC : 0 < C) (hE : 0 ≤ E)
    (hlog : 1 ≤ Real.log (C/R))
    (hint : IntervalIntegrable (fun u => Real.sqrt (H u)) volume a R)
    (h : ∀ u ∈ Icc a R, Real.sqrt (H u) ≤
        E*u^(-1/2:ℝ)*(Real.log (C/u))^(1/4:ℝ)) :
    (∫ u in a..R, Real.sqrt (H u)) ≤ 4*E*R^(1/2:ℝ)*(Real.log (C/R))^(1/4:ℝ) := by
  let L := Real.log (C/R)
  let B := E*(L*R)^(1/4:ℝ)
  have hR : 0 < R := ha.trans_le haR
  have hL : 0 ≤ L := by linarith
  have hB : 0 ≤ B := by positivity
  have hp : IntervalIntegrable (fun u : ℝ => u^(-3/4:ℝ)) volume a R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le haR]
    apply continuousOn_id.rpow_const
    intro x hx
    exact Or.inl (ha.trans_le hx.1).ne'
  have hcomp (u : ℝ) (hu : u ∈ Icc a R) :
      Real.sqrt (H u) ≤ B*u^(-3/4:ℝ) := by
    have hu₀ := ha.trans_le hu.1
    have ht : 1 ≤ R/u := (le_div_iff₀ hu₀).2 (by simpa using hu.2)
    have hlog' : Real.log (C/u) ≤ L*(R/u) := by
      rw [show C/u = (C/R)*(R/u) by field_simp, Real.log_mul
        (div_pos hC hR).ne' (div_pos hR hu₀).ne']
      have hm := mul_nonneg (show 0 ≤ L-1 by linarith) (sub_nonneg.mpr ht)
      have hh := Real.log_le_sub_one_of_pos (div_pos hR hu₀)
      change L + Real.log (R/u) ≤ L*(R/u)
      nlinarith
    have hL' : 0 ≤ Real.log (C/u) := by
      rw [show C/u = (C/R)*(R/u) by field_simp,
        Real.log_mul (div_pos hC hR).ne' (div_pos hR hu₀).ne']
      exact add_nonneg hL (Real.log_nonneg ht)
    calc
      _ ≤ _ := h u hu
      _ ≤ E*u^(-1/2:ℝ)*(L*(R/u))^(1/4:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL' hlog' (by norm_num)) (by positivity)
      _ = _ := by
        rw [show L*(R/u) = (L*R)*u⁻¹ by ring, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow hu₀.le, ← Real.rpow_neg hu₀.le]
        dsimp [B]
        rw [show (-3/4:ℝ) = -1/2 + -(1/4) by norm_num, Real.rpow_add hu₀]
        ring
  calc
    _ ≤ ∫ u in a..R, B*u^(-3/4:ℝ) :=
      intervalIntegral.integral_mono_on haR hint (hp.const_mul B) hcomp
    _ = B*((R^(1/4:ℝ)-a^(1/4:ℝ))/(1/4)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
      norm_num
    _ ≤ 4*B*R^(1/4:ℝ) := by
      have hm := mul_nonneg hB (Real.rpow_nonneg ha.le (1/4))
      linarith
    _ = _ := by
      dsimp [B]
      rw [Real.mul_rpow hL hR.le, show (1/2:ℝ) = 1/4+1/4 by norm_num, Real.rpow_add hR]
      ring

/-- Squaring the 3/2-power shell comparison gives the manuscript's
n⁻¹/³ (log n)¹/⁶ initial scale, up to constants. -/
theorem preliminary_rate_balance {n L d : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hd : 0 < d) (h : n^(-1/3:ℝ)*L^(1/6:ℝ) ≤ d) :
    d^(1/2:ℝ)*L^(1/4:ℝ) ≤ Real.sqrt n*d^2 := by
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ n^(-1/3:ℝ)*L^(1/6:ℝ)) h 3
  rw [mul_pow, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hL.le] at hc
  norm_num at hc
  rw [Real.rpow_neg_one] at hc
  have hc' : L^(1/2:ℝ) ≤ n*d^3 := by
    rw [inv_mul_eq_div] at hc
    exact (div_le_iff₀ hn).1 hc |>.trans_eq (mul_comm _ _)
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  rw [← pow_two, ← pow_two, mul_pow, mul_pow, Real.sq_sqrt hn.le,
    ← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hL.le]
  norm_num
  calc
    d*L^(1/2:ℝ) ≤ d*(n*d^3) := mul_le_mul_of_nonneg_left hc' hd.le
    _ = _ := by ring

end GW.LEANPRE
