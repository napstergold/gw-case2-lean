import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The deterministic comparison of the GW manuscript, including both forms of (15). -/

namespace GW.LeanHalv

open Finset Set

noncomputable def damping (x ρ v : ℝ) : ℝ :=
  Real.exp (-(max (v - x) 0) / ρ)

noncomputable def psi (x ρ η v : ℝ) : ℝ :=
  max (damping x ρ v - η) 0

theorem psi_nonneg (x ρ η v : ℝ) : 0 ≤ psi x ρ η v := le_max_right _ _

theorem psi_plateau {x ρ η v : ℝ} (hv : v ≤ x) (hη : η ≤ 1) :
    psi x ρ η v = 1 - η := by
  simp [psi, damping, max_eq_right (sub_nonpos.mpr hv), max_eq_left (sub_nonneg.mpr hη)]

theorem damping_antitone {x ρ : ℝ} (hρ : 0 < ρ) : Antitone (damping x ρ) := by
  intro a b hab
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg (max_le_max (by linarith) le_rfl)) hρ.le

/-- The clipping cutoff is exactly x + ρ log(1/η) when 0 < η < 1. -/
theorem psi_zero_of_cutoff {x ρ η v : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hv : x - ρ * Real.log η ≤ v) : psi x ρ η v = 0 := by
  have hvx : x ≤ v := by
    have hlog := Real.log_nonpos hη.le hη1
    linarith [mul_nonpos_of_nonneg_of_nonpos hρ.le hlog]
  unfold psi damping
  rw [max_eq_left (sub_nonneg.mpr hvx)]
  apply max_eq_right
  apply sub_nonpos.mpr
  rw [← Real.exp_log hη, Real.exp_le_exp, div_le_iff₀ hρ]
  nlinarith only [hv]

theorem psi_antitone {x ρ η : ℝ} (hρ : 0 < ρ) : Antitone (psi x ρ η) :=
  fun _ _ hab => max_le_max (sub_le_sub_right (damping_antitone hρ hab) _) le_rfl

theorem damping_le_one {x ρ v : ℝ} (hρ : 0 < ρ) : damping x ρ v ≤ 1 := by
  unfold damping
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_right _ _)) hρ.le)

theorem damping_le_psi_add (x ρ η v : ℝ) : damping x ρ v ≤ psi x ρ η v + η := by
  unfold psi
  linarith [le_max_left (damping x ρ v - η) 0]

theorem psi_le_damping {x ρ η v : ℝ} (hη : 0 ≤ η) : psi x ρ η v ≤ damping x ρ v := by
  exact max_le (by linarith) (Real.exp_pos _).le

/-- A local Lipschitz estimate using the exponential at the smaller level. -/
theorem psi_sub_le {x ρ η a b : ℝ} (hρ : 0 < ρ) (hab : a ≤ b) :
    psi x ρ η a - psi x ρ η b ≤ damping x ρ a * ((b - a) / ρ) := by
  have hmax : max (b - x) 0 ≤ max (a - x) 0 + (b - a) := by
    apply max_le
    · linarith [le_max_left (a - x) 0]
    · linarith [le_max_right (a - x) 0]
  have he : damping x ρ a * Real.exp (-(b - a) / ρ) ≤ damping x ρ b := by
    unfold damping
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hρ.le
  have hlin : 1 - (b - a) / ρ ≤ Real.exp (-(b - a) / ρ) := by
    simpa only [neg_div, sub_eq_add_neg, add_comm] using
      (Real.add_one_le_exp (-(b - a) / ρ))
  have hp : 0 ≤ damping x ρ a := (Real.exp_pos _).le
  have h := (mul_le_mul_of_nonneg_left hlin hp).trans he
  have hdiff : damping x ρ a - damping x ρ b ≤ damping x ρ a * ((b - a) / ρ) := by
    linarith only [h, mul_sub (damping x ρ a) 1 ((b - a) / ρ), mul_one (damping x ρ a)]
  by_cases ha : damping x ρ a - η ≤ 0
  · rw [psi, max_eq_right ha]
    exact (sub_nonpos.mpr (psi_nonneg ..)).trans (mul_nonneg hp (div_nonneg (sub_nonneg.mpr hab) hρ.le))
  · have hb := damping_le_psi_add x ρ η b
    rw [psi, max_eq_left (le_of_lt (lt_of_not_ge ha))]
    linarith

theorem psi_sub_le_global {x ρ η a b : ℝ} (hρ : 0 < ρ) (hab : a ≤ b) :
    psi x ρ η a - psi x ρ η b ≤ (b - a) / ρ :=
  (psi_sub_le hρ hab).trans (mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr hab) hρ.le) (damping_le_one hρ))

/-- Both discarded-middle penalties hold for every strictly positive fitted gap. -/
theorem discarded_middle {x ρ η a b : ℝ} (hρ : 0 < ρ) (hab : a < b) :
    -(1 / ρ) ≤ (psi x ρ η b - psi x ρ η a) / (b - a) ∧
    -((psi x ρ η a + η) / ρ) ≤ (psi x ρ η b - psi x ρ η a) / (b - a) := by
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
    have := psi_sub_le_global (x := x) (η := η) hρ hab.le
    linarith only [this, show -(1 / ρ) * (b - a) = -((b - a) / ρ) by ring]
  · apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
    have := (psi_sub_le (x := x) (η := η) hρ hab.le).trans
      (mul_le_mul_of_nonneg_right (damping_le_psi_add x ρ η a) (div_nonneg (sub_nonneg.mpr hab.le) hρ.le))
    linarith only [this, show -((psi x ρ η a + η) / ρ) * (b - a) =
      -( (psi x ρ η a + η) * ((b - a) / ρ)) by ring]

theorem monotone_level_update {x ρ η θ : ℝ} (hρ : 0 < ρ) (hθ : 0 ≤ θ)
    (hθρ : θ ≤ ρ) : Monotone (fun v => v + θ * psi x ρ η v) := by
  intro a b hab
  have h := mul_le_mul_of_nonneg_left (psi_sub_le_global (x := x) (η := η) hρ hab) hθ
  have hb := mul_le_mul_of_nonneg_right hθρ (div_nonneg (sub_nonneg.mpr hab) hρ.le)
  have hr : ρ * ((b - a) / ρ) = b - a := by field_simp
  change a + θ * psi x ρ η a ≤ b + θ * psi x ρ η b
  linarith only [h, hb, hr, mul_sub θ (psi x ρ η a) (psi x ρ η b)]

theorem strict_level_update {x ρ η θ : ℝ} (hρ : 0 < ρ) (hθ : 0 ≤ θ)
    (hθρ : θ < ρ) : StrictMono (fun v => v + θ * psi x ρ η v) := by
  intro a b hab
  have h := mul_le_mul_of_nonneg_left (psi_sub_le_global (x := x) (η := η) hρ hab.le) hθ
  have hb := mul_lt_mul_of_pos_right hθρ (div_pos (sub_pos.mpr hab) hρ)
  have hr : ρ * ((b - a) / ρ) = b - a := by field_simp
  change a + θ * psi x ρ η a < b + θ * psi x ρ η b
  linarith only [h, hb, hr, mul_sub θ (psi x ρ η a) (psi x ρ η b)]

noncomputable def direction (F : ℝ → ℝ) (tL x ρ η t : ℝ) : ℝ :=
  if tL ≤ t then psi x ρ η (F t) else 0

theorem feasible_update {F : ℝ → ℝ} {tL x ρ η θ : ℝ} (hF : Monotone F)
    (hunit : ∀ t, F t ∈ Icc (0 : ℝ) 1) (hρ : 0 < ρ) (hθ : 0 ≤ θ)
    (hθρ : θ ≤ ρ) (hstop : psi x ρ η 1 = 0) :
    Monotone (fun t => F t + θ * direction F tL x ρ η t) ∧
      ∀ t, F t + θ * direction F tL x ρ η t ∈ Icc (0 : ℝ) 1 := by
  have hmono := monotone_level_update (x := x) (η := η) hρ hθ hθρ
  constructor
  · intro a b hab
    by_cases ha : tL ≤ a
    · simpa only [direction, if_pos ha, if_pos (ha.trans hab)] using hmono (hF hab)
    · simp only [direction, if_neg ha, mul_zero, add_zero]
      exact (hF hab).trans (le_add_of_nonneg_right
        (mul_nonneg hθ (by split_ifs <;> first | exact psi_nonneg .. | exact le_rfl)))
  · intro t
    by_cases ht : tL ≤ t
    · simp only [direction, if_pos ht, Set.mem_Icc]
      refine ⟨(hunit t).1.trans (le_add_of_nonneg_right (mul_nonneg hθ (psi_nonneg ..))), ?_⟩
      simpa [hstop] using hmono (hunit t).2
    · simpa [direction, ht] using hunit t

theorem direction_zero_right {F : ℝ → ℝ} {tL tR t x ρ η : ℝ}
    (hF : Monotone F) (hρ : 0 < ρ) (ht : tR ≤ t) (hstop : psi x ρ η (F tR) = 0) :
    direction F tL x ρ η t = 0 := by
  have hs := le_antisymm ((psi_antitone hρ (hF ht)).trans_eq hstop) (psi_nonneg ..)
  simp [direction, hs]

/-- A negative discarded-middle contribution must have an active lower
endpoint. If the lower endpoint is active, the same two divided-difference
bounds hold even when the upper endpoint is past the clipping cutoff. -/
theorem discarded_direction {F : ℝ → ℝ} {tL x ρ η a b : ℝ} (hρ : 0 < ρ)
    (hab : a ≤ b) (hgap : F a < F b) :
    (a < tL → 0 ≤ (direction F tL x ρ η b - direction F tL x ρ η a) / (F b - F a)) ∧
    (tL ≤ a →
      -(1 / ρ) ≤ (direction F tL x ρ η b - direction F tL x ρ η a) / (F b - F a) ∧
      -((psi x ρ η (F a) + η) / ρ) ≤
        (direction F tL x ρ η b - direction F tL x ρ η a) / (F b - F a)) := by
  constructor
  · intro ha
    have hz : direction F tL x ρ η a = 0 := if_neg (not_le.mpr ha)
    rw [hz, sub_zero]
    apply div_nonneg _ (sub_pos.mpr hgap).le
    unfold direction
    split_ifs <;> first | exact psi_nonneg .. | exact le_rfl
  · intro ha
    simpa only [direction, if_pos ha, if_pos (ha.trans hab)] using
      discarded_middle (x := x) (η := η) hρ hgap

/-- Comparison of a retained term against the test level. The score is antitone,
and its derivative on the intervening segment is bounded by the envelope H. -/
theorem retained_score {g g' : ℝ → ℝ} {x ρ η v w H : ℝ} (hρ : 0 < ρ)
    (hη : 0 ≤ η) (hx : x < w) (hH : 0 ≤ H)
    (hanti : AntitoneOn g (uIcc w v))
    (hd : ∀ u ∈ uIcc w v, HasDerivWithinAt g (g' u) (uIcc w v) u)
    (hbound : ∀ u ∈ uIcc w v, |g' u| ≤ H) :
    psi x ρ η v * g w - ρ * H * Real.exp (-(w - x) / ρ) ≤ psi x ρ η v * g v := by
  rcases le_or_gt v w with hv | hv
  · have h := mul_le_mul_of_nonneg_left (hanti (right_mem_uIcc) (left_mem_uIcc) hv)
      (psi_nonneg x ρ η v)
    exact (sub_le_self _ (by positivity)).trans h
  · have hdiff := (convex_uIcc w v).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (by simpa only [Real.norm_eq_abs] using hbound) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hv)] at hdiff
    have hgap : g w - g v ≤ H * (v - w) := (neg_le_abs _).trans' (by linarith) |>.trans hdiff
    have hsmall : ((v - w) / ρ) * Real.exp (-(v - w) / ρ) ≤ 1 := by
      calc
        _ ≤ Real.exp ((v - w) / ρ) * Real.exp (-(v - w) / ρ) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((v - w) / ρ)])
            (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
    have hexp : damping x ρ v =
        Real.exp (-(w - x) / ρ) * Real.exp (-(v - w) / ρ) := by
      unfold damping
      rw [max_eq_left (by linarith : 0 ≤ v - x), ← Real.exp_add, ← add_div]
      congr 1
      ring
    have hpen : damping x ρ v * (H * (v - w)) ≤
        ρ * H * Real.exp (-(w - x) / ρ) := by
      rw [hexp]
      calc
        _ = (ρ * H * Real.exp (-(w - x) / ρ)) *
            (((v - w) / ρ) * Real.exp (-(v - w) / ρ)) := by field_simp; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall
    have hweighted := (mul_le_mul_of_nonneg_left hgap (psi_nonneg x ρ η v)).trans
      ((mul_le_mul_of_nonneg_right (psi_le_damping hη) (mul_nonneg hH (sub_nonneg.mpr hv.le))).trans hpen)
    linarith only [hweighted, mul_sub (psi x ρ η v) (g w) (g v)]

/-- Optimality along an admissible finite likelihood path. Each observed
probability is affine under a perturbation of its fitted levels. -/
theorem loglik_derivative_nonpos {n : ℕ} {p d : ℕ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hp : ∀ i ∈ range n, 0 < p i)
    (hmax : ∀ θ ∈ Ico 0 ρ,
      (∑ i ∈ range n, Real.log (p i + θ * d i)) ≤ ∑ i ∈ range n, Real.log (p i)) :
    ∑ i ∈ range n, d i / p i ≤ 0 := by
  have hd : HasDerivAt (fun θ : ℝ => ∑ i ∈ range n, Real.log (p i + θ * d i))
      (∑ i ∈ range n, d i / p i) 0 := by
    apply HasDerivAt.sum
    intro i hi
    have h := (hasDerivAt_const (0 : ℝ) (p i)).add ((hasDerivAt_id (0 : ℝ)).mul_const (d i))
    simpa [div_eq_mul_inv, mul_comm] using h.log (by simpa using (hp i hi).ne')
  have hl : IsLocalMaxOn (fun θ : ℝ => ∑ i ∈ range n, Real.log (p i + θ * d i))
      (Ico 0 ρ) 0 := by
    apply IsMaxOn.localize
    apply isMaxOn_iff.mpr
    intro θ hθ
    simpa using hmax θ hθ
  have hseg : segment ℝ (0 : ℝ) (0 + ρ / 2) ⊆ Ico 0 ρ := by
    rw [zero_add, segment_eq_Icc (by positivity : 0 ≤ ρ / 2)]
    exact fun _ ht => ⟨ht.1, ht.2.trans_lt (by linarith)⟩
  have hc := mem_posTangentConeAt_of_segment_subset hseg
  have hh := hl.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hc
  have : (ρ / 2) * (∑ i ∈ range n, d i / p i) ≤ 0 := by simpa [mul_comm] using hh
  exact nonpos_of_mul_nonpos_right this (by positivity)

noncomputable def «prefix» (s : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, s i

private theorem sum_weight_diffs (w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (w (i + 1) - w i)) = w n - w 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- Finite layer cake via Abel summation. Equal-coordinate jumps may be
grouped before indexing. A zero-score jump at the plateau endpoint
ensures a nonempty plateau even if there were no visits there. -/
theorem weighted_prefix_lower {n k : ℕ} {w s : ℕ → ℝ} {c m : ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hw : Antitone w) (hnonneg : ∀ i, 0 ≤ w i)
    (hplateau : ∀ i < k, w i = c) (hprefix : ∀ j, k ≤ j → j ≤ n → m ≤ «prefix» s j) :
    c * m ≤ ∑ i ∈ range n, w i * s i := by
  calc
    c * m ≤ w (n - 1) * «prefix» s n -
        ∑ i ∈ range (n - 1), (w (i + 1) - w i) * «prefix» s (i + 1) := ?_
    _ = ∑ i ∈ range n, w i * s i := by
      simpa only [«prefix», smul_eq_mul] using (sum_range_by_parts w s n).symm
  have hlast := mul_le_mul_of_nonneg_left (hprefix n hkn le_rfl) (hnonneg (n - 1))
  have hterms : ∑ i ∈ range (n - 1), (w (i + 1) - w i) * «prefix» s (i + 1) ≤
      ∑ i ∈ range (n - 1), (w (i + 1) - w i) * m := by
    apply sum_le_sum
    intro i hi
    by_cases h : k ≤ i + 1
    · exact mul_le_mul_of_nonpos_left (hprefix _ h (by have := mem_range.mp hi; omega))
        (sub_nonpos.mpr (hw (Nat.le_succ i)))
    · simp [hplateau (i + 1) (by omega), hplateau i (by omega)]
  rw [← sum_mul, sum_weight_diffs, hplateau 0 hk] at hterms
  rw [sub_mul] at hterms
  linarith only [hlast, hterms]

/-- Both display (15) bounds, summed over finite coordinate buckets.
Here B is the retained score at the test level with the fitted exterior,
P its replacement penalty, N the
number of discarded middle marks, and S the fitted directional score. -/
theorem directional_bounds {n : ℕ} {w B P N S : ℕ → ℝ} {ρ η : ℝ}
    (hplain : ∀ i ∈ range n, w i * B i - P i - N i / ρ ≤ S i)
    (hweighted : ∀ i ∈ range n, w i * B i - P i - (w i + η) * (N i / ρ) ≤ S i) :
    (∑ i ∈ range n, w i * B i) - «prefix» P n - «prefix» N n / ρ ≤ «prefix» S n ∧
    (∑ i ∈ range n, w i * (B i - N i / ρ)) -
      «prefix» P n - η * («prefix» N n / ρ) ≤ «prefix» S n := by
  constructor
  · simpa only [«prefix», sum_sub_distrib, sum_div] using sum_le_sum hplain
  · have h := sum_le_sum hweighted
    simp only [add_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_div] at h
    simp only [«prefix», mul_sub, sum_sub_distrib]
    linarith only [h]

/-- The two applications use the raw and the count-corrected score. -/
theorem strict_of_prefix_event {n k : ℕ} {F B : ℕ → ℝ} {x ρ η D P S : ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hF : Monotone F) (hρ : 0 < ρ) (hη : η ≤ 1)
    (hprefix : ∀ j, k ≤ j → j ≤ n → D ≤ «prefix» B j)
    (hmargin : P < (1 - η) * D)
    (hbound : (∑ i ∈ range n, psi x ρ η (F i) * B i) - P ≤ S) (hopt : S ≤ 0) :
    x < F (k - 1) := by
  by_contra! h
  have hw := (psi_antitone (x := x) (η := η) hρ).comp_monotone hF
  have hplateau : ∀ i < k, psi x ρ η (F i) = 1 - η := fun i hi =>
    psi_plateau ((hF (show i ≤ k - 1 by omega)).trans h) hη
  have hsum := weighted_prefix_lower hk hkn hw (fun i => psi_nonneg x ρ η (F i))
    hplateau hprefix
  simp only [Function.comp_apply] at hsum
  linarith only [hmargin, hsum, hbound, hopt]

/-- The two strict one-sided conclusions from (15), using a common fitted
directional sum. A probability event may supply either prefix margin. -/
theorem strict_from_directional_bounds {n k : ℕ} {F B P N S : ℕ → ℝ} {x ρ η D : ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hF : Monotone F) (hρ : 0 < ρ) (hη : η ≤ 1)
    (hplain : ∀ i ∈ range n, psi x ρ η (F i) * B i - P i - N i / ρ ≤ S i)
    (hweighted : ∀ i ∈ range n, psi x ρ η (F i) * B i - P i -
      (psi x ρ η (F i) + η) * (N i / ρ) ≤ S i)
    (hopt : «prefix» S n ≤ 0)
    (event : ((∀ j, k ≤ j → j ≤ n → D ≤ «prefix» B j) ∧
         «prefix» P n + «prefix» N n / ρ < (1 - η) * D) ∨
       ((∀ j, k ≤ j → j ≤ n → D ≤ «prefix» (fun i => B i - N i / ρ) j) ∧
         «prefix» P n + η * («prefix» N n / ρ) < (1 - η) * D)) :
    x < F (k - 1) := by
  obtain ⟨h₁, h₂⟩ := directional_bounds hplain hweighted
  rcases event with ⟨hp, hm⟩ | ⟨hp, hm⟩
  · exact strict_of_prefix_event hk hkn hF hρ hη hp hm (by linarith only [h₁]) hopt
  · exact strict_of_prefix_event hk hkn hF hρ hη hp hm (by linarith only [h₂]) hopt

/-- The point-value reversal, needed even when the fit has jumps. -/
theorem reflection {F : ℝ → ℝ} (hF : Monotone F) :
    Monotone (fun t => 1 - F (1 - t)) ∧
      (∀ t u, (1 - F t) - (1 - F u) = F u - F t) ∧
      ∀ t, 1 - F (1 - (1 - t)) = 1 - F t := by
  refine ⟨?_, fun t u => by ring, fun t => by rw [show 1 - (1 - t) = t by ring]⟩
  intro a b hab
  exact sub_le_sub_left (hF (sub_le_sub_left hab 1)) 1

/-- Proposition 11 on the right comparison event and its reflected counterpart.
The interface preserves point values at the two deterministic boundaries. -/
theorem strict_window_boundaries {F : ℝ → ℝ} {a b x : ℝ}
    (right : F b ≤ x → False) (reflected : 1 - F a ≤ 1 - x → False) :
    F a < x ∧ x < F b := by
  constructor
  · by_contra! h
    exact reflected (by linarith)
  · exact lt_of_not_ge right

/-- Both sides of the single-scale comparison, after (15) in each orientation. -/
theorem single_scale_error {F : ℝ → ℝ} {y Δ : ℝ}
    (right : y - Δ / 4 < F y) (reflected : (1 - y) - Δ / 4 < 1 - F y) :
    |F y - y| < Δ / 4 := by
  rw [abs_lt]
  constructor <;> linarith

end GW.LeanHalv
