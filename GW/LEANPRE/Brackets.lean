import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Deterministic bracketing estimates for the midpoint likelihood in Lemma 1. -/

open MeasureTheory
open scoped ENNReal

open scoped BigOperators
namespace GW.LEANPRE

noncomputable section

def midpointRoot (p q : ℝ) : ℝ := Real.sqrt ((p + q) / 2)

theorem sqrt_width_sq (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (Real.sqrt b - Real.sqrt a)^2 ≤ b - a := by
  have hb := ha.trans hab
  have hdiff := sub_nonneg.mpr (Real.sqrt_le_sqrt hab)
  have hprod := mul_nonneg (Real.sqrt_nonneg a) hdiff
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

theorem middle_midpoint_bracket {lt ft ut lu fu uu d : ℝ}
    (ht₁ : lt ≤ ft) (ht₂ : ft ≤ ut) (hu₁ : lu ≤ fu) (hu₂ : fu ≤ uu)
    (hf : ft ≤ fu) (hd : 0 < d) :
    let low := max 0 (lu - ut)
    let high := uu - lt
    let width := (ut - lt) + (uu - lu)
    midpointRoot low d ≤ midpointRoot (fu - ft) d ∧
    midpointRoot (fu - ft) d ≤ midpointRoot high d ∧
    (midpointRoot high d - midpointRoot low d)^2 ≤ min width (width^2 / d) := by
  dsimp
  let a := max 0 (lu - ut)
  let b := uu - lt
  let w := (ut - lt) + (uu - lu)
  have ha : 0 ≤ a := le_max_left _ _
  have hp : a ≤ fu - ft := max_le (sub_nonneg.mpr hf) (by linarith)
  have hb : fu - ft ≤ b := by dsimp [b]; linarith
  have hab := hp.trans hb
  have hw : b - a ≤ w := by
    have := le_max_right (0 : ℝ) (lu - ut)
    dsimp [a, b, w]; linarith
  change midpointRoot a d ≤ _ ∧ _ ≤ midpointRoot b d ∧ _
  refine ⟨Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith), ?_⟩
  let U := midpointRoot b d
  let V := midpointRoot a d
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hba : 0 ≤ b := ha.trans hab
  have hUsq : U^2 = (b + d)/2 := Real.sq_sqrt (by positivity)
  have hVsq : V^2 = (a + d)/2 := Real.sq_sqrt (by positivity)
  have hdiff : 0 ≤ U-V := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hrat : (U-V)*(U+V) = (b-a)/2 := by linear_combination hUsq - hVsq
  have hden : d / 2 ≤ (U+V)^2 := by nlinarith [mul_nonneg hU hV, sq_nonneg V]
  have hnum : (b-a)^2 ≤ w^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hab) hw _
  change (U-V)^2 ≤ min w (w^2/d)
  apply le_min
  · have hs := sqrt_width_sq ((a+d)/2) ((b+d)/2) (by positivity) (by linarith)
    change (U - V)^2 ≤ (b+d)/2 - (a+d)/2 at hs
    calc
      _ ≤ (b-a)/2 := hs.trans_eq (by ring)
      _ ≤ b-a := half_le_self (sub_nonneg.mpr hab)
      _ ≤ w := hw
  · apply (le_div_iff₀ hd).2
    have hm := mul_le_mul_of_nonneg_left hden (sq_nonneg (U-V))
    have hs : (U-V)^2*(U+V)^2 = ((b-a)/2)^2 := by
      rw [← mul_pow, hrat]
    calc
      (U-V)^2*d = 2*((U-V)^2*(d/2)) := by ring
      _ ≤ 2*((b-a)/2)^2 := mul_le_mul_of_nonneg_left (hm.trans_eq hs) (by norm_num)
      _ = (b-a)^2/2 := by ring
      _ ≤ (b-a)^2 := half_le_self (sq_nonneg _)
      _ ≤ w^2 := hnum

theorem tail_midpoint_width {a b q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 ≤ q) :
    midpointRoot (a^2) q ≤ midpointRoot (b^2) q ∧
    (midpointRoot (b^2) q - midpointRoot (a^2) q)^2 ≤ (b-a)^2 := by
  have hb := ha.trans hab
  have hs := pow_le_pow_left₀ ha hab 2
  let U := midpointRoot (b^2) q
  let V := midpointRoot (a^2) q
  have hUV : V ≤ U := Real.sqrt_le_sqrt (by linarith)
  refine ⟨hUV, ?_⟩
  change (U-V)^2 ≤ (b-a)^2
  have hu : U^2 = (b^2+q)/2 := Real.sq_sqrt (by positivity)
  have hv : V^2 = (a^2+q)/2 := Real.sq_sqrt (by positivity)
  have hu' : 0 ≤ U := Real.sqrt_nonneg _
  have hv' : 0 ≤ V := Real.sqrt_nonneg _
  have huv : a*b ≤ 2*(U*V) := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    simp only [← pow_two]
    calc
      (a*b)^2 = a^2*b^2 := by ring
      _ ≤ (a^2+q)*(b^2+q) :=
        mul_le_mul (by linarith) (by linarith) (sq_nonneg b) (by positivity)
      _ = (2*(U*V))^2 := by rw [show (2*(U*V))^2 = 4*V^2*U^2 by ring, hu, hv]; ring
  nlinarith [sq_nonneg (b-a)]

theorem clip_width {a b c : ℝ} (hab : a ≤ b) :
    0 ≤ max c b - max c a ∧ max c b - max c a ≤ b-a := by
  constructor
  · exact sub_nonneg.mpr (max_le_max_left c hab)
  · rcases le_total c b with h | h
    · rw [max_eq_right h]
      linarith [le_max_right c a]
    · have h' := hab.trans h
      rw [max_eq_left h, max_eq_left h']
      linarith

/-- Scalar Bernstein-width inequality used before integration against the true law. -/
theorem bernstein_log_width {z : ℝ} (hz : 1 ≤ z) :
    2 * (Real.exp (Real.log z) - 1 - Real.log z) ≤ (z-1)^2 := by
  have hp : 0 < z := by linarith
  rw [Real.exp_log hp]
  have derivAt (x : ℝ) (hx : x ≠ 0) :
      HasDerivAt (fun x : ℝ => (x-1)^2 - 2*(x-1-Real.log x))
        (2 * (x-1) - 2 * (1-x⁻¹)) x := by
    have hlin : HasDerivAt (fun x : ℝ => x-1) 1 x := (hasDerivAt_id x).sub_const 1
    simpa using (hlin.pow 2).sub ((hlin.sub (Real.hasDerivAt_log hx)).const_mul 2)
  have hmono : MonotoneOn (fun x : ℝ => (x-1)^2 - 2*(x-1-Real.log x))
      (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · apply continuousOn_of_forall_continuousAt
      intro x hx
      have hp' : x ≠ 0 := by have := Set.mem_Ici.mp hx; linarith
      exact (derivAt x hp').continuousAt
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      exact (derivAt x (by linarith)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      have hpx : 0 < x := by linarith
      rw [(derivAt x hpx.ne').deriv, ← mul_le_mul_right hpx]
      field_simp
      nlinarith [sq_nonneg (x-1)]
  have hh := hmono (Set.mem_Ici.mpr (le_refl 1)) (Set.mem_Ici.mpr hz) hz
  simp only [sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    Real.log_one, sub_zero, mul_zero] at hh
  linarith

/-- Log-bracket widths under the true law are controlled by root-bracket
widths under the dominating measure. The lower edge can be clipped first. -/
theorem bernstein_root_transfer {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p u v : X → ℝ)
    (hp : Measurable p) (hu : Measurable u) (hv : Measurable v)
    (hle : ∀ x, v x ≤ u x) (hv₀ : ∀ x, 0 ≤ v x)
    (hclip : ∀ x, p x ≤ 2*(v x)^2) :
    2 * (∫⁻ x, ENNReal.ofReal (Real.exp |Real.log (u x/v x)| - 1 -
      |Real.log (u x/v x)|) ∂(μ.withDensity fun x => ENNReal.ofReal (p x))) ≤
    2 * ∫⁻ x, ENNReal.ofReal ((u x-v x)^2) ∂μ := by
  let E x := Real.exp |Real.log (u x/v x)| - 1 - |Real.log (u x/v x)|
  have hE : Measurable E := by
    dsimp [E]
    fun_prop
  change 2*(∫⁻ x, ENNReal.ofReal (E x) ∂(μ.withDensity fun x => ENNReal.ofReal (p x))) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul μ hp.ennreal_ofReal hE.ennreal_ofReal]
  refine mul_le_mul_left' (lintegral_mono ?_) 2
  intro x
  change ENNReal.ofReal (p x) * ENNReal.ofReal (E x) ≤ ENNReal.ofReal ((u x-v x)^2)
  by_cases hpx : 0 < p x
  · have hxv : 0 < v x := by
      rcases (hv₀ x).eq_or_lt with he | he
      · have := hclip x
        rw [← he] at this
        norm_num at this
        exact (not_lt_of_ge this hpx).elim
      · exact he
    have hz : 1 ≤ u x/v x := (le_div_iff₀ hxv).2 (by simpa using hle x)
    have hlog : 0 ≤ Real.log (u x/v x) := Real.log_nonneg hz
    have hb : 2*E x ≤ (u x/v x-1)^2 := by
      simpa [E, abs_of_nonneg hlog] using bernstein_log_width hz
    have hE₀ : 0 ≤ E x := by
      dsimp [E]
      linarith only [Real.add_one_le_exp |Real.log (u x/v x)|]
    rw [← ENNReal.ofReal_mul hpx.le]
    apply ENNReal.ofReal_le_ofReal
    have hscaled := mul_le_mul_of_nonneg_left hb (sq_nonneg (v x))
    calc
      _ ≤ (2*(v x)^2)*E x := mul_le_mul_of_nonneg_right (hclip x) hE₀
      _ = (v x)^2*(2*E x) := by ring
      _ ≤ (v x)^2*(u x/v x-1)^2 := hscaled
      _ = _ := by field_simp
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hpx)]

/-- Population drift for the midpoint log score, including points where
the true root vanishes. Both roots are normalized in squared integral. -/
theorem midpoint_population_drift {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (u v : X → ℝ)
    (hv : ∀ x, 0 ≤ v x)
    (hpos : ∀ x, 0 < v x → 0 < u x)
    (hu₂ : MeasureTheory.Integrable (fun x => (u x)^2) μ)
    (hv₂ : MeasureTheory.Integrable (fun x => (v x)^2) μ)
    (huv : MeasureTheory.Integrable (fun x => u x*v x) μ)
    (hu₁ : (∫ x, (u x)^2 ∂μ) = 1) (hv₁ : (∫ x, (v x)^2 ∂μ) = 1)
    (hscore : MeasureTheory.Integrable (fun x => (v x)^2*Real.log (u x/v x)) μ) :
    (∫ x, (v x)^2*Real.log (u x/v x) ∂μ) ≤ -(∫ x, (u x-v x)^2 ∂μ)/2 := by
  have hbound : ∀ x, (v x)^2*Real.log (u x/v x) ≤ u x*v x-(v x)^2 := by
    intro x
    rcases (hv x).eq_or_lt with h | h
    · simp [← h]
    · calc
        _ ≤ (v x)^2*(u x/v x-1) := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hpos x h) h)) (sq_nonneg _)
        _ = _ := by field_simp; ring
  have hle := integral_mono hscore (huv.sub hv₂) hbound
  have hid : (∫ x, (u x-v x)^2 ∂μ) = 2-2*(∫ x, u x*v x ∂μ) := by
    calc
      _ = ∫ x, (u x)^2 + (v x)^2 - 2*(u x*v x) ∂μ := by
        congr 1
        funext x
        ring
      _ = (∫ x, (u x)^2 + (v x)^2 ∂μ) - ∫ x, 2*(u x*v x) ∂μ :=
        integral_sub (hu₂.add hv₂) (huv.const_mul 2)
      _ = _ := by
        have hadd : (∫ x, (u x)^2 + (v x)^2 ∂μ) =
            (∫ x, (u x)^2 ∂μ) + ∫ x, (v x)^2 ∂μ := integral_add hu₂ hv₂
        rw [hadd, integral_const_mul, hu₁, hv₁]
        ring
  have hsub : (∫ x, u x*v x-(v x)^2 ∂μ) = (∫ x, u x*v x ∂μ)-1 :=
    (integral_sub huv hv₂).trans (by rw [hv₁])
  change _ ≤ (∫ x, u x*v x-(v x)^2 ∂μ) at hle
  rw [hsub] at hle
  rw [hid]
  linarith

theorem leaf_width_sq {ι : Type*} (leaves : Finset ι) (length osc : ι → ℝ)
    (ε : ℝ) (ho : ∀ i ∈ leaves, 0 ≤ osc i)
    (hstop : ∀ i ∈ leaves, length i * osc i ≤ ε^2)
    (htotal : ∑ i ∈ leaves, osc i ≤ 1) :
    ∑ i ∈ leaves, length i * (osc i)^2 ≤ ε^2 := by
  calc
    _ ≤ ∑ i ∈ leaves, ε^2 * osc i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hstop i hi) (ho i hi)
    _ ≤ ε^2 := by rw [← Finset.mul_sum]; nlinarith [mul_le_mul_of_nonneg_left htotal (sq_nonneg ε)]

theorem round_grid {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    let lo : ℤ := ⌊(M:ℝ)*x⌋
    let hi : ℤ := ⌈(M:ℝ)*x⌉
    (0 ≤ lo ∧ hi ≤ M) ∧
    (lo:ℝ) / M ≤ x ∧ x ≤ (hi:ℝ) / M ∧
    x - (lo:ℝ) / M ≤ 1/M ∧ (hi:ℝ) / M - x ≤ 1/M := by
  dsimp
  have hpos : (0:ℝ) < M := by exact_mod_cast hM
  have hx₀ := hx.1
  have hx₁ := hx.2
  refine ⟨⟨Int.floor_nonneg.mpr (by positivity), Int.ceil_le.mpr ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Int.cast_natCast]; nlinarith [mul_le_mul_of_nonneg_left hx₁ hpos.le]
  · apply (div_le_iff₀ hpos).2
    simpa [mul_comm] using Int.floor_le ((M:ℝ)*x)
  · apply (le_div_iff₀ hpos).2
    simpa [mul_comm] using Int.le_ceil ((M:ℝ)*x)
  · rw [le_div_iff₀ hpos]
    have := Int.lt_floor_add_one ((M:ℝ)*x)
    field_simp
    linarith
  · rw [le_div_iff₀ hpos]
    have := Int.ceil_lt_add_one ((M:ℝ)*x)
    field_simp
    linarith

/-- Dyadic leaves selected by the manuscript's length-times-oscillation test.
The depth cap is harmless if the finest cell length is at most ε². -/
def dyadicLeaves (f : ℝ → ℝ) (ε : ℝ) : ℕ → ℝ → ℝ → List (ℝ × ℝ)
  | 0, a, b => [(a,b)]
  | k+1, a, b => if (b-a)*(f b-f a) ≤ ε^2 then [(a,b)] else
      dyadicLeaves f ε k a ((a+b)/2) ++ dyadicLeaves f ε k ((a+b)/2) b

theorem dyadic_partition (f : ℝ → ℝ) (ε : ℝ) (k : ℕ) (a b : ℝ) (hab : a ≤ b) :
    let leaves := dyadicLeaves f ε k a b
    (leaves.map (fun p => p.2-p.1)).sum = b-a ∧
    (leaves.map (fun p => f p.2-f p.1)).sum = f b-f a ∧
    (∀ p ∈ leaves, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b) ∧
    ∀ x ∈ Set.Icc a b, ∃ p ∈ leaves, x ∈ Set.Icc p.1 p.2 := by
  induction k generalizing a b with
  | zero => simp [dyadicLeaves, hab]
  | succ k ih =>
    by_cases h : (b-a)*(f b-f a) ≤ ε^2
    · simp [dyadicLeaves, h, hab]
    · let m := (a+b)/2
      have ham : a ≤ m := by dsimp [m]; linarith
      have hmb : m ≤ b := by dsimp [m]; linarith
      obtain ⟨l₁, l₂, l₃, l₄⟩ := ih a m ham
      obtain ⟨r₁, r₂, r₃, r₄⟩ := ih m b hmb
      change
        ((dyadicLeaves f ε (k+1) a b).map (fun p => p.2-p.1)).sum = b-a ∧
        ((dyadicLeaves f ε (k+1) a b).map (fun p => f p.2-f p.1)).sum = f b-f a ∧ _
      rw [dyadicLeaves, if_neg h]
      change
        ((dyadicLeaves f ε k a m ++ dyadicLeaves f ε k m b).map _).sum = _ ∧
        ((dyadicLeaves f ε k a m ++ dyadicLeaves f ε k m b).map _).sum = _ ∧ _
      simp only [List.map_append, List.sum_append, l₁, l₂, r₁, r₂, List.mem_append]
      refine ⟨by ring, by ring, ?_, ?_⟩
      · intro p hp
        rcases hp with hp | hp
        · obtain ⟨h₁, h₂, h₃⟩ := l₃ p hp
          exact ⟨h₁, h₂, h₃.trans hmb⟩
        · obtain ⟨h₁, h₂, h₃⟩ := r₃ p hp
          exact ⟨ham.trans h₁, h₂, h₃⟩
      · intro x hx
        rcases le_total x m with hxm | hmx
        · obtain ⟨p, hp, hpx⟩ := l₄ x ⟨hx.1, hxm⟩
          exact ⟨p, Or.inl hp, hpx⟩
        · obtain ⟨p, hp, hpx⟩ := r₄ x ⟨hmx, hx.2⟩
          exact ⟨p, Or.inr hp, hpx⟩

theorem dyadic_stopping (f : ℝ → ℝ) (ε : ℝ) (k : ℕ) (a b : ℝ)
    (hab : a ≤ b) (hf : Monotone f) (hcap : (b-a)*(f b-f a) ≤ (2:ℝ)^k*ε^2) :
    ∀ p ∈ dyadicLeaves f ε k a b, (p.2-p.1)*(f p.2-f p.1) ≤ ε^2 := by
  induction k generalizing a b with
  | zero => simpa [dyadicLeaves] using hcap
  | succ k ih =>
    by_cases h : (b-a)*(f b-f a) ≤ ε^2
    · simp [dyadicLeaves, h]
    · let m := (a+b)/2
      have ham : a ≤ m := by dsimp [m]; linarith
      have hmb : m ≤ b := by dsimp [m]; linarith
      have hl : m-a = (b-a)/2 := by dsimp [m]; ring
      have hr : b-m = (b-a)/2 := by dsimp [m]; ring
      rw [pow_succ] at hcap
      have hcap' : ((b-a)/2)*(f b-f a) ≤ (2:ℝ)^k*ε^2 := by linarith
      intro p hp
      rw [dyadicLeaves, if_neg h, List.mem_append] at hp
      rcases hp with hp | hp
      · exact ih a m ham (by rw [hl]; exact
          (mul_le_mul_of_nonneg_left (by linarith [hf hmb] : f m-f a ≤ f b-f a)
            (by linarith)).trans hcap') p hp
      · exact ih m b hmb (by rw [hr]; exact
          (mul_le_mul_of_nonneg_left (by linarith [hf ham] : f b-f m ≤ f b-f a)
            (by linarith)).trans hcap') p hp

/-- The constructive width formula uses the leaf lengths as integration weights. -/
theorem dyadic_rounded_width (f : ℝ → ℝ) (hf : Monotone f)
    (hf₀ : 0 ≤ f 0) (hf₁ : f 1 ≤ 1) (M k : ℕ) (hM : 0 < M)
    (hcap : 1 ≤ (2:ℝ)^k*(1/(M:ℝ))^2) :
    let leaves := dyadicLeaves f (1/(M:ℝ)) k 0 1
    let lo := fun x : ℝ => ((⌊(M:ℝ)*f x⌋ : ℤ) : ℝ)/M
    let hi := fun x : ℝ => ((⌈(M:ℝ)*f x⌉ : ℤ) : ℝ)/M
    (∀ x ∈ Set.Icc (0:ℝ) 1, ∃ p ∈ leaves, x ∈ Set.Icc p.1 p.2 ∧
      lo p.1 ≤ f x ∧ f x ≤ hi p.2) ∧
    (leaves.map (fun p => (p.2-p.1)*(hi p.2-lo p.1)^2)).sum ≤ (3/(M:ℝ))^2 := by
  dsimp
  let e := 1/(M:ℝ)
  let leaves := dyadicLeaves f e k 0 1
  let lo := fun x : ℝ => ((⌊(M:ℝ)*f x⌋ : ℤ) : ℝ)/M
  let hi := fun x : ℝ => ((⌈(M:ℝ)*f x⌉ : ℤ) : ℝ)/M
  obtain ⟨hlen, hosc, hends, hcover⟩ := dyadic_partition f e k 0 1 zero_le_one
  have hstop := dyadic_stopping f e k 0 1 zero_le_one hf
    (by dsimp [e]; linarith : (1-0)*(f 1-f 0) ≤ (2:ℝ)^k*e^2)
  have hr (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      lo x ≤ f x ∧ f x ≤ hi x ∧ f x-lo x ≤ e ∧ hi x-f x ≤ e :=
    (round_grid hM ⟨hf₀.trans (hf hx.1), (hf hx.2).trans hf₁⟩).2
  constructor
  · intro x hx
    obtain ⟨p, hp, hpx⟩ := hcover x hx
    obtain ⟨a, ab, b⟩ := hends p hp
    exact ⟨p, hp, hpx, (hr _ ⟨a, ab.trans b⟩).1.trans (hf hpx.1),
      (hf hpx.2).trans (hr _ ⟨a.trans ab, b⟩).2.1⟩
  · change (leaves.map (fun p => (p.2-p.1)*(hi p.2-lo p.1)^2)).sum ≤ _
    have hsum {l : List (ℝ × ℝ)} {F G : (ℝ × ℝ) → ℝ}
        (h : ∀ p ∈ l, F p ≤ G p) : (l.map F).sum ≤ (l.map G).sum := by
      induction l with
      | nil => simp
      | cons p l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (h p (by simp)) (ih fun q hq => h q (by simp [hq]))
    calc
      _ ≤ (leaves.map (fun p => 3*e^2*(f p.2-f p.1) + 6*e^2*(p.2-p.1))).sum := by
        apply hsum
        intro p hp
        obtain ⟨a, ab, b⟩ := hends p hp
        obtain ⟨hl₁, _, hl₃, _⟩ := hr p.1 ⟨a, ab.trans b⟩
        obtain ⟨_, hu₂, _, hu₄⟩ := hr p.2 ⟨a.trans ab, b⟩
        have hosc₀ := sub_nonneg.mpr (hf ab)
        have hwidth : 0 ≤ hi p.2-lo p.1 := by linarith
        have hs := pow_le_pow_left₀ hwidth
          (show hi p.2-lo p.1 ≤ f p.2-f p.1+2*e by linarith) 2
        have hsq : (f p.2-f p.1+2*e)^2 ≤ 3*(f p.2-f p.1)^2+6*e^2 := by
          nlinarith [sq_nonneg (f p.2-f p.1-e)]
        have h₁ := mul_le_mul_of_nonneg_left (hs.trans hsq) (sub_nonneg.mpr ab)
        have h₂ := mul_le_mul_of_nonneg_right (hstop p hp) hosc₀
        calc
          _ ≤ (p.2-p.1)*(3*(f p.2-f p.1)^2+6*e^2) := h₁
          _ = 3*((p.2-p.1)*(f p.2-f p.1))*(f p.2-f p.1) + 6*e^2*(p.2-p.1) := by ring
          _ ≤ _ := by linarith only [h₂]
      _ = 3*e^2*(f 1-f 0) + 6*e^2*(1-0) := by
        change ((dyadicLeaves f e k 0 1).map _).sum = _
        rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left, hlen, hosc]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (show f 1-f 0 ≤ 1 by linarith) (sq_nonneg e)
        rw [show (3/(M:ℝ))^2 = 9*e^2 by dsimp [e]; ring]
        linarith

/-- Each pair of children has half its parent's total length-times-oscillation. -/
theorem dyadic_child_mass (f : ℝ → ℝ) (a b : ℝ) :
    let m := (a+b)/2
    (m-a)*(f m-f a) + (b-m)*(f b-f m) = (b-a)*(f b-f a)/2 := by
  dsimp
  ring

/-- The width rule gives a linear size bound at dyadic resolution. The proof
charges deep splits against length times variation, halved at each level. -/
theorem dyadic_leaf_count (f : ℝ → ℝ) (hf : Monotone f) {ε : ℝ} (hε : 0 < ε)
    (k c : ℕ) (a b : ℝ) (hab : a ≤ b) :
    ((dyadicLeaves f ε k a b).length : ℝ) ≤
      2^c + 2*((b-a)*(f b-f a))/(2^c*ε^2) := by
  have hbase (k : ℕ) (a b : ℝ) (hab : a ≤ b) :
      ((dyadicLeaves f ε k a b).length : ℝ) ≤ 1 + 2*((b-a)*(f b-f a))/ε^2 := by
    induction k generalizing a b with
    | zero =>
      have hm := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (hf hab))
      simp [dyadicLeaves]
      positivity
    | succ k ih =>
      by_cases h : (b-a)*(f b-f a) ≤ ε^2
      · have hm := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (hf hab))
        simp [dyadicLeaves, h]
        positivity
      · let m := (a+b)/2
        have ham : a ≤ m := by dsimp [m]; linarith
        have hmb : m ≤ b := by dsimp [m]; linarith
        have hl := ih a m ham
        have hr := ih m b hmb
        rw [dyadicLeaves, if_neg h, List.length_append, Nat.cast_add]
        change ((dyadicLeaves f ε k a m).length:ℝ) + ((dyadicLeaves f ε k m b).length:ℝ) ≤ _
        have hm := dyadic_child_mass f a b
        change (m-a)*(f m-f a) + (b-m)*(f b-f m) = _ at hm
        have hbudget : 1 ≤ ((b-a)*(f b-f a))/ε^2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hε), one_mul]
          exact (lt_of_not_ge h).le
        have hs := add_le_add hl hr
        have ht : 2*((m-a)*(f m-f a))/ε^2 + 2*((b-m)*(f b-f m))/ε^2 =
            ((b-a)*(f b-f a))/ε^2 := by
          rw [← add_div, ← mul_add, hm]
          ring
        calc
          _ ≤ 2 + ((b-a)*(f b-f a))/ε^2 := by linarith only [hs, ht]
          _ ≤ 1 + 2*(((b-a)*(f b-f a))/ε^2) := by linarith only [hbudget]
          _ = _ := by ring
  induction c generalizing k a b with
  | zero => simpa using hbase k a b hab
  | succ c ih =>
    have hp : 1 ≤ (2:ℝ)^(c+1) := one_le_pow₀ (by norm_num)
    have hmass : 0 ≤ (b-a)*(f b-f a) := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (hf hab))
    have hstop : (1:ℝ) ≤ 2^(c+1) + 2*((b-a)*(f b-f a))/(2^(c+1)*ε^2) :=
      hp.trans (le_add_of_nonneg_right (by positivity))
    cases k with
    | zero => simpa [dyadicLeaves] using hstop
    | succ k =>
      by_cases h : (b-a)*(f b-f a) ≤ ε^2
      · simpa [dyadicLeaves, h] using hstop
      · let m := (a+b)/2
        have ham : a ≤ m := by dsimp [m]; linarith
        have hmb : m ≤ b := by dsimp [m]; linarith
        rw [dyadicLeaves, if_neg h, List.length_append, Nat.cast_add]
        change ((dyadicLeaves f ε k a m).length:ℝ) + ((dyadicLeaves f ε k m b).length:ℝ) ≤ _
        have hm := dyadic_child_mass f a b
        change (m-a)*(f m-f a) + (b-m)*(f b-f m) = _ at hm
        calc
          _ ≤ _ := add_le_add (ih k a m ham) (ih k m b hmb)
          _ = _ := by
            rw [show (2:ℝ)^c + 2*((m-a)*(f m-f a))/(2^c*ε^2) +
                (2^c + 2*((b-m)*(f b-f m))/(2^c*ε^2)) =
                2*2^c + (2*((m-a)*(f m-f a) + (b-m)*(f b-f m)))/(2^c*ε^2) by ring]
            rw [hm, pow_succ]
            ring

end
end GW.LEANPRE
