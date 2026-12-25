import Mathlib.Probability.Variance
import Mathlib.Probability.Integration

/-! Fourth moments of the centered independent sums used for the two teeth. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GW.LEANFULLC

private theorem integrable_pow_of_memLp_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 4 μ) {p : ℕ} (hp : p ≤ 4) :
    Integrable (fun w => X w ^ p) μ := by
  by_cases h : p = 0
  · simp [h, integrable_const]
  have hLp : MemLp X p μ := hX.mono_exponent (by exact_mod_cast hp)
  exact (hLp.integrable_norm_pow h).mono' ((hX.1.pow p)) (by
    filter_upwards with w
    rw [norm_pow])

private theorem centered_add_fourth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    (hX4 : MemLp X 4 μ) (hY4 : MemLp Y 4 μ)
    (hx0 : ∫ w, X w ∂μ = 0) (hy0 : ∫ w, Y w ∂μ = 0) :
    (∫ w, (X w + Y w) ^ 4 ∂μ) =
      (∫ w, X w ^ 4 ∂μ) + 6 * (∫ w, X w ^ 2 ∂μ) * (∫ w, Y w ^ 2 ∂μ) +
        (∫ w, Y w ^ 4 ∂μ) := by
  have hxp (p : ℕ) (hp : p ≤ 4) := integrable_pow_of_memLp_four hX4 hp
  have hyp (p : ℕ) (hp : p ≤ 4) := integrable_pow_of_memLp_four hY4 hp
  have H (p q : ℕ) : IndepFun (fun w => X w ^ p) (fun w => Y w ^ q) μ :=
    hind.comp (measurable_id.pow_const p) (measurable_id.pow_const q)
  have hI (p q : ℕ) (hp : p ≤ 4) (hq : q ≤ 4) :
      Integrable (fun w => X w ^ p * Y w ^ q) μ :=
    (H p q).integrable_mul (hxp p hp) (hyp q hq)
  have hE (p q : ℕ) :
      (∫ w, X w ^ p * Y w ^ q ∂μ) =
        (∫ w, X w ^ p ∂μ) * (∫ w, Y w ^ q ∂μ) :=
    (H p q).integral_mul (hX.pow_const p).aestronglyMeasurable
      (hY.pow_const q).aestronglyMeasurable
  have h31 := (hI 3 1 (by decide) (by decide)).const_mul 4
  have h22 := (hI 2 2 (by decide) (by decide)).const_mul 6
  have h13 := (hI 1 3 (by decide) (by decide)).const_mul 4
  calc
    _ = ∫ w, X w ^ 4 + 4 * (X w ^ 3 * Y w ^ 1) + 6 * (X w ^ 2 * Y w ^ 2) +
          4 * (X w ^ 1 * Y w ^ 3) + Y w ^ 4 ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      ring
    _ = _ := by
      have ha := integral_add (hxp 4 (by decide)) h31
      have hb := integral_add ((hxp 4 (by decide)).add h31) h22
      have hc := integral_add (((hxp 4 (by decide)).add h31).add h22) h13
      have hd := integral_add ((((hxp 4 (by decide)).add h31).add h22).add h13) (hyp 4 (by decide))
      simp only [Pi.add_apply] at ha hb hc hd
      rw [hd, hc, hb, ha, integral_const_mul, integral_const_mul, integral_const_mul, hE, hE, hE]
      simp only [pow_one, hx0, hy0]
      ring

/-- The mixed term in the fourth moment comes only from pairs of squares.
The independent coordinates may have different laws. -/
theorem comb_centered_sum_fourth_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hind : iIndepFun X μ) (hX : ∀ i, Measurable (X i))
    (hLp : ∀ i, MemLp (X i) 4 μ) (h0 : ∀ i, (∫ w, X i w ∂μ) = 0)
    {C : ℝ} (h4 : ∀ i, (∫ w, X i w ^ 4 ∂μ) ≤ C * (∫ w, X i w ^ 2 ∂μ))
    (J : Finset ι) :
    let S (w : Ω) := ∑ i ∈ J, X i w
    let v := ∫ w, S w ^ 2 ∂μ
    (∫ w, S w ^ 4 ∂μ) ≤ 3 * v ^ 2 + C * v := by
  classical
  induction J using Finset.cons_induction with
  | empty => simp
  | cons i J hi ih =>
    let S (w : Ω) := ∑ j ∈ J, X j w
    have hS : Measurable S := Finset.measurable_sum _ fun j _ => hX j
    have hS4 : MemLp S 4 μ := memLp_finset_sum _ fun j _ => hLp j
    have hS0 : (∫ w, S w ∂μ) = 0 := by
      dsimp only [S]
      rw [integral_finset_sum J (fun j _ => (hLp j).integrable (by norm_num))]
      simp only [h0, sum_const_zero]
    have hInd : IndepFun (X i) S μ := by
      have hdis : Disjoint ({i} : Finset ι) J := Finset.disjoint_singleton_left.mpr hi
      have h := hind.indepFun_finset {i} J hdis hX
      let k : ({i} : Finset ι) := ⟨i, mem_singleton_self i⟩
      have hm : Measurable (fun f : J → ℝ => ∑ j : J, f j) :=
        Finset.measurable_sum _ fun j _ => measurable_pi_apply j
      convert h.comp (measurable_pi_apply k) hm using 1
      funext w
      exact (Finset.sum_attach J (fun j => X j w)).symm
    have hsecond : (∫ w, (X i w + S w) ^ 2 ∂μ) =
        (∫ w, X i w ^ 2 ∂μ) + (∫ w, S w ^ 2 ∂μ) := by
      have hx := integrable_pow_of_memLp_four (hLp i) (by decide : 2 ≤ 4)
      have hs := integrable_pow_of_memLp_four hS4 (by decide : 2 ≤ 4)
      have hm := (hInd.integrable_mul ((hLp i).integrable (by norm_num))
        (hS4.integrable (by norm_num))).const_mul 2
      have he := hInd.integral_mul (hX i).aestronglyMeasurable hS.aestronglyMeasurable
      calc
        _ = ∫ w, X i w ^ 2 + 2 * (X i w * S w) + S w ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards with w
          ring
        _ = _ := by
          have ha := integral_add hx hm
          have hb := integral_add (hx.add hm) hs
          simp only [Pi.add_apply, Pi.mul_apply] at ha hb
          rw [hb, ha, integral_const_mul]
          change integral μ _ + 2 * integral μ (X i * S) + _ = _
          rw [he, h0, hS0]
          ring
    have hf := centered_add_fourth (hX i) hS hInd (hLp i) hS4 (h0 i) hS0
    have hrow := h4 i
    simp only [sum_cons]
    change (∫ w, (X i w + S w) ^ 4 ∂μ) ≤
      3 * (∫ w, (X i w + S w) ^ 2 ∂μ) ^ 2 + C * (∫ w, (X i w + S w) ^ 2 ∂μ)
    rw [hf, hsecond]
    change (∫ w, S w ^ 4 ∂μ) ≤ 3 * (∫ w, S w ^ 2 ∂μ) ^ 2 +
      C * (∫ w, S w ^ 2 ∂μ) at ih
    nlinarith only [hrow, ih, sq_nonneg (∫ w, X i w ^ 2 ∂μ)]

#print axioms comb_centered_sum_fourth_le

end GW.LEANFULLC
