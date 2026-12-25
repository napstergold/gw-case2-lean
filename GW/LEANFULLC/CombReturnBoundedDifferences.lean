import GW.LEANFULLC.CombReturnDiscrepancyPrefix
import Mathlib.MeasureTheory.Integral.Prod

/-! A bounded-difference exponential estimate for the conditional
discrepancy in (S10.10). -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GW.LEANFULLC

open private subgaussian_of_centered_envelope from GW.LEANFULLC.CombReturnScoreMGF

noncomputable section

private theorem integrable_of_envelope {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)

private theorem integral_abs_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂μ| ≤ B := by
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono (integrable_of_envelope (μ := μ) hf hb).abs (integrable_const B) hb

private theorem integral_exp_envelope {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (a c : ℝ) :
    Integrable (fun x => Real.exp (a*(f x-c))) μ := by
  apply integrable_of_envelope (Real.measurable_exp.comp (measurable_const.mul (hf.sub_const c)))
    (B := Real.exp (|a| * (B+|c|)))
  intro x
  change |Real.exp (a*(f x-c))| ≤ _
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  have ht : |f x-c| ≤ |f x|+|c| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f x) (-c)
  exact mul_le_mul_of_nonneg_left (ht.trans (add_le_add_right (hb x) _)) (abs_nonneg _)

/-- A bounded measurable statistic of independent rows with unit coordinate
oscillation has a sub-Gaussian centered value with parameter the row count.
The range bound on a centered increment suffices for the constants in (S10.10). -/
theorem comb_return_bounded_differences {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ν : Fin n → Measure Ω) [∀ j, IsProbabilityMeasure (ν j)]
    (f : (Fin n → Ω) → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ w, |f w| ≤ B)
    (hosc : ∀ k w w', (∀ j ≠ k, w j = w' j) → |f w - f w'| ≤ 1) :
    HasSubgaussianMGF (fun w => f w - ∫ z, f z ∂Measure.pi ν) n (Measure.pi ν) := by
  induction n with
  | zero =>
    have hconst : (fun w => f w - ∫ z, f z ∂Measure.pi ν) = fun _ => 0 := by
      funext w
      have he : ∀ z, f z = f w := fun z => congrArg f (Subsingleton.elim z w)
      simp [he]
    rw [hconst, Nat.cast_zero]
    exact HasSubgaussianMGF.fun_zero
  | succ n ih =>
    let ν' : Fin n → Measure Ω := fun j => ν j.succ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Ω) 0
    let F (p : Ω × (Fin n → Ω)) := f (Fin.cons p.1 p.2)
    let g (x : Ω) := ∫ w, F (x,w) ∂Measure.pi ν'
    let m := ∫ w, f w ∂Measure.pi ν
    have hcons (p : Ω × (Fin n → Ω)) : e.symm p = Fin.cons p.1 p.2 := by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]
    have he : MeasurePreserving e (Measure.pi ν) ((ν 0).prod (Measure.pi ν')) := by
      simpa only [ν', Fin.succAbove_zero] using measurePreserving_piFinSuccAbove ν 0
    have hF : Measurable F := by
      simpa only [F, Function.comp_apply, ← hcons] using (hf.comp e.symm.measurable)
    have hF' (x : Ω) : Measurable (fun w => F (x,w)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    have hg : Measurable g := hF.stronglyMeasurable.integral_prod_right'.measurable
    have hiF (x : Ω) : Integrable (fun w => F (x,w)) (Measure.pi ν') :=
      integrable_of_envelope (hF' x) (fun w => hb (Fin.cons x w))
    have hgb (x : Ω) : |g x| ≤ B := integral_abs_bound (hF' x) (fun w => hb (Fin.cons x w))
    have hig : Integrable g (ν 0) := integrable_of_envelope hg hgb
    have hmean : m = ∫ x, g x ∂ν 0 := by
      calc
        _ = ∫ p, F p ∂(ν 0).prod (Measure.pi ν') := by
          simpa only [m, F, Function.comp_apply, ← hcons] using
            ((he.symm e).integral_comp' f).symm
        _ = _ := integral_prod F (integrable_of_envelope hF (fun p => hb (Fin.cons p.1 p.2)))
    have hgosc (x x' : Ω) : |g x - g x'| ≤ 1 := by
      dsimp only [g]
      rw [← integral_sub (hiF x) (hiF x')]
      apply integral_abs_bound ((hF' x).sub (hF' x'))
      intro w
      apply hosc 0
      intro j hj
      refine Fin.cases (fun hk => (hk rfl).elim) (fun _ _ => rfl) j hj
    have hG : HasSubgaussianMGF (fun x => g x-m) 1 (ν 0) := by
      simpa only [one_pow] using subgaussian_of_centered_envelope (hg.sub_const m)
        (by norm_num : (0 : ℝ≥0) < 1)
        (ae_of_all _ fun x => show |g x-m| ≤ (1 : ℝ) by
          have hconst : (∫ _ : Ω, g x ∂ν 0) = g x := by simp
          rw [hmean, ← hconst, ← integral_sub (integrable_const _) hig]
          exact integral_abs_bound (measurable_const.sub hg) (hgosc x))
        (by rw [integral_sub hig (integrable_const _), integral_const,
          measureReal_univ_eq_one, one_smul, hmean, sub_self])
    have htail (x : Ω) : HasSubgaussianMGF (fun w => F (x,w)-g x) n (Measure.pi ν') := by
      apply ih ν' _ (hF' x) (fun w => hb (Fin.cons x w))
      intro k w w' hw
      apply hosc k.succ
      intro j hj
      refine Fin.cases (fun _ => rfl) ?_ j hj
      intro l hl
      exact hw l fun heq => hl (congrArg Fin.succ heq)
    refine ⟨fun a => integral_exp_envelope hf hb a m, fun a => ?_⟩
    have hI : Integrable (fun p => Real.exp (a*(F p-m))) ((ν 0).prod (Measure.pi ν')) :=
      integral_exp_envelope hF (fun p => hb (Fin.cons p.1 p.2)) a m
    have hfactor (x : Ω) :
        (∫ w, Real.exp (a*(F (x,w)-m)) ∂Measure.pi ν') =
          Real.exp (a*(g x-m)) * mgf (fun w => F (x,w)-g x) (Measure.pi ν') a := by
      rw [mgf, ← integral_const_mul]
      congr 1
      funext w
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      mgf (fun w => f w-m) (Measure.pi ν) a =
          ∫ p, Real.exp (a*(F p-m)) ∂(ν 0).prod (Measure.pi ν') := by
        simpa only [mgf, F, Function.comp_apply, ← hcons] using
          ((he.symm e).integral_comp' (fun w => Real.exp (a*(f w-m)))).symm
      _ = ∫ x, Real.exp (a*(g x-m)) *
          mgf (fun w => F (x,w)-g x) (Measure.pi ν') a ∂ν 0 := by
        simp_rw [integral_prod _ hI, hfactor]
      _ ≤ ∫ x, Real.exp ((n : ℝ)*a^2/2) * Real.exp (a*(g x-m)) ∂ν 0 := by
        have hL := hI.integral_prod_left
        change Integrable (fun x => ∫ w, Real.exp (a*(F (x,w)-m)) ∂Measure.pi ν') (ν 0) at hL
        simp_rw [hfactor] at hL
        refine integral_mono hL ((hG.integrable_exp_mul a).const_mul _) (fun x => ?_)
        rw [mul_comm (Real.exp (a*(g x-m)))]
        exact mul_le_mul_of_nonneg_right ((htail x).mgf_le a) (Real.exp_pos _).le
      _ ≤ Real.exp (((n+1 : ℕ) : ℝ)*a^2/2) := by
        rw [integral_const_mul]
        calc
          _ ≤ Real.exp ((n : ℝ)*a^2/2) * Real.exp (a^2/2) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            simpa only [mgf, NNReal.coe_one, one_mul] using hG.mgf_le a
          _ = _ := by rw [← Real.exp_add]; push_cast; congr 1; ring

/-- The terminal discrepancy under the conditional product law,
centered at its conditional mean. -/
theorem comb_return_discrepancy_subgaussian {D : CombDesign} (h : D.allowed) {n : ℕ}
    (i : Fin 3) (label : Fin n → Fin 3) (u : Fin n → ℝ) :
    let ν := Measure.pi (fun j => combReturnRowKernel D (label j) (u j))
    let R := combReturnPrefixDiscrepancy D i label u n
    HasSubgaussianMGF (fun w => R w - ∫ z, R z ∂ν) n ν := by
  letI (j : Fin n) := comb_return_row_markov h (label j)
  apply comb_return_bounded_differences _ _ (measurable_combReturnPrefixDiscrepancy D i label u n)
    (B := n)
  · intro w
    have hb := comb_return_prefix_discrepancy_bound h i label u n w
    simpa only [abs_of_nonneg hb.1] using hb.2
  · intro k w w' hw
    exact comb_return_prefix_discrepancy_oscillation h i label u n hw

/-- The constants in (S10.10) allow a terminal mean bound of
`6 * sqrt H` and the unit-oscillation moment bound with parameter `H`. -/
theorem comb_return_discrepancy_tail_constants {H v : ℝ} (hH : 0 < H) (hv : 0 ≤ v)
    {p : ℝ≥0∞} (hp : p ≤ 1)
    (hM : ∀ a > 0, p ≤ ENNReal.ofReal
      (Real.exp (6*a*Real.sqrt H+H*a^2/2-a*v))) :
    p ≤ 30 * ENNReal.ofReal (Real.exp (-(v^2/(1800*H)))) := by
  by_cases ht : 12 * Real.sqrt H ≤ v
  · let a := (v-6*Real.sqrt H)/H
    have ha : 0 < a := div_pos (by linarith [Real.sqrt_pos.2 hH]) hH
    have hopt : 6*a*Real.sqrt H+H*a^2/2-a*v =
        -((v-6*Real.sqrt H)^2/(2*H)) := by
      dsimp [a]
      field_simp
      ring
    have hw : v/2 ≤ v-6*Real.sqrt H := by linarith
    have hw2 : (v/2)^2 ≤ (v-6*Real.sqrt H)^2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (by positivity) hw
    have hdiv : v^2/(1800*H) ≤ (v-6*Real.sqrt H)^2/(2*H) := by
      rw [show v^2/(1800*H) = (v^2/900)/(2*H) by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg v]) (by positivity)
    have hPa := hM a ha
    rw [hopt] at hPa
    refine hPa.trans ((ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hdiv))).trans ?_)
    simpa only [one_mul] using mul_le_mul_right' (by norm_num : (1 : ℝ≥0∞) ≤ 30)
      (ENNReal.ofReal (Real.exp (-(v^2/(1800*H)))))
  · have hsq : v^2 ≤ 144*H := by
      have hh := mul_self_le_mul_self hv (le_of_not_ge ht)
      nlinarith only [hh, Real.sq_sqrt hH.le]
    have hdec : v^2/(1800*H) ≤ 1/10 :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    have hlow : (9/10 : ℝ) ≤ Real.exp (-(v^2/(1800*H))) :=
      (by linarith : (9/10 : ℝ) ≤ -(v^2/(1800*H))+1).trans (Real.add_one_le_exp _)
    refine hp.trans ?_
    rw [show (30 : ℝ≥0∞) = ENNReal.ofReal 30 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)

#print axioms comb_return_bounded_differences
#print axioms comb_return_discrepancy_subgaussian
#print axioms comb_return_discrepancy_tail_constants

end

end GW.LEANFULLC
