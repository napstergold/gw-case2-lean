import GW.LEANFULLC.CombReturnPrefixMoments
import Mathlib.Data.Nat.Log

/-! Summing the penalized prefixes of (S10.10) in dyadic blocks. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

private def blockBound (M d v : ℝ) : ℝ :=
  30 * Real.exp (-(M*d^2/3600)) * Real.exp (- (1/(3600*M))*v^2)

private theorem dyadic_block_tail {μ : Measure Ω} {Z : ℕ → Ω → ℝ} {n : ℕ}
    (htail : CombReturnPrefixTail μ Z n) {M : ℕ} (hM : 0 < M)
    {d v : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) :
    μ {w | ∃ m : Fin (n+1), M ≤ m.val ∧ m.val < 2*M ∧ v+(m.val : ℝ)*d ≤ Z m w} ≤
      ENNReal.ofReal (blockBound M d v) := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hs : {w | ∃ m : Fin (n+1), M ≤ m.val ∧ m.val < 2*M ∧ v+(m.val : ℝ)*d ≤ Z m w}
      ⊆ {w | ∃ m : Fin (min n (2*M)+1), v+(M : ℝ)*d ≤ Z m w} := by
    rintro w ⟨m, hMm, hmM, hw⟩
    have hm := le_min (Nat.le_of_lt_succ m.isLt) hmM.le
    exact ⟨⟨m, Nat.lt_succ_of_le hm⟩,
      (add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hMm) hd) v).trans hw⟩
  have hcross := htail (2*M) (by omega) (v+(M : ℝ)*d) (by positivity)
  refine (measure_mono hs).trans (hcross.trans ?_)
  rw [blockBound, mul_assoc, ← Real.exp_add, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 30),
    show ENNReal.ofReal 30 = 30 by norm_num]
  gcongr
  push_cast
  have hd₀ : 0 < 3600*(M : ℝ) := by positivity
  rw [show (1800 : ℝ)*(2*M) = 3600*M by ring]
  have hz : v^2 + ((M : ℝ)*d)^2 ≤ (v+(M : ℝ)*d)^2 := by
    nlinarith only [mul_nonneg hv (mul_nonneg hMr.le hd)]
  calc
    _ ≤ -((v^2 + ((M : ℝ)*d)^2)/(3600*M)) :=
      neg_le_neg (div_le_div_of_nonneg_right hz hd₀.le)
    _ = _ := by field_simp; ring

private theorem lintegral_blockBound {M : ℝ} (hM : 0 < M) (d : ℝ) :
    (∫⁻ v in Ioi 0, ENNReal.ofReal (blockBound M d v)) =
      ENNReal.ofReal (900 * Real.sqrt (Real.pi*M) * Real.exp (-(M*d^2/3600))) := by
  let a : ℝ := 1/(3600*M)
  have ha : 0 < a := by dsimp [a]; positivity
  have hi : IntegrableOn (blockBound M d) (Ioi 0) :=
    (integrable_exp_neg_mul_sq ha).integrableOn.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun v => by unfold blockBound; positivity)]
  unfold blockBound
  rw [integral_const_mul, integral_gaussian_Ioi]
  congr 1
  rw [show Real.pi / (1/(3600*M)) = 3600*(Real.pi*M) by field_simp; ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3600), show Real.sqrt 3600 = 60 by
      rw [show (3600 : ℝ) = 60^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- The intervals with endpoints `sqrt (2^k/2)` and `sqrt (2^k)`
are adjacent. The Gaussian integral on each dominates the corresponding
term after the dyadic tail has been integrated. -/
private theorem dyadic_integral_sum {d : ℝ} (hd : 0 < d) (N : ℕ) :
    (∑ k ∈ Finset.range N, 900 * Real.sqrt (Real.pi*(2 : ℝ)^k) *
      Real.exp (-((2 : ℝ)^k*d^2/3600))) ≤ 108000*Real.pi/d := by
  let a (k : ℕ) := Real.sqrt ((2 : ℝ)^k/2)
  let b : ℝ := d^2/3600
  let g (x : ℝ) := (3600*Real.sqrt Real.pi)*Real.exp (-b*x^2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hg : Integrable g := (integrable_exp_neg_mul_sq hb).const_mul _
  have hmono : Monotone a := by
    intro i j hij
    dsimp [a]
    gcongr
    norm_num
  have hatop (k : ℕ) : a (k+1) = Real.sqrt ((2 : ℝ)^k) := by
    simp only [a, pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hlow (k : ℕ) : a k ≤ (3/4)*a (k+1) := by
    have h0 : (0 : ℝ) ≤ (2 : ℝ)^k := by positivity
    rw [hatop]
    dsimp [a]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt h0]
    nlinarith only [h0]
  have hone (k : ℕ) :
      900 * Real.sqrt (Real.pi*(2 : ℝ)^k) * Real.exp (-((2 : ℝ)^k*d^2/3600)) ≤
        ∫ x in a k..a (k+1), g x := by
    let c := (3600*Real.sqrt Real.pi)*Real.exp (-((2 : ℝ)^k*d^2/3600))
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hdiff : a (k+1) / 4 ≤ a (k+1) - a k := by linarith only [hlow k]
    rw [Real.sqrt_mul Real.pi_pos.le, ← hatop]
    calc
      _ = c*(a (k+1)/4) := by dsimp [c]; ring
      _ ≤ c*(a (k+1)-a k) := mul_le_mul_of_nonneg_left hdiff hc
      _ = ∫ _ in a k..a (k+1), c := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ _ := by
        rw [intervalIntegral.integral_of_le (hmono (Nat.le_succ _)),
          intervalIntegral.integral_of_le (hmono (Nat.le_succ _))]
        have hint : IntegrableOn (fun _ : ℝ => c) (Ioc (a k) (a (k+1))) :=
          integrableOn_const.2 (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
        apply setIntegral_mono_on hint hg.integrableOn measurableSet_Ioc
        intro x hx
        have hx₀ : 0 ≤ x := (Real.sqrt_nonneg _).trans hx.1.le
        dsimp [g, c, b]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.2
        have hx₂ : x^2 ≤ (2 : ℝ)^k := by
          rw [← Real.sq_sqrt (show (0 : ℝ) ≤ (2 : ℝ)^k by positivity), ← hatop]
          exact pow_le_pow_left₀ hx₀ hx.2 _
        nlinarith only [mul_le_mul_of_nonneg_right hx₂ (sq_nonneg d)]
  calc
    _ ≤ ∑ k ∈ Finset.range N, ∫ x in a k..a (k+1), g x :=
      Finset.sum_le_sum fun k _ => hone k
    _ = ∫ x in (a 0)..(a N), g x :=
      intervalIntegral.sum_integral_adjacent_intervals fun _ _ => hg.intervalIntegrable
    _ ≤ ∫ x in Ioi 0, g x := by
      rw [intervalIntegral.integral_of_le (hmono (Nat.zero_le _))]
      exact setIntegral_mono_set hg.integrableOn (ae_of_all _ fun x => by dsimp [g]; positivity)
        (ae_of_all _ fun _ hx => (Real.sqrt_nonneg _).trans_lt hx.1)
    _ = _ := by
      unfold g
      rw [integral_const_mul, integral_gaussian_Ioi]
      rw [show Real.pi/b = Real.pi*(60/d)^2 by dsimp [b]; rw [div_div_eq_mul_div, div_pow]; norm_num; ring,
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity : 0 ≤ 60/d)]
      have hp := Real.sq_sqrt Real.pi_pos.le
      linear_combination (108000/d)*hp

/-- The full positive excess has conditional mean at most
`108000 π / d`, the constant used in the numerical choices in S10.4. -/
theorem comb_return_prefix_penalty_mean {μ : Measure Ω} {Z : ℕ → Ω → ℝ} {n : ℕ}
    (hZ : ∀ m, Measurable (Z m)) (hzero : ∀ w, Z 0 w = 0)
    (htail : CombReturnPrefixTail μ Z n) {d : ℝ} (hd : 0 < d) :
    Integrable (combReturnPrefixMax Z n d) μ ∧
    (∫ w, combReturnPrefixMax Z n d w ∂μ) ≤ 108000*Real.pi/d := by
  let R := combReturnPrefixMax Z n d
  let N := Nat.log 2 n + 1
  have hR := measurable_combReturnPrefixMax hZ n d
  have hR₀ := ae_of_all μ (combReturnPrefixMax_nonneg Z n d)
  let E (v : ℝ) (k : ℕ) : Set Ω :=
    {w | ∃ m : Fin (n+1), 2^k ≤ m.val ∧ m.val < 2*2^k ∧ v+(m.val : ℝ)*d ≤ Z m w}
  have htail' (v : ℝ) (hv : 0 < v) :
      μ {w | v ≤ R w} ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (blockBound ((2 : ℝ)^k) d v) := by
    have hs : {w | v ≤ R w} ⊆ ⋃ k ∈ Finset.range N, E v k := by
      intro w hw
      obtain ⟨m, hm⟩ := (combReturnPrefixMax_pos_iff hv).1 hw
      have hm₀ : m.val ≠ 0 := by
        intro he
        rw [he, hzero w] at hm
        exact (not_le_of_gt hv) (by simpa using hm)
      let k := Nat.log 2 m.val
      have hkn : k < N :=
        Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_of_lt_succ m.isLt))
      refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨Finset.mem_range.2 hkn, m, ?_, ?_, hm⟩⟩
      · exact Nat.pow_log_le_self 2 hm₀
      · simpa only [k, Nat.pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) m.val
    refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans ?_)
    apply Finset.sum_le_sum
    intro k _
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      dyadic_block_tail htail (pow_pos (by norm_num : 0 < (2 : ℕ)) k) hd.le hv.le
  have hlin : (∫⁻ w, ENNReal.ofReal (R w) ∂μ) ≤ ENNReal.ofReal (108000*Real.pi/d) := by
    rw [lintegral_eq_lintegral_meas_le μ hR₀ hR.aemeasurable]
    calc
      _ ≤ ∫⁻ v in Ioi 0, ∑ k ∈ Finset.range N, ENNReal.ofReal (blockBound ((2 : ℝ)^k) d v) :=
        lintegral_mono_ae (ae_restrict_mem measurableSet_Ioi |>.mono htail')
      _ = ENNReal.ofReal
          (∑ k ∈ Finset.range N, 900 * Real.sqrt (Real.pi*(2 : ℝ)^k) *
            Real.exp (-((2 : ℝ)^k*d^2/3600))) := by
        rw [lintegral_finset_sum _ (fun k _ => by unfold blockBound; fun_prop), ENNReal.ofReal_sum_of_nonneg]
        · exact Finset.sum_congr rfl fun k _ => lintegral_blockBound (by positivity) d
        · intro k _
          positivity
      _ ≤ _ := ENNReal.ofReal_le_ofReal (dyadic_integral_sum hd N)
  have hI : Integrable R μ :=
    ⟨hR.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hR₀).2
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hI hR₀]

/-- A later prefix can beat the linear penalty only on an event with
probability at most `60 exp (-H d²/3600)`. This also bounds the chance
that removing later prefixes changes the positive maximum. -/
theorem comb_return_prefix_late_crossing {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → ℝ} {n : ℕ} (htail : CombReturnPrefixTail μ Z n)
    {H : ℕ} (hH : 0 < H) {d : ℝ} (hd : 0 < d) :
    μ {w | ∃ m : Fin (n+1), H ≤ m.val ∧ (m.val : ℝ)*d ≤ Z m w} ≤
      ENNReal.ofReal (60*Real.exp (-((H : ℝ)*d^2/3600))) := by
  let r := Real.exp (-((H : ℝ)*d^2/3600))
  change _ ≤ ENNReal.ofReal (60*r)
  by_cases hr : r ≤ 1/2
  · let E (k : ℕ) : Set Ω :=
      {w | ∃ m : Fin (n+1), 2^k*H ≤ m.val ∧ m.val < 2*(2^k*H) ∧ (m.val : ℝ)*d ≤ Z m w}
    have hs : {w | ∃ m : Fin (n+1), H ≤ m.val ∧ (m.val : ℝ)*d ≤ Z m w} ⊆ ⋃ k, E k := by
      rintro w ⟨m, hmH, hw⟩
      have hdiv : 0 < m.val / H := Nat.one_le_div_iff hH |>.2 hmH
      let k := Nat.log 2 (m.val / H)
      have hlow := Nat.pow_log_le_self 2 hdiv.ne'
      have hhigh := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) (m.val / H)
      refine mem_iUnion.2 ⟨k, m, (Nat.le_div_iff_mul_le hH).1 hlow, ?_, hw⟩
      simpa only [k, Nat.pow_succ', mul_assoc] using (Nat.div_lt_iff_lt_mul hH).1 hhigh
    have hbound (k : ℕ) : μ (E k) ≤ ENNReal.ofReal ((30*r)*(1/2)^k) := by
      have hkH : 0 < 2^k*H := Nat.mul_pos (pow_pos (by decide) _) hH
      have h := dyadic_block_tail htail hkH hd.le (by norm_num : 0 ≤ (0 : ℝ))
      simp only [zero_add, blockBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zero_pow
        (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero, mul_one] at h
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have hpow : k+1 ≤ (2 : ℕ)^k := Nat.lt_two_pow_self
      have hpow' : ((k+1 : ℕ) : ℝ) ≤ (2 : ℝ)^k := by exact_mod_cast hpow
      have hexp : Real.exp (-((2 : ℝ)^k*(H : ℝ)*d^2/3600)) ≤ r^(k+1) := by
        dsimp only [r]
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.2
        calc
          _ = ((2 : ℝ)^k) * (-((H : ℝ)*d^2/3600)) := by ring
          _ ≤ _ := mul_le_mul_of_nonpos_right hpow' (neg_nonpos.mpr (by positivity))
      refine (mul_le_mul_of_nonneg_left hexp (by norm_num)).trans ?_
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg _) hr _) (by positivity)
    calc
      _ ≤ μ (⋃ k, E k) := measure_mono hs
      _ ≤ ∑' k, μ (E k) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((30*r)*(1/2)^k) := ENNReal.tsum_le_tsum hbound
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) |>.mul_left _),
          tsum_mul_left, tsum_geometric_two]
        congr 1
        ring
  · calc
      _ ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (60*r) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [lt_of_not_ge hr])

theorem comb_return_conditional_prefix_penalty_mean {D : CombDesign} (h : D.allowed) {n : ℕ}
    (which : Option (Fin 3)) (label : Fin n → Fin 3) (u : Fin n → ℝ)
    (hu : ∀ j, u j ∈ combCheckpointBand) {d : ℝ} (hd : 0 < d) :
    Integrable (combReturnPrefixMax (combReturnPrefixProcess D which label u) n d)
      (Measure.pi fun j => combReturnRowKernel D (label j) (u j)) ∧
    (∫ w, combReturnPrefixMax (combReturnPrefixProcess D which label u) n d w
      ∂Measure.pi (fun j => combReturnRowKernel D (label j) (u j))) ≤ 108000*Real.pi/d := by
  apply comb_return_prefix_penalty_mean (measurable_combReturnPrefixProcess D which label u) _
    (comb_return_conditional_has_prefix_tail h which label u hu) hd
  intro w
  cases which <;> simp [combReturnPrefixProcess, combReturnPrefixDiscrepancy, combReturnPrefix]

#print axioms comb_return_prefix_penalty_mean
#print axioms comb_return_prefix_late_crossing
#print axioms comb_return_conditional_prefix_penalty_mean

end

end GW.LEANFULLC
