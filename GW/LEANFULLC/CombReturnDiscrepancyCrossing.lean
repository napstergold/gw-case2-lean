import GW.LEANFULLC.CombReturnSymmetrization
import Mathlib.Analysis.Convex.Integral

/-! The terminal exponential controls first crossings of the discrepancy. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFULLC

open private integrable_of_envelope from GW.LEANFULLC.CombReturnBoundedDifferences
open private projection_map supremum_abs_bound sum_abs_bound from GW.LEANFULLC.CombReturnSymmetrization
open private centered_cut_bound from GW.LEANFULLC.CombReturnDiscrepancyPrefix
open private prefix_succ from GW.LEANFULLC.CombReturnScoreCrossing

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {I : Type*} [Nonempty I] [Countable I]

private def cutNorm (X : I → Fin n → Ω → ℝ) (c : I → ℝ) (m : ℕ) (w : Fin n → Ω) : ℝ :=
  ⨆ q, |c q + combReturnPrefix (X q) m w|

omit [Nonempty I] in
private theorem cutNorm_measurable {X : I → Fin n → Ω → ℝ}
    (hX : ∀ q j, Measurable (X q j)) (c : I → ℝ) (m : ℕ) :
    Measurable (cutNorm X c m) :=
  Measurable.iSup fun q => ((measurable_combReturnPrefix (hX q) m).const_add (c q)).abs

omit [MeasurableSpace Ω] [Countable I] in
private theorem cutNorm_bound {X : I → Fin n → Ω → ℝ} (hb : ∀ q j x, |X q j x| ≤ 1)
    {c : I → ℝ} {B : ℝ} (hc : ∀ q, |c q| ≤ B) (m : ℕ) (w : Fin n → Ω) :
    |cutNorm X c m w| ≤ B+n := by
  apply supremum_abs_bound
  intro q
  have hm : |combReturnPrefix (X q) m w| ≤ n := by
    unfold combReturnPrefix
    rw [← mul_one (n : ℝ)]
    apply sum_abs_bound
    intro j
    split_ifs
    · exact hb q j (w j)
    · simp
  exact (abs_add_le _ _).trans (add_le_add (hc q) hm)

private theorem terminal_exp_initial (ν : Fin n → Measure Ω)
    [∀ j, IsProbabilityMeasure (ν j)] {X : I → Fin n → Ω → ℝ}
    (hX : ∀ q j, Measurable (X q j)) (hb : ∀ q j x, |X q j x| ≤ 1)
    (hE : ∀ q j, (∫ x, X q j x ∂ν j) = 0) {c : I → ℝ} {B : ℝ} (hc : ∀ q, |c q| ≤ B)
    {a v : ℝ} (ha : 0 < a) (hv : v ≤ ⨆ q, |c q|) :
    ENNReal.ofReal (Real.exp (a*v)) ≤
      ∫⁻ w, ENNReal.ofReal (Real.exp (a*cutNorm X c n w)) ∂Measure.pi ν := by
  let μ := Measure.pi ν
  let Z (w : Fin n → Ω) := Real.exp (a*cutNorm X c n w)
  have exp_integrable {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {M : ℝ}
      (hM : ∀ w, |f w| ≤ M) : Integrable (fun w => Real.exp (f w)) μ := by
    apply integrable_of_envelope (Real.measurable_exp.comp hf) (B := Real.exp M)
    intro w
    change |Real.exp (f w)| ≤ _
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hM w))
  have hZ : Integrable Z μ := by
    apply exp_integrable (measurable_const.mul (cutNorm_measurable hX c n))
      (M := a*(B+n))
    intro w
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (cutNorm_bound hb hc n w) ha.le
  have hprefix (q : I) : (∫ w, combReturnPrefix (X q) n w ∂μ) = 0 := by
    unfold combReturnPrefix
    simp only [Fin.is_lt, ↓reduceIte]
    rw [integral_finset_sum]
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [← integral_map (measurable_pi_apply j).aemeasurable (hX q j).aestronglyMeasurable,
        projection_map ν j, hE q j]
    · exact fun j _ => integrable_of_envelope ((hX q j).comp (measurable_pi_apply j)) (fun w => hb q j (w j))
  have hpoint (q : I) : Real.exp (a*|c q|) ≤ ∫ w, Z w ∂μ := by
    let d : ℝ := if 0 ≤ c q then 1 else -1
    let f (w : Fin n → Ω) := a*(d*(c q + combReturnPrefix (X q) n w))
    have hD (r : ℝ) : |d*r| = |r| := by dsimp [d]; split_ifs <;> simp
    have hf : Measurable f := measurable_const.mul
      (measurable_const.mul ((measurable_combReturnPrefix (hX q) n).const_add _))
    have hzm (w : Fin n → Ω) : |c q + combReturnPrefix (X q) n w| ≤ cutNorm X c n w := by
      apply le_ciSup (f := fun r => |c r + combReturnPrefix (X r) n w|) _ q
      refine ⟨B+n, fun _ ⟨r, hr⟩ => hr ▸ ?_⟩
      have hb' : |combReturnPrefix (X r) n w| ≤ n := by
        simp only [combReturnPrefix, Fin.is_lt, ↓reduceIte]
        simpa only [mul_one] using sum_abs_bound (fun j => hb r j (w j))
      exact (abs_add_le _ _).trans (add_le_add (hc r) hb')
    have hfb (w : Fin n → Ω) : |f w| ≤ a*(B+n) := by
      rw [show f w = a*(d*(c q+combReturnPrefix (X q) n w)) by rfl, abs_mul, abs_of_pos ha, hD]
      exact mul_le_mul_of_nonneg_left
        ((hzm w).trans ((le_abs_self _).trans (cutNorm_bound hb hc n w))) ha.le
    have hmean : (∫ w, f w ∂μ) = a*|c q| := by
      simp only [f, integral_const_mul]
      rw [integral_add (integrable_const _) (integrable_of_envelope (measurable_combReturnPrefix (hX q) n)
        (fun w => by
          simp only [combReturnPrefix, Fin.is_lt, ↓reduceIte]
          simpa only [mul_one] using sum_abs_bound (fun j => hb q j (w j)))), hprefix]
      simp only [integral_const, measureReal_univ_eq_one, one_smul, add_zero]
      congr 1
      dsimp [d]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    have hexp : Integrable (fun w => Real.exp (f w)) μ := exp_integrable hf hfb
    rw [← hmean]
    calc
      _ ≤ ∫ w, Real.exp (f w) ∂μ := convexOn_exp.map_integral_le
        Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
        (integrable_of_envelope hf hfb) hexp
      _ ≤ _ := integral_mono hexp hZ fun w => Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hD _).symm ▸ hzm w)) ha.le)
  have hp : 0 < ∫ w, Z w ∂μ := (Real.exp_pos _).trans_le (hpoint (Classical.choice ‹Nonempty I›))
  have hl : v ≤ (Real.log (∫ w, Z w ∂μ))/a := hv.trans (ciSup_le fun q =>
    (le_div_iff₀ ha).2 (by rw [mul_comm]; exact (Real.le_log_iff_exp_le hp).2 (hpoint q)))
  rw [← ofReal_integral_eq_lintegral_ofReal hZ (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal ((Real.le_log_iff_exp_le hp).1
    (by rw [mul_comm]; exact (le_div_iff₀ ha).1 hl))

private def cutCrossing (X : I → Fin n → Ω → ℝ) (c : I → ℝ) (v : ℝ) :
    Set (Fin n → Ω) := {w | ∃ m : Fin (n+1), v ≤ cutNorm X c m w}

omit [Nonempty I] in
private theorem cutCrossing_measurable {X : I → Fin n → Ω → ℝ}
    (hX : ∀ q j, Measurable (X q j)) (c : I → ℝ) (v : ℝ) :
    MeasurableSet (cutCrossing X c v) := by
  rw [show cutCrossing X c v = ⋃ m : Fin (n+1), {w | v ≤ cutNorm X c m w} by
    ext w; simp [cutCrossing]]
  exact MeasurableSet.iUnion fun m => measurableSet_le measurable_const (cutNorm_measurable hX c m)

set_option maxHeartbeats 800000 in
/-- Integrating the terminal exponential gives a maximal bound. The
induction exposes one row and either crosses immediately or restarts
with its contributions added to the offsets. -/
private theorem cutCrossing_exp (ν : Fin n → Measure Ω)
    [∀ j, IsProbabilityMeasure (ν j)] {X : I → Fin n → Ω → ℝ}
    (hX : ∀ q j, Measurable (X q j)) (hb : ∀ q j x, |X q j x| ≤ 1)
    (hE : ∀ q j, (∫ x, X q j x ∂ν j) = 0) {c : I → ℝ} {B : ℝ} (hc : ∀ q, |c q| ≤ B)
    {a : ℝ} (ha : 0 < a) (v : ℝ) :
    ENNReal.ofReal (Real.exp (a*v)) * Measure.pi ν (cutCrossing X c v) ≤
      ∫⁻ w, ENNReal.ofReal (Real.exp (a*cutNorm X c n w)) ∂Measure.pi ν := by
  have early {N : ℕ} (ν : Fin N → Measure Ω) [∀ j, IsProbabilityMeasure (ν j)]
      {X : I → Fin N → Ω → ℝ} (hX : ∀ q j, Measurable (X q j)) (hb : ∀ q j x, |X q j x| ≤ 1)
      (hE : ∀ q j, (∫ x, X q j x ∂ν j) = 0) {c : I → ℝ} {B : ℝ} (hc : ∀ q, |c q| ≤ B)
      (hv : v ≤ ⨆ q, |c q|) :
      ENNReal.ofReal (Real.exp (a*v)) * Measure.pi ν (cutCrossing X c v) ≤
        ∫⁻ w, ENNReal.ofReal (Real.exp (a*cutNorm X c N w)) ∂Measure.pi ν :=
    (mul_le_mul_left' prob_le_one _).trans ((mul_one _).trans_le (terminal_exp_initial ν hX hb hE hc ha hv))
  induction n generalizing c B with
  | zero =>
    by_cases v₀ : v ≤ ⨆ q, |c q|
    · exact early ν hX hb hE hc v₀
    have hs : cutCrossing X c v = ∅ := by ext w; simp [cutCrossing, cutNorm, combReturnPrefix, v₀]
    simp [hs]
  | succ n ih =>
    by_cases v₀ : v ≤ ⨆ q, |c q|
    · exact early ν hX hb hE hc v₀
    let ν' : Fin n → Measure Ω := fun j => ν j.succ
    let X' (q : I) (j : Fin n) := X q j.succ
    let c' (x : Ω) (q : I) := c q + X q 0 x
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Ω) 0
    let U := e.symm ⁻¹' cutCrossing X c v
    let F (p : Ω × (Fin n → Ω)) :=
      ENNReal.ofReal (Real.exp (a*cutNorm X c (n+1) (e.symm p)))
    have he : MeasurePreserving e (Measure.pi ν) ((ν 0).prod (Measure.pi ν')) := by
      simpa only [ν', Fin.succAbove_zero] using measurePreserving_piFinSuccAbove ν 0
    have hU : MeasurableSet U := e.symm.measurable (cutCrossing_measurable hX c v)
    have hF : Measurable F :=
      (Real.measurable_exp.comp (measurable_const.mul ((cutNorm_measurable hX c _).comp e.symm.measurable))).ennreal_ofReal
    have he' (x : Ω) (w : Fin n → Ω) : e.symm (x,w) = Fin.cons x w := by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]
    have hs (x : Ω) (w : Fin n → Ω) (m : ℕ) :
        cutNorm X c (m+1) (e.symm (x,w)) = cutNorm X' (c' x) m w := by
      simp only [he', cutNorm, prefix_succ, c', X', add_assoc]
    have hsec (x : Ω) : Prod.mk x ⁻¹' U = cutCrossing X' (c' x) v := by
      ext w
      simp only [U, mem_preimage, cutCrossing, mem_setOf_eq]
      constructor
      · rintro ⟨m, hm⟩
        refine Fin.cases ?_ (fun j hj => ⟨j, ?_⟩) m hm
        · simp [cutNorm, combReturnPrefix, v₀]
        · simpa only [Fin.val_succ, hs] using hj
      · rintro ⟨m, hm⟩
        exact ⟨m.succ, by simpa only [Fin.val_succ, hs] using hm⟩
    have hc' (x : Ω) (q : I) : |c' x q| ≤ B+1 :=
      (abs_add_le _ _).trans (add_le_add (hc q) (hb q 0 x))
    calc
      _ = ENNReal.ofReal (Real.exp (a*v)) * ((ν 0).prod (Measure.pi ν')) U := by
        rw [← (he.symm e).map_eq, e.symm.map_apply]
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (a*v)) * Measure.pi ν' (Prod.mk x ⁻¹' U) ∂ν 0 := by
        rw [Measure.prod_apply hU, lintegral_const_mul _
          (measurable_measure_prodMk_left hU)]
      _ ≤ ∫⁻ x, ∫⁻ w, F (x,w) ∂Measure.pi ν' ∂ν 0 := by
        apply lintegral_mono
        intro x
        simp only [hsec, F, hs]
        exact ih ν' (X := X') (c := c' x) (fun q j => hX q j.succ) (fun q j => hb q j.succ)
          (fun q j => hE q j.succ) (hc' x)
      _ = ∫⁻ p, F p ∂(ν 0).prod (Measure.pi ν') := (lintegral_prod _ hF.aemeasurable).symm
      _ = _ := (he.symm e).lintegral_comp_emb e.symm.measurableEmbedding
        (fun w => ENNReal.ofReal (Real.exp (a*cutNorm X c (n+1) w)))

/-- The first inequality in (S10.10) for each of the three label
discrepancies under the conditional product in second-visit order. -/
theorem comb_return_conditional_discrepancy_crossing {D : CombDesign} (h : D.allowed)
    (i : Fin 3) (label : Fin n → Fin 3) (u : Fin n → ℝ) {H v : ℝ}
    (hH : (n : ℝ) ≤ H) (hH0 : 0 < H) (hv : 0 ≤ v) :
    Measure.pi (fun j => combReturnRowKernel D (label j) (u j))
      {w | ∃ m : Fin (n+1), v ≤ combReturnPrefixDiscrepancy D i label u m w} ≤
      30 * ENNReal.ofReal (Real.exp (-(v^2/(1800*H)))) := by
  letI (j : Fin n) := comb_return_row_markov h (label j)
  let ν (j : Fin n) := combReturnRowKernel D (label j) (u j)
  let μ := Measure.pi ν
  let R := combReturnPrefixDiscrepancy D i label u n
  let m := ∫ w, R w ∂μ
  let E := {w | ∃ k : Fin (n+1), v ≤ combReturnPrefixDiscrepancy D i label u k w}
  have hX := fun q j => measurable_combReturnCenteredCut D i label u q j
  have hM := comb_return_discrepancy_subgaussian h i label u
  have hm : m ≤ 6*Real.sqrt H := comb_return_discrepancy_mean h i label u hH hH0
  have hnorm (k : ℕ) (w : Fin n → ℝ × Bool) :
      cutNorm (combReturnCenteredCut D i label u) (fun _ => 0) k w = combReturnPrefixDiscrepancy D i label u k w := by
    simp only [cutNorm, zero_add, combReturnPrefixDiscrepancy]
  change μ E ≤ _
  apply comb_return_discrepancy_tail_constants hH0 hv prob_le_one
  intro a ha
  have hfirst : ENNReal.ofReal (Real.exp (a*v)) * μ E ≤
      ∫⁻ w, ENNReal.ofReal (Real.exp (a*R w)) ∂μ := by
    have hfirst := cutCrossing_exp ν hX (centered_cut_bound h i label u)
      (comb_return_cut_centered h i label u) (c := fun _ => 0) (B := 0) (by simp) ha v
    simpa only [cutCrossing, hnorm, R, E, μ] using hfirst
  have hfactor (w : Fin n → ℝ × Bool) :
      Real.exp (a*R w) = Real.exp (a*m)*Real.exp (a*(R w-m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hi : Integrable (fun w => Real.exp (a*R w)) μ := by
    simp_rw [hfactor]
    exact (hM.integrable_exp_mul a).const_mul _
  have hexp : (∫⁻ w, ENNReal.ofReal (Real.exp (a*R w)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (6*a*Real.sqrt H+H*a^2/2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [hfactor, integral_const_mul]
    change Real.exp (a*m) * mgf (fun w => R w-m) μ a ≤ _
    have hmgf : mgf (fun w => R w-m) μ a ≤ Real.exp ((n : ℝ)*a^2/2) := by
      simpa using hM.mgf_le a
    calc
      _ ≤ Real.exp (a*m)*Real.exp ((n : ℝ)*a^2/2) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith only [mul_le_mul_of_nonneg_left hm ha.le,
          mul_le_mul_of_nonneg_right hH (sq_nonneg a)]
  calc
    _ = ENNReal.ofReal (Real.exp (-(a*v))) *
        (ENNReal.ofReal (Real.exp (a*v))*μ E) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(a*v))) *
        ENNReal.ofReal (Real.exp (6*a*Real.sqrt H+H*a^2/2)) :=
      mul_le_mul_left' (hfirst.trans hexp) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring

#print axioms comb_return_conditional_discrepancy_crossing

end

end GW.LEANFULLC
