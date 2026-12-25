import GW.LEANFULLC.CombReturnDyadic

/-! Four crossing events cover a return slab with enough rows. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

noncomputable section

/-- The score comparison leaves a drift of at least `5 m x / 12` after
the nuisance term cancels. One of the oracle score or discrepancies
must therefore cross `m x / 12`. The argument uses the score signed
in the direction of the test, so it applies to either side. -/
theorem comb_return_slab_forces_crossing {m x ρ c s : ℝ} {R : Fin 3 → ℝ}
    (hm : 0 ≤ m) (hx : 0 ≤ x) (hρ : ρ ≤ x/12) (hc : c ≤ 1)
    (hR : ∀ i, 0 ≤ R i)
    (hscore : m*(x/2-ρ) ≤ s + c*(∑ i, R i)) :
    m*x/12 ≤ |s| ∨ ∃ i, m*x/12 ≤ R i := by
  by_contra! h
  have hr : (∑ i : Fin 3, R i) ≤ 3*(m*x/12) := by
    calc
      _ ≤ ∑ _i : Fin 3, 1*(m*x/12) := Finset.sum_le_sum fun i _ => by simpa using (h.2 i).le
      _ = _ := by simp
  have hr₀ : 0 ≤ ∑ i, R i := Finset.sum_nonneg fun i _ => hR i
  have hcs : c * (∑ i, R i) ≤ ∑ i, R i := by
    simpa using mul_le_mul_of_nonneg_right hc hr₀
  have hdrift := mul_le_mul_of_nonneg_left hρ hm
  have hx₀ := mul_nonneg hm hx
  nlinarith only [hscore, hcs, hr, hdrift, hx₀, le_abs_self s, h.1]

/-- At a conditionally fixed cut, the union of the four late crossings
has measure at most `240 exp(-H*x²/518400)`. The slab count determines
which lower bound on the length `H` can be used. -/
theorem comb_return_conditional_slab_tail {D : CombDesign} (h : D.allowed) {n : ℕ}
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ j, u j ∈ combCheckpointBand)
    {H : ℕ} (hH : 0 < H) {x : ℝ} (hx : 0 < x) :
    Measure.pi (fun j => combReturnRowKernel D (label j) (u j))
      {w | ∃ m : Fin (n+1), H ≤ m.val ∧ ∃ which : Option (Fin 3),
        (m.val : ℝ)*(x/12) ≤ combReturnPrefixProcess D which label u m w} ≤
      ENNReal.ofReal (240*Real.exp (-((H : ℝ)*x^2/518400))) := by
  let ν (j : Fin n) := combReturnRowKernel D (label j) (u j)
  letI (j : Fin n) := comb_return_row_markov h (label j)
  let E (which : Option (Fin 3)) : Set (Fin n → ℝ × Bool) :=
    {w | ∃ m : Fin (n+1), H ≤ m.val ∧
        (m.val : ℝ)*(x/12) ≤ combReturnPrefixProcess D which label u m w}
  have he : {w | ∃ m : Fin (n+1), H ≤ m.val ∧ ∃ which : Option (Fin 3),
        (m.val : ℝ)*(x/12) ≤ combReturnPrefixProcess D which label u m w} = ⋃ which, E which := by
    ext w
    simp only [mem_setOf_eq, mem_iUnion, E]
    exact ⟨fun ⟨m, hm, which, hw⟩ => ⟨which, m, hm, hw⟩,
      fun ⟨which, m, hm, hw⟩ => ⟨m, hm, which, hw⟩⟩
  change Measure.pi ν _ ≤ _
  rw [he]
  have htail (which : Option (Fin 3)) :
      Measure.pi ν (E which) ≤ ENNReal.ofReal (60*Real.exp (-((H : ℝ)*x^2/518400))) := by
    simpa only [show (H : ℝ)*(x/12)^2/3600 = (H : ℝ)*x^2/518400 by ring] using
      comb_return_prefix_late_crossing
        (comb_return_conditional_has_prefix_tail h which label u hu) hH
        (show 0 < x/12 by positivity)
  calc
    _ ≤ ∑' which, Measure.pi ν (E which) := measure_iUnion_le _
    _ ≤ ∑' _which : Option (Fin 3), ENNReal.ofReal (60*Real.exp (-((H : ℝ)*x^2/518400))) :=
      ENNReal.tsum_le_tsum htail
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      norm_num only [nsmul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
      rw [← show ENNReal.ofReal 4 = 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      ring

#print axioms comb_return_slab_forces_crossing
#print axioms comb_return_conditional_slab_tail

end

end GW.LEANFULLC
