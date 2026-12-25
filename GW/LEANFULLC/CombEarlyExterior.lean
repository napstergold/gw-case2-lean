import GW.LEANFULLC.CombEarlyProduct
import GW.LEANFULLC.CombEarlySeparation
import GW.LEANFULLC.CombEarlyVariance

/-! The two truncated exterior comparisons use disjoint rank sets
when the cells are separated by enough complete teeth. -/

open MeasureTheory ProbabilityTheory Finset

namespace GW.LEANFULLC

noncomputable section

abbrev CombRankRow := ℝ × Bool

/-- Select the rows of a half-open rank interval, in either order. -/
def combEarlyRanks {n : ℕ} (lo hi : ℕ) (hhi : hi ≤ n) (backward : Bool) :
    Fin (hi-lo) ↪ Fin n where
  toFun a := ⟨if backward then hi-1-a.val else lo+a.val, by
    have ha := a.isLt
    cases backward <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega⟩
  inj' := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    apply Fin.ext
    have he := congrArg Fin.val hab
    cases backward <;> simp only [Bool.false_eq_true, if_false, if_true] at he <;> omega

/-- One exterior maximum stopped after at most H rows. -/
def combEarlyStretch {n m : ℕ} (D : CombDesign) (label : Fin n → Fin 3) (u : Fin n → ℝ)
    (e : Fin m ↪ Fin n) (H : ℕ) (d : ℝ) (w : Fin n → CombRankRow) : ℝ :=
  combReturnPrefixMax (fun j x =>
    ∑ i : Option (Fin 3), combReturnPrefixProcess D i (label ∘ e) (u ∘ e) j x)
    (min m H) d (w ∘ e)

theorem measurable_combEarlyStretch {n m : ℕ} (D : CombDesign)
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (e : Fin m ↪ Fin n) (H : ℕ) (d : ℝ) :
    Measurable (combEarlyStretch D label u e H d) := by
  apply (measurable_combReturnPrefixMax (fun j =>
    Finset.measurable_sum _ fun i _ => measurable_combReturnPrefixProcess D i _ _ j) _ _).comp
  exact measurable_pi_lambda _ fun i => measurable_pi_apply (e i)

private theorem prefix_agree {Ω : Type*} {m j : ℕ} (X : Fin m → Ω → ℝ) {w w' : Fin m → Ω}
    (h : ∀ a : Fin m, a.val < j → w a = w' a) :
    combReturnPrefix X j w = combReturnPrefix X j w' := by
  unfold combReturnPrefix
  apply sum_congr rfl
  intro a _
  by_cases ha : a.val < j
  · rw [if_pos ha, if_pos ha, h a ha]
  · rw [if_neg ha, if_neg ha]

theorem comb_early_stretch_agree {n m : ℕ} (D : CombDesign)
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (e : Fin m ↪ Fin n) (H : ℕ) (d : ℝ)
    {w w' : Fin n → CombRankRow} (h : ∀ a : Fin m, a.val < H → w (e a) = w' (e a)) :
    combEarlyStretch D label u e H d w = combEarlyStretch D label u e H d w' := by
  unfold combEarlyStretch combReturnPrefixMax
  apply iSup_congr
  intro j
  congr 2
  apply sum_congr rfl
  intro i _
  have hj : j.val ≤ H := (Nat.lt_succ_iff.mp j.isLt).trans (min_le_right _ _)
  have hw (a : Fin m) (ha : a.val < j.val) : (w ∘ e) a = (w' ∘ e) a :=
    h a (ha.trans_le hj)
  cases i with
  | none => exact congrArg abs (prefix_agree _ hw)
  | some i =>
    unfold combReturnPrefixProcess combReturnPrefixDiscrepancy
    exact iSup_congr fun _ => congrArg abs (prefix_agree _ hw)

/-- The truncated exterior uses ranks from b-H through k+H-1.
The buffer lies between b and k. -/
def combEarlyExterior {n : ℕ} (D : CombDesign) (label : Fin n → Fin 3) (u : Fin n → ℝ)
    (b k : ℕ) (hb : b ≤ n) (H : ℕ) (d : ℝ) : (Fin n → CombRankRow) → ℝ :=
  combEarlyStretch D label u (combEarlyRanks 0 b hb true) H d +
  combEarlyStretch D label u (combEarlyRanks k n le_rfl false) H d

theorem measurable_combEarlyExterior {n : ℕ} (D : CombDesign)
    (label : Fin n → Fin 3) (u : Fin n → ℝ) {b k : ℕ} (hb : b ≤ n) (H : ℕ) (d : ℝ) :
    Measurable (combEarlyExterior D label u b k hb H d) :=
  (measurable_combEarlyStretch ..).add (measurable_combEarlyStretch ..)

theorem comb_early_exterior_agree {n : ℕ} (D : CombDesign) (label : Fin n → Fin 3)
    (u : Fin n → ℝ) {b k : ℕ} (hbk : b ≤ k) (hb : b ≤ n) (H : ℕ) (d : ℝ)
    {w w' : Fin n → CombRankRow}
    (h : ∀ a : Fin n, b-H ≤ a.val → a.val < k+H → w a = w' a) :
    combEarlyExterior D label u b k hb H d w = combEarlyExterior D label u b k hb H d w' := by
  have hpath {m : ℕ} (e : Fin m ↪ Fin n)
      (he : ∀ a : Fin m, a.val < H → b-H ≤ (e a).val ∧ (e a).val < k+H) :=
    comb_early_stretch_agree D label u e H d (fun a ha => h _ (he a ha).1 (he a ha).2)
  simp only [combEarlyExterior, Pi.add_apply]
  apply congrArg₂ (· + ·)
  · apply hpath
    intro a ha
    have ha' := a.isLt
    change b-H ≤ b-1-a.val ∧ b-1-a.val < k+H
    omega
  · apply hpath
    intro a ha
    change b-H ≤ k+a.val ∧ k+a.val < k+H
    omega

/-- If the buffers are separated by twice the horizon, the two exterior
maxima are independent under the conditional product. -/
theorem comb_early_exterior_indep {n : ℕ} (D : CombDesign) (label : Fin n → Fin 3)
    (u : Fin n → ℝ) (ν : Fin n → Measure CombRankRow) [∀ i, IsProbabilityMeasure (ν i)]
    {b k b' k' : ℕ} (hb : b ≤ n) (hb' : b' ≤ n) (hbk : b ≤ k) (hbk' : b' ≤ k')
    {H : ℕ} (hsep : k + 2*H ≤ b') (d : ℝ) :
    IndepFun (combEarlyExterior D label u b k hb H d) (combEarlyExterior D label u b' k' hb' H d)
      (Measure.pi ν) := by
  let S (l r : ℕ) := (univ : Finset (Fin n)).filter (fun i => l ≤ i.val ∧ i.val < r)
  apply comb_early_indep_of_agree ν (A := S (b-H) (k+H)) (B := S (b'-H) (k'+H))
  · apply Finset.disjoint_left.2
    intro a ha ha'
    have h₁ := (mem_filter.1 ha).2
    have h₂ := (mem_filter.1 ha').2
    omega
  · exact measurable_combEarlyExterior D label u hb H d
  · exact measurable_combEarlyExterior D label u hb' H d
  · intro w w' hw
    exact comb_early_exterior_agree D label u hbk hb H d fun a hl hr =>
      hw a (mem_filter.2 ⟨mem_univ _,hl,hr⟩)
  · intro w w' hw
    exact comb_early_exterior_agree D label u hbk' hb' H d fun a hl hr =>
      hw a (mem_filter.2 ⟨mem_univ _,hl,hr⟩)

#print axioms comb_early_stretch_agree
#print axioms comb_early_exterior_agree
#print axioms comb_early_exterior_indep

end

end GW.LEANFULLC
