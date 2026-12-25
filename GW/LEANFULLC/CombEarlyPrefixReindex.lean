import GW.LEANFULLC.CombEarlyPrefixSplit
import GW.LEANFULLC.CombReturnPrefixMoments

/-! Reindex the deterministic rank maxima by lengths so they can use
the conditional bounds of (S10.10). -/

open Finset

namespace GW.LEANFULLC

noncomputable section

theorem comb_early_prefix_max_le {lo hi : ℕ} {value : ℕ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ p ∈ Icc lo hi, value p ≤ b) :
    combEarlyPrefixMax lo hi value ≤ b := by
  let B : NNReal := ⟨b,hb⟩
  change (↑((Icc lo hi).sup (fun p => (⟨max 0 (value p),le_max_left _ _⟩ : NNReal))) : ℝ) ≤ ↑B
  apply NNReal.coe_le_coe.2
  apply Finset.sup_le
  intro p hp
  exact NNReal.coe_le_coe.1 (max_le hb (h p hp))

theorem comb_early_prefix_max_reindex {lo hi : ℕ} (hlo : lo ≤ hi) (value : ℕ → ℝ)
    (backward : Bool) (d : ℝ) :
    let p := fun m : ℕ => if backward then hi-m else lo+m
    let m := fun p : ℕ => if backward then hi-p else p-lo
    combEarlyPrefixMax lo hi (fun q => value q-(m q : ℝ)*d) =
      combReturnPrefixMax (Ω := Unit) (fun k _ => value (p k)) (hi-lo) d () := by
  intro p m
  let X (k : ℕ) (_ : Unit) := value (p k)
  have hp (k : ℕ) (hk : k ≤ hi-lo) : p k ∈ Icc lo hi ∧ m (p k) = k := by
    cases backward <;> simp only [p,m,mem_Icc, Bool.false_eq_true,if_false,if_true] <;> omega
  have hm (q : ℕ) (hq : q ∈ Icc lo hi) : m q ≤ hi-lo ∧ p (m q) = q := by
    have hq' := mem_Icc.1 hq
    cases backward <;> simp only [p,m,Bool.false_eq_true,if_false,if_true] <;> omega
  change _ = combReturnPrefixMax X (hi-lo) d ()
  apply le_antisymm
  · apply comb_early_prefix_max_le (combReturnPrefixMax_nonneg X _ _ _)
    intro q hq
    have hq' := hm q hq
    let i : Fin (hi-lo+1) := ⟨m q, by omega⟩
    have hterm :
        max (X i ()-(i.val:ℝ)*d) 0 ≤ combReturnPrefixMax X (hi-lo) d () :=
      le_ciSup (f := fun j : Fin (hi-lo+1) => max (X j ()-(j.val:ℝ)*d) 0)
        (Finite.bddAbove_range _) i
    exact (le_max_left (value q-(m q:ℝ)*d) 0).trans
      (by simpa only [i,X,hq'.2] using hterm)
  · unfold combReturnPrefixMax
    apply ciSup_le
    intro i
    have hk : i.val ≤ hi-lo := by omega
    obtain ⟨hpi,hmi⟩ := hp i.val hk
    apply max_le _ (comb_early_prefix_max_nonneg _ _ _)
    simpa only [X,hmi] using
      (comb_early_le_prefix_max (mem_Icc.1 hpi).1 (mem_Icc.1 hpi).2
        (fun q => value q-(m q:ℝ)*d))

/-- Divide the drift across the score and the three discrepancy
processes before applying their separate maximum inequalities. -/
theorem comb_early_prefix_sum_le {ι Ω : Type*} (J : Finset ι)
    (Z : ι → ℕ → Ω → ℝ) (d : ι → ℝ) (k : ℕ) (w : Ω) :
    combReturnPrefixMax (fun m x => ∑ i ∈ J, Z i m x) k (∑ i ∈ J, d i) w ≤
      ∑ i ∈ J, combReturnPrefixMax (Z i) k (d i) w := by
  unfold combReturnPrefixMax
  apply ciSup_le
  intro m
  have h0 : 0 ≤ ∑ i ∈ J, combReturnPrefixMax (Z i) k (d i) w :=
    sum_nonneg fun i _ => combReturnPrefixMax_nonneg (Z i) k (d i) w
  apply max_le _ h0
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have hterm := le_ciSup
    (f := fun j : Fin (k+1) => max (Z i j w-(j.val:ℝ)*d i) 0) (Finite.bddAbove_range _) m
  exact (le_max_left _ _).trans hterm

#print axioms comb_early_prefix_max_le
#print axioms comb_early_prefix_max_reindex
#print axioms comb_early_prefix_sum_le

end

end GW.LEANFULLC
