import GW.LEANFULLC.CombEarlyIncoming
import GW.LEANFULLC.CombEarlyPrefixDrift
import GW.LEANFULLC.CombEarlySample

/-! Split the signed comparison at the buffer and take its three
prefix maxima, with the checkpoint ranks as the outer endpoints. -/

open Finset

namespace GW.LEANFULLC

noncomputable section

def combEarlyPrefixMax (lo hi : ℕ) (value : ℕ → ℝ) : ℝ :=
  let M : NNReal := (Icc lo hi).sup (fun q => ⟨max 0 (value q), le_max_left _ _⟩)
  M

theorem comb_early_le_prefix_max {lo hi q : ℕ} (hq₀ : lo ≤ q) (hq₁ : q ≤ hi)
    (value : ℕ → ℝ) : value q ≤ combEarlyPrefixMax lo hi value := by
  refine (le_max_right 0 (value q)).trans ?_
  exact Finset.le_sup (f := fun q => (⟨max 0 (value q), le_max_left _ _⟩ : NNReal))
    (mem_Icc.2 ⟨hq₀,hq₁⟩)

theorem comb_early_prefix_max_nonneg (lo hi : ℕ) (value : ℕ → ℝ) :
    0 ≤ combEarlyPrefixMax lo hi value := NNReal.coe_nonneg _

/-- A crossing to the left uses a suffix of the buffer and may use
the left exterior. A crossing to the right uses only the right exterior. -/
theorem comb_early_prefix_split {b k n q : ℕ} (hbk : b ≤ k) (hqn : q ≤ n)
    (score : ℕ → ℝ) (Z : Finset ℕ → ℝ) (d cost : ℝ) (hcost : 0 ≤ cost) {P : ℝ}
    (hcompareLeft : q ≤ k → P ≤ ∑ j ∈ Ico q k, score j)
    (hcompareRight : k ≤ q → P ≤ -(∑ j ∈ Ico k q, score j))
    (hleft : ∀ p ≤ b, ∑ j ∈ Ico p b, score j ≤ Z (Ico p b) - (b-p : ℕ)*d)
    (hbuffer : ∀ p ∈ Icc b k, ∑ j ∈ Ico p k, score j ≤ Z (Ico p k)+cost)
    (hright : ∀ p ∈ Icc k n, -(∑ j ∈ Ico k p, score j) ≤ Z (Ico k p)-(p-k : ℕ)*d) :
    P ≤ combEarlyPrefixMax 0 b (fun p => Z (Ico p b)-(b-p : ℕ)*d) +
      combEarlyPrefixMax k n (fun p => Z (Ico k p)-(p-k : ℕ)*d) +
      combEarlyPrefixMax b k (fun p => Z (Ico p k)) + cost := by
  let L := combEarlyPrefixMax 0 b (fun p => Z (Ico p b)-(b-p : ℕ)*d)
  let R := combEarlyPrefixMax k n (fun p => Z (Ico k p)-(p-k : ℕ)*d)
  let W := combEarlyPrefixMax b k (fun p => Z (Ico p k))
  change P ≤ L+R+W+cost
  have hL : 0 ≤ L := comb_early_prefix_max_nonneg _ _ _
  have hR : 0 ≤ R := comb_early_prefix_max_nonneg _ _ _
  have hW : 0 ≤ W := comb_early_prefix_max_nonneg _ _ _
  rcases le_total q k with hqk | hkq
  · have hc := hcompareLeft hqk
    rcases le_total q b with hqb | hbq
    · rw [← sum_Ico_consecutive _ hqb hbk] at hc
      have hl : (∑ j ∈ Ico q b, score j) ≤ L := (hleft q hqb).trans
        (comb_early_le_prefix_max (Nat.zero_le q) hqb (fun p => Z (Ico p b)-(b-p : ℕ)*d))
      have hw : (∑ j ∈ Ico b k, score j) ≤ W+cost :=
        (hbuffer b (mem_Icc.2 ⟨le_rfl,hbk⟩)).trans
          (add_le_add_right (comb_early_le_prefix_max le_rfl hbk (fun p => Z (Ico p k))) cost)
      linarith only [hc,hl,hw,hR]
    · have hw : (∑ j ∈ Ico q k, score j) ≤ W+cost :=
        (hbuffer q (mem_Icc.2 ⟨hbq,hqk⟩)).trans
          (add_le_add_right (comb_early_le_prefix_max hbq hqk (fun p => Z (Ico p k))) cost)
      linarith only [hc,hw,hL,hR]
  · have hr : -(∑ j ∈ Ico k q, score j) ≤ R :=
      (hright q (mem_Icc.2 ⟨hkq,hqn⟩)).trans 
        (comb_early_le_prefix_max hkq hqn (fun p => Z (Ico k p)-(p-k : ℕ)*d))
    linarith only [hcompareRight hkq,hr,hL,hW,hcost]

#print axioms comb_early_le_prefix_max
#print axioms comb_early_prefix_split

end

end GW.LEANFULLC
