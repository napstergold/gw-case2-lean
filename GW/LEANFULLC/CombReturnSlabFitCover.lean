import GW.LEANFULLC.CombReturnSlabCover
import GW.LEANFULLC.CombReturnSlabCrossing
import GW.LEANFULLC.CombReturnSlabPrefixOrder

/-! A signed score on a long enough fitted prefix forces membership
in the common sample event. -/

open MeasureTheory Set Function
open scoped BigOperators

namespace GW.LEANFULLC

open LEANG1 LEANMIX

noncomputable section

theorem comb_return_slab_cover_of_prefix_score {D : CombDesign} (h : D.allowed)
    {n : ℕ} {w : Sample n} {F : ℝ → ℝ} (hF : Monotone F) (backward : Bool)
    {u x e₀ B : ℝ} (hx : 0 < x) (he₀ : 0 ≤ e₀) (he₁ : e₀ ≤ 1/1000)
    (he₂ : e₀ ≤ D.peakWidth) (hB : 0 ≤ B) (hρ : 80*e₀^2 ≤ x/12)
    (hc : 500*D.peakWidth ≤ 1) {r : CombReturnSlabRank n}
    (hr : combReturnSlabOrder backward (combReturnSlabCut backward u x)
      (fun j => combReturnLabel D (w j)) (fun j => (combReturnObserved (w j)).1) r)
    (hpeak : ∀ (j : Fin n) (i : Fin 3), combReturnLabel D (w j) = some i →
      (visitPair (w j).1).1 ∈ combPeakInterval D i)
    (herr : ∀ i z, z ∈ combPeakInterval D i → |F z-z| ≤ e₀)
    {k : Fin (r.1.val+1)} (hk : ⌈combReturnSlabLevel D n x⌉₊ ≤ k.val) :
    let σ : ℝ := if backward then 1 else -1
    let y := u + σ*(3*B+x)
    let J := Finset.univ.filter (fun j : Fin r.1.val => j.val < k.val)
    let L (j : Fin r.1.val) := (combReturnLabel D (w (r.2 j))).getD 0
    let T (j : Fin r.1.val) := (combReturnObserved (w (r.2 j))).2.1
    let U (j : Fin r.1.val) := (combReturnObserved (w (r.2 j))).1
    let M (j : Fin r.1.val) := (combReturnObserved (w (r.2 j))).2.2
    y ∈ Icc (79/100 : ℝ) (87/100) →
    (∀ j ∈ J, |∫ z, (F z-z)*combReturnForcing D (L j) (U j) y z ∂combCoreLaw (L j)| ≤ B) →
    0 ≤ σ * ∑ j ∈ J, combReturnScore (M j) y (F (T j)) →
    w ∈ combReturnSlabFailure D backward u x := by
  classical
  intro σ y J L T U M hy hforce hfit
  have hrow (j : Fin r.1.val) : r.2 j ∈ combReturnSlabRows backward
      (combReturnSlabCut backward u x) (fun i => combReturnLabel D (w i))
        (fun i => (combReturnObserved (w i)).1) := hr.1 ▸ mem_range_self j
  have hU (j : Fin r.1.val) : U j ∈ combCheckpointBand := (hrow j).2.1
  have hT (j : Fin r.1.val) : T j ∈ combPeakInterval D (L j) := by
    have hs := (hrow j).1
    cases hℓ : combReturnLabel D (w (r.2 j)) with
    | none => simp [hℓ] at hs
    | some i => simpa only [L, hℓ, Option.getD_some] using hpeak (r.2 j) i hℓ
  have hside (j : Fin r.1.val) : σ*(U j-u) ≤ x/2 := by
    have hs := (hrow j).2.2
    cases backward
    · change u-x/2 < U j at hs
      change (-1 : ℝ)*(U j-u) ≤ x/2
      linarith only [hs]
    · change U j ≤ u+x/2 at hs
      change (1 : ℝ)*(U j-u) ≤ x/2
      linarith only [hs]
  have hs := comb_return_slab_fit_crossing h J L T U M F hF backward hx he₀ he₁ he₂
    herr (fun j _ => hT j) (fun j _ => hU j) hB hρ hc hy (fun j _ => hside j) hforce hfit
  have hcard : J.card = k.val := (comb_return_slab_prefix_reindex
    (Function.Embedding.refl (Fin r.1.val)) (Nat.le_of_lt_succ k.isLt)
    (J := J) (by intro j; simp [J])).1
  rw [hcard] at hs
  apply Or.inr
  rcases hs with hscore | ⟨i, hi⟩
  · apply comb_return_slab_crossing_mem D backward hr hk none
    change (k.val : ℝ)*(x/12) ≤ |combReturnPrefix
      (fun j (z : ℝ × Bool) => combReturnScore z.2 (U j) z.1) k
      (fun j => (combReturnObserved (w (r.2 j))).2)|
    rw [combReturnPrefix, ← Finset.sum_filter]
    simpa only [J, T, M, ← mul_div_assoc] using hscore
  · apply comb_return_slab_crossing_mem D backward hr hk (some i)
    change (k.val : ℝ)*(x/12) ≤ combReturnPrefixDiscrepancy D i L U k
      (fun j => (combReturnObserved (w (r.2 j))).2)
    rw [comb_return_prefix_discrepancy_eq h _ _ _ _ _ hU]
    simpa only [J, Finset.filter_filter, ← mul_div_assoc] using hi

#print axioms comb_return_slab_cover_of_prefix_score

end

end GW.LEANFULLC
