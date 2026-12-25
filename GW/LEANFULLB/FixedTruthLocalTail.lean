import GW.LEANFULLB.FixedTruthCounts

/-! The tail part of the local likelihood comparison in either tail orientation. -/

open Set

namespace GW.LEANFULLB

open LEANMIX (Cell cellMass)
open LEANFULLA (taggedCell)

/-- The tail score loses at least the minimum error in the block for each
counted tail row. The same inequality holds for either observed tail mark. -/
theorem fixed_truth_tail_score_decay {n : ℕ} {row : Rows Cell n} {F : ℝ → ℝ}
    {S : Set ℝ} {d : ℝ} (hd : 0 ≤ d) (right : Bool)
    (hfit : ∀ x, F x ∈ Icc 0 1)
    (hunit : S ⊆ Ioo 0 1) (herr : ∀ x ∈ S, d ≤ F x-x)
    (hpos : ∀ i, 0 < cellMass F (row i)) :
    (∑ i, (match row i with
      | .inl _ | .inr (.inr _) => blockRowScore S F (row i) - blockRowScore S id (row i)
      | .inr (.inl _) => 0)) ≤ -d * fixedTruthTailCount row right S := by
  classical
  have hrecip {p q : ℝ} (hp : p ∈ Ioc 0 1) (hq : q ∈ Ioc 0 1) (h : d ≤ p-q) :
      1/p - 1/q ≤ -d := by
    have hprod : p*q ≤ 1 :=
      (mul_le_mul_of_nonneg_right hp.2 hq.1.le).trans (by simpa using hq.2)
    have hdprod : d*(p*q) ≤ d := (mul_le_mul_of_nonneg_left hprod hd).trans_eq (mul_one d)
    have he : 1/p - 1/q = -(p-q)/(p*q) := by
      field_simp [hp.1.ne', hq.1.ne']
    rw [he, div_le_iff₀ (mul_pos hp.1 hq.1)]
    linarith only [h, hdprod, neg_mul d (p*q)]
  rw [fixedTruthTailCount, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hf := hpos i
  generalize row i = c at hf ⊢
  rcases c with x | ⟨t,u⟩ | x
  · by_cases hx : x ∈ S
    · have hb : 1/F x - 1/x ≤ -d :=
        hrecip ⟨hf, (hfit x).2⟩ ⟨(hunit hx).1, (hunit hx).2.le⟩ (herr x hx)
      rw [one_div, one_div] at hb
      cases right <;> simp [blockRowScore, blockDirection, cellSlope, cellMass,
        fixedTruthTailTag, taggedCell, Set.indicator, hx] <;>
        first | exact hb | linarith
    · cases right <;> simp [blockRowScore, blockDirection, cellSlope,
        fixedTruthTailTag, taggedCell, Set.indicator, hx]
  · cases right <;> simp [fixedTruthTailTag, taggedCell, Set.indicator]
  · by_cases hx : x ∈ S
    · have hn : d ≤ (1-x) - (1-F x) := by linarith [herr x hx]
      have hb : 1/(1-x) - 1/(1-F x) ≤ -d :=
        hrecip ⟨sub_pos.mpr (hunit hx).2, by linarith [(hunit hx).1]⟩
          ⟨hf, by linarith [(hfit x).1]⟩ hn
      have hb' : -(1-F x)⁻¹ - -(1-x)⁻¹ ≤ -d := by
        simpa only [one_div, sub_neg_eq_add, neg_add_eq_sub] using hb
      cases right <;> simp [blockRowScore, blockDirection, cellSlope, cellMass, div_eq_mul_inv,
        fixedTruthTailTag, taggedCell, Set.indicator, hx] <;>
        first | exact hb' | linarith
    · cases right <;> simp [blockRowScore, blockDirection, cellSlope,
        fixedTruthTailTag, taggedCell, Set.indicator, hx]

/-- A half-length open-left subinterval supplies the count needed for
the original open-right comparison block. -/
theorem fixed_truth_local_tail_drift {n : ℕ} {row : Rows Cell n} {F : ℝ → ℝ}
    (right : Bool) {a ℓ c d : ℝ} (hℓ : 0 < ℓ) (hd : 0 ≤ d)
    (hfit : ∀ x, F x ∈ Icc 0 1) (hunit : Ico a (a+ℓ) ⊆ Ioo 0 1)
    (herr : ∀ x ∈ Ico a (a+ℓ), d ≤ F x-x)
    (hpos : ∀ i, 0 < cellMass F (row i))
    (hcount : c*((n : ℝ)*((a+ℓ/2)-a)) ≤ fixedTruthTailCount row right (Ioc a (a+ℓ/2))) :
    (∑ i, (match row i with
      | .inl _ | .inr (.inr _) =>
        blockRowScore (Ico a (a+ℓ)) F (row i) - blockRowScore (Ico a (a+ℓ)) id (row i)
      | .inr (.inl _) => 0)) ≤ -(c/2)*((n : ℝ)*ℓ)*d := by
  have hsub : Ioc a (a+ℓ/2) ⊆ Ico a (a+ℓ) := fun x hx =>
    ⟨hx.1.le, hx.2.trans_lt (by linarith)⟩
  have hmono : fixedTruthTailCount row right (Ioc a (a+ℓ/2)) ≤
      fixedTruthTailCount row right (Ico a (a+ℓ)) := by
    classical
    apply Finset.sum_le_sum
    intro i _
    exact indicator_le_indicator_of_subset
      (prod_mono Subset.rfl (prod_mono hsub hsub)) (fun _ => zero_le_one) _
  have h := mul_le_mul_of_nonpos_left (hcount.trans hmono) (neg_nonpos.mpr hd)
  refine (fixed_truth_tail_score_decay hd right hfit hunit herr hpos).trans ?_
  convert h using 1
  ring

#print axioms fixed_truth_tail_score_decay
#print axioms fixed_truth_local_tail_drift

end GW.LEANFULLB
