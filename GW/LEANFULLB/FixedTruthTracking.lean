import GW.LEANFULLB.Interpolation

/-! The finite-sample score and curvature comparison in S15.2. -/

open Set
open scoped BigOperators

namespace GW.LEANFULLB

open LEANMIX (Cell cellMass)

noncomputable def blockDirection (S : Set ℝ) : ℝ → ℝ := by
  classical
  exact S.indicator (fun _ => 1)

noncomputable def blockRowScore (S : Set ℝ) (F : ℝ → ℝ) (c : Cell) : ℝ :=
  cellSlope (blockDirection S) c / cellMass F c

/-- Only rows with one endpoint in the block contribute curvature. For a
middle row, the controlling gap is at the fit whose reciprocal can increase. -/
noncomputable def trackingWeight (S : Set ℝ) (f g : ℝ → ℝ) : Cell → ℝ := by
  classical
  exact fun
    | .inl x => if x ∈ S then 1 / (f x * g x) else 0
    | .inr (.inr x) => if x ∈ S then 1 / ((1 - f x) * (1 - g x)) else 0
    | .inr (.inl (t, u)) =>
      if u ∈ S ∧ t ∉ S then 1 / (f u - f t)^2
      else if t ∈ S ∧ u ∉ S then 1 / (g u - g t)^2 else 0

private theorem reciprocal_difference {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    1 / p - 1 / q = (q - p) / (p * q) := by
  rw [div_sub_div _ _ hp.ne' hq.ne', one_mul, mul_one]

private theorem reciprocal_increase {p q d : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hd : 0 ≤ d) (hgap : q - p ≤ d) : 1 / p - 1 / q ≤ d * (1 / p^2) := by
  by_cases h : p ≤ q
  · rw [reciprocal_difference hp hq, mul_one_div]
    exact (div_le_div_of_nonneg_right hgap (mul_nonneg hp.le hq.le)).trans
      (div_le_div_of_nonneg_left hd (sq_pos_of_pos hp) (by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left h hp.le))
  · exact (sub_nonpos.mpr (one_div_le_one_div_of_le hq (le_of_not_ge h))).trans
      (mul_nonneg hd (by positivity))

theorem blockRowScore_sub_le {S : Set ℝ} {f g : ℝ → ℝ} {d : ℝ} {c : Cell}
    (hd : 0 ≤ d) (hle : ∀ x ∈ cellEndpoints c, f x ≤ g x)
    (hS : ∀ x ∈ cellEndpoints c, x ∈ S → g x - f x ≤ d)
    (hf : 0 < cellMass f c) (hg : 0 < cellMass g c) :
    blockRowScore S f c - blockRowScore S g c ≤ d * trackingWeight S f g c := by
  classical
  rcases c with x | ⟨t, u⟩ | x
  · by_cases hx : x ∈ S
    · simp only [blockRowScore, cellSlope, blockDirection, indicator_of_mem hx, trackingWeight,
        if_pos hx, cellMass] at *
      rw [reciprocal_difference hf hg, mul_one_div]
      exact div_le_div_of_nonneg_right (hS x (by simp [cellEndpoints]) hx) (mul_nonneg hf.le hg.le)
    · simp [blockRowScore, blockDirection, cellSlope, trackingWeight, hx]
  · change 0 < f u - f t at hf
    change 0 < g u - g t at hg
    by_cases ht : t ∈ S <;> by_cases hu : u ∈ S <;>
      simp [blockRowScore, blockDirection, cellSlope, trackingWeight, cellMass, ht, hu]
    · have hgap : (f u - f t) - (g u - g t) ≤ d := by
        linarith [hle u (by simp [cellEndpoints]), hS t (by simp [cellEndpoints]) ht]
      have h := reciprocal_increase hg hf hd hgap
      simp only [neg_div, one_div] at h ⊢
      linarith only [h]
    · have h := reciprocal_increase hf hg hd (by
        linarith [hle t (by simp [cellEndpoints]), hS u (by simp [cellEndpoints]) hu])
      simpa only [one_div, sub_le_iff_le_add] using h
  · by_cases hx : x ∈ S
    · change 0 < 1 - f x at hf
      change 0 < 1 - g x at hg
      simp only [blockRowScore, cellSlope, blockDirection, indicator_of_mem hx, trackingWeight,
        if_pos hx, cellMass, neg_div]
      rw [neg_sub_neg, reciprocal_difference hg hf, mul_comm (1 - g x), mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith [hS x (by simp [cellEndpoints]) hx])
        (mul_nonneg hf.le hg.le)
    · simp [blockRowScore, blockDirection, cellSlope, trackingWeight, hx]

/-- The first and last block cuts need only enforce their fitted-level
inequalities on the block. The bound also applies to empty sub-blocks. -/
theorem tracking_block_level {S : Set ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hle : f ≤ g) (hf : ∀ t ∈ S, f x ≤ f t) (hg : ∀ t ∈ S, g t ≤ g x) :
    0 ≤ g x - f x ∧ ∀ t ∈ S, g t - f t ≤ g x - f x := by
  exact ⟨sub_nonneg.mpr (hle x), fun t ht => sub_le_sub (hg t ht) (hf t ht)⟩

/-- For the right-to-left replacements, the two one-sided score
inequalities imply both inequalities in (S15.4). The left and right lists
have one entry per replaced row, so ties still count with multiplicity. -/
theorem tracking_replacements {ι κ : Type*} [Fintype ι] [Fintype κ]
    (common : ι → Cell) (removed inserted : κ → ℝ)
    {S : Set ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hle : f ≤ g) (hfS : ∀ t ∈ S, f x ≤ f t) (hgS : ∀ t ∈ S, g t ≤ g x)
    (hpf : ∀ i, 0 < cellMass f (common i)) (hpg : ∀ i, 0 < cellMass g (common i))
    (hremoved : ∀ i, 0 < 1 - f (removed i))
    (hinserted : ∀ i, 0 < g (inserted i) ∧ g (inserted i) ≤ 1)
    (hlower : 0 ≤ (∑ i, blockRowScore S f (common i)) +
      ∑ i, blockRowScore S f (.inr (.inr (removed i))))
    (hraise : (∑ i, blockRowScore S g (common i)) +
      (∑ i, blockRowScore S g (.inl (inserted i))) ≤ 0) :
    let count := ∑ i, blockDirection S (inserted i)
    let difference := (∑ i, blockRowScore S f (common i)) -
      ∑ i, blockRowScore S g (common i)
    count ≤ difference ∧ difference ≤ (g x - f x) * ∑ i, trackingWeight S f g (common i) := by
  classical
  dsimp only
  have hremove : (∑ i, blockRowScore S f (.inr (.inr (removed i)))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : removed i ∈ S
    · simp only [blockRowScore, cellSlope, blockDirection, indicator_of_mem hi, cellMass]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (hremoved i).le
    · simp [blockRowScore, cellSlope, blockDirection, hi]
  have hinsert : (∑ i, blockDirection S (inserted i)) ≤
      ∑ i, blockRowScore S g (.inl (inserted i)) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : inserted i ∈ S
    · simpa only [blockRowScore, cellSlope, blockDirection, indicator_of_mem hi, cellMass] using
        (one_le_div (hinserted i).1).mpr (hinserted i).2
    · simp [blockRowScore, cellSlope, blockDirection, hi]
  refine ⟨by linarith, ?_⟩
  obtain ⟨hd, hS⟩ := tracking_block_level hle hfS hgS
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    blockRowScore_sub_le hd (fun t _ => hle t) (fun t _ => hS t) (hpf i) (hpg i)

#print axioms blockRowScore_sub_le
#print axioms tracking_block_level
#print axioms tracking_replacements

end GW.LEANFULLB
