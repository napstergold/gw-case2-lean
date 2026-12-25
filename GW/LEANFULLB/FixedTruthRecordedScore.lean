import GW.LEANFULLB.FixedTruthJumpComparison

/-! The unconditional coordinate record and the deterministic score
comparison between two jumps in S15.4. -/

open MeasureTheory Set
open scoped BigOperators

namespace GW.LEANFULLB

open LEANMIX (Cell cellMass measurable_cellMass)

noncomputable section

/-- The right summand is the cemetery value. A middle row is recorded
only when exactly one of its endpoint labels is in the window. -/
def fixedTruthRecord (W : Set ℝ) : Cell → ℝ ⊕ Unit := by
  classical
  exact fun
    | .inl x | .inr (.inr x) => if x ∈ W then .inl x else .inr ()
    | .inr (.inl (t,u)) =>
      if t ∈ W then (if u ∈ W then .inr () else .inl t)
      else (if u ∈ W then .inl u else .inr ())

theorem measurable_fixedTruthRecord {W : Set ℝ} (hW : MeasurableSet W) :
    Measurable (fixedTruthRecord W) := by
  classical
  have htail : Measurable (fun x : ℝ => if x ∈ W then (Sum.inl x : ℝ ⊕ Unit) else .inr ()) :=
    measurable_inl.ite hW measurable_const
  exact htail.sumElim (((measurable_const.ite (measurable_snd hW)
    (measurable_inl.comp measurable_fst)).ite (measurable_fst hW)
    ((measurable_inl.comp measurable_snd).ite (measurable_snd hW) measurable_const)).sumElim htail)

def fixedTruthRecordedScore (W : Set ℝ) (D : ℝ) (c : Cell) : ℝ := by
  classical
  exact match c with
    | .inr (.inl (t,u)) => if D < u-t then blockRowScore W id c else 0
    | _ => blockRowScore W id c

private theorem measurable_blockRowScore_id {W : Set ℝ} (hW : MeasurableSet W) :
    Measurable (blockRowScore W id) := by
  have hd : Measurable (blockDirection W) := measurable_const.indicator hW
  exact (hd.sumElim
    (((hd.comp measurable_snd).sub (hd.comp measurable_fst)).sumElim hd.neg)).div
      (measurable_cellMass measurable_id)

theorem measurable_fixedTruthRecordedScore {W : Set ℝ} (hW : MeasurableSet W) (D : ℝ) :
    Measurable (fixedTruthRecordedScore W D) := by
  have hm := measurable_blockRowScore_id hW
  exact (hm.comp measurable_inl).sumElim
    (((hm.comp (measurable_inr.comp measurable_inl)).ite
      (measurableSet_lt measurable_const (measurable_snd.sub measurable_fst)) measurable_const).sumElim
       (hm.comp (measurable_inr.comp measurable_inr)))

def fixedTruthRecordedPart (W : Set ℝ) (D : ℝ) (S : Set ℝ) (c : Cell) : ℝ :=
  (Sum.inl '' S).indicator (fun _ => fixedTruthRecordedScore W D c) (fixedTruthRecord W c)

/-- This prefix uses the left limit at the cutoff. -/
def fixedTruthRecordedPrefixLeft {n : ℕ} (row : Rows Cell n) (W : Set ℝ) (D z : ℝ) : ℝ :=
  ∑ i, fixedTruthRecordedPart W D (Iio z) (row i)

private theorem fixed_truth_recorded_prefix_sub {n : ℕ} (row : Rows Cell n)
    (W : Set ℝ) (D : ℝ) {a b : ℝ} (hab : a ≤ b) :
    fixedTruthRecordedPrefixLeft row W D b - fixedTruthRecordedPrefixLeft row W D a =
      ∑ i, fixedTruthRecordedPart W D (Ico a b) (row i) := by
  classical
  unfold fixedTruthRecordedPrefixLeft
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold fixedTruthRecordedPart
  cases h : fixedTruthRecord W (row i) with
  | inr x => simp [indicator_apply]
  | inl x =>
    by_cases hb : x < b <;> by_cases ha : x < a
    · simp [indicator_apply, hb, ha, not_le.mpr ha]
    · simp [indicator_apply, hb, ha, le_of_not_gt ha]
    · exact (hb (ha.trans_le hab)).elim
    · simp [indicator_apply, hb, ha]

/-- Restricting the recorded score to a sub-block recovers the
untruncated true likelihood score when no short middle row hits the
window and the window is narrower than the truncation distance. -/
theorem fixed_truth_recorded_part_eq {y w D : ℝ} {S : Set ℝ}
    (hwD : w ≤ D) (hS : S ⊆ Ioc (y-w) y) {c : Cell}
    (hshort : ∀ p : ℝ × ℝ, c = .inr (.inl p) →
      (p.1 ∈ Ioc (y-w) y ∨ p.2 ∈ Ioc (y-w) y) → D < p.2-p.1) :
    fixedTruthRecordedPart (Ioc (y-w) y) D S c = blockRowScore S id c := by
  classical
  let W := Ioc (y-w) y
  change fixedTruthRecordedPart W D S c = _
  rcases c with x | ⟨t,u⟩ | x
  · by_cases hx : x ∈ W
    · by_cases hs : x ∈ S <;>
        simp [fixedTruthRecordedPart, fixedTruthRecord, fixedTruthRecordedScore, blockRowScore,
          blockDirection, cellSlope, indicator_apply, hx, hs]
    · have hs : x ∉ S := fun h => hx (hS h)
      simp [fixedTruthRecordedPart, fixedTruthRecord, blockRowScore, blockDirection,
        cellSlope, indicator_apply, hx, hs]
  · by_cases ht : t ∈ W <;> by_cases hu : u ∈ W
    · exact (not_lt_of_ge (show u-t ≤ D by linarith [ht.1, hu.2])
        (hshort (t,u) rfl (Or.inl ht))).elim
    · have hg := hshort (t,u) rfl (Or.inl ht)
      have hsu : u ∉ S := fun h => hu (hS h)
      by_cases hst : t ∈ S <;>
        simp [fixedTruthRecordedPart, fixedTruthRecord, fixedTruthRecordedScore, blockRowScore,
          blockDirection, cellSlope, indicator_apply, ht, hu, hg, hst, hsu]
    · have hg := hshort (t,u) rfl (Or.inr hu)
      have hst : t ∉ S := fun h => ht (hS h)
      by_cases hsu : u ∈ S <;>
        simp [fixedTruthRecordedPart, fixedTruthRecord, fixedTruthRecordedScore, blockRowScore,
          blockDirection, cellSlope, indicator_apply, ht, hu, hg, hst, hsu]
    · have hst : t ∉ S := fun h => ht (hS h)
      have hsu : u ∉ S := fun h => hu (hS h)
      simp [fixedTruthRecordedPart, fixedTruthRecord, blockRowScore, blockDirection,
        cellSlope, indicator_apply, ht, hu, hst, hsu]
  · by_cases hx : x ∈ W
    · by_cases hs : x ∈ S <;>
        simp [fixedTruthRecordedPart, fixedTruthRecord, fixedTruthRecordedScore, blockRowScore,
          blockDirection, cellSlope, indicator_apply, hx, hs]
    · have hs : x ∉ S := fun h => hx (hS h)
      simp [fixedTruthRecordedPart, fixedTruthRecord, blockRowScore, blockDirection,
        cellSlope, indicator_apply, hx, hs]

/-- The observable tail count and the truncated reciprocal budget are
both over rows touching the window. -/
def fixedTruthWindowTail (W : Set ℝ) : Cell → ℝ := by
  classical
  exact fun
    | .inl x | .inr (.inr x) => W.indicator (fun _ => 1) x
    | .inr (.inl _) => 0

def fixedTruthWindowInvSq (W : Set ℝ) (D : ℝ) : Cell → ℝ := by
  classical
  exact fun
    | .inr (.inl (t,u)) => if (t ∈ W ∨ u ∈ W) ∧ D < u-t then 1/(u-t)^2 else 0
    | _ => 0

theorem measurable_fixedTruthWindowInvSq {W : Set ℝ} (hW : MeasurableSet W) (D : ℝ) :
    Measurable (fixedTruthWindowInvSq W D) := by
  have hd : Measurable (fun p : ℝ × ℝ => p.2-p.1) := measurable_snd.sub measurable_fst
  exact measurable_const.sumElim
    (((measurable_const.div (hd.pow_const 2)).ite
      (((measurable_fst hW).union (measurable_snd hW)).inter
        (measurableSet_lt measurable_const hd)) measurable_const).sumElim measurable_const)

private theorem abs_div_sub_le_of_half {s p q A k : ℝ}
    (hs : |s| ≤ 1) (hk : 0 < k) (hp : k ≤ p) (hq : p/2 ≤ q)
    (hA : 0 ≤ A) (h : |q-p| ≤ A) :
    |s/q-s/p| ≤ 2*A/k^2 := by
  have hp₀ := hk.trans_le hp
  have hq₀ : 0 < q := (half_pos hp₀).trans_le hq
  have hden : k^2/2 ≤ q*p := by
    have hmul := mul_le_mul ((div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 2)).trans hq)
      hp hk.le hq₀.le
    calc
      k^2/2 = k/2*k := by ring
      _ ≤ q*p := hmul
  rw [div_sub_div _ _ hq₀.ne' hp₀.ne', show s*p-q*s = s*(p-q) by ring,
    abs_div, abs_mul, abs_of_pos (mul_pos hq₀ hp₀),
    abs_sub_comm p q]
  calc
    _ ≤ A/(q*p) := div_le_div_of_nonneg_right
      (by simpa using mul_le_mul hs h (abs_nonneg _) zero_le_one) (mul_nonneg hq₀.le hp₀.le)
    _ ≤ A/(k^2/2) := div_le_div_of_nonneg_left hA (half_pos (sq_pos_of_pos hk)) hden
    _ = _ := by ring

private theorem fixed_truth_row_score_difference {y w D k E : ℝ} {S : Set ℝ}
    (hS : S ⊆ Ioc (y-w) y) (hk : 0 < k) (hkD : 0 < D) (hE : 0 ≤ E)
    (hEk : 2*E ≤ k) (hED : 4*E ≤ D)
    (hinterior : ∀ x ∈ Ioc (y-w) y, k ≤ x ∧ k ≤ 1-x) {c : Cell} {F : ℝ → ℝ}
    (hball : ∀ x ∈ cellEndpoints c, |F x-x| ≤ E)
    (hshort : ∀ p : ℝ × ℝ, c = .inr (.inl p) →
      (p.1 ∈ Ioc (y-w) y ∨ p.2 ∈ Ioc (y-w) y) → D < p.2-p.1) :
    |blockRowScore S F c - blockRowScore S id c| ≤
      (2*E/k^2) * fixedTruthWindowTail (Ioc (y-w) y) c +
        (4*E) * fixedTruthWindowInvSq (Ioc (y-w) y) D c := by
  classical
  let W := Ioc (y-w) y
  change _ ≤ (2*E/k^2) * fixedTruthWindowTail W c + (4*E) * fixedTruthWindowInvSq W D c
  have hnonneg : 0 ≤ 2*E/k^2 := by positivity
  rcases c with x | ⟨t,u⟩ | x
  · by_cases hx : x ∈ S
    · have hF := hball x (by simp [cellEndpoints])
      have hxW : x ∈ W := hS hx
      have h := (hinterior x hxW).1
      have hb := abs_div_sub_le_of_half (s := 1) (by norm_num) hk h
        (show x/2 ≤ F x by linarith [(abs_le.mp hF).1]) hE hF
      simpa [blockRowScore, cellSlope, blockDirection, cellMass, hx, hxW,
        fixedTruthWindowTail, fixedTruthWindowInvSq] using hb
    · simp [blockRowScore, cellSlope, blockDirection, hx, fixedTruthWindowTail,
        fixedTruthWindowInvSq, indicator_apply]
      split_ifs <;> positivity
  · by_cases hh : t ∈ W ∨ u ∈ W
    · have hg := hshort (t,u) rfl hh
      have hb₁ := hball t (by simp [cellEndpoints])
      have hb₂ := hball u (by simp [cellEndpoints])
      have hdiff : |(F u-F t)-(u-t)| ≤ 2*E := by
        rw [show (F u-F t)-(u-t) = (F u-u)-(F t-t) by ring]
        calc
          _ ≤ |F u-u| + |F t-t| := abs_sub _ _
          _ ≤ 2*E := by linarith
      have hhalf : (u-t)/2 ≤ F u-F t := by linarith [(abs_le.mp hdiff).1]
      have hs : |blockDirection S u-blockDirection S t| ≤ 1 := by
        by_cases ht : t ∈ S <;> by_cases hu : u ∈ S <;>
          simp [blockDirection, ht, hu]
      have hhg : (t ∈ W ∨ u ∈ W) ∧ D < u-t := ⟨hh,hg⟩
      simpa [blockRowScore, cellSlope, cellMass, fixedTruthWindowTail, fixedTruthWindowInvSq,
        hhg, div_eq_mul_inv, mul_assoc, show (2:ℝ)*2 = 4 by norm_num,
        show 2*(2*E) = 4*E by ring] using
        (abs_div_sub_le_of_half hs (hkD.trans hg) le_rfl hhalf (by positivity) hdiff)
    · have ht : t ∉ S := fun ht => hh (Or.inl (hS ht))
      have hu : u ∉ S := fun hu => hh (Or.inr (hS hu))
      have hhg : ¬ ((t ∈ W ∨ u ∈ W) ∧ D < u-t) := fun h => hh h.1
      simp [blockRowScore, cellSlope, blockDirection, ht, hu, fixedTruthWindowTail,
        fixedTruthWindowInvSq, hhg]
  · by_cases hx : x ∈ S
    · have hF := hball x (by simp [cellEndpoints])
      have hxW : x ∈ W := hS hx
      have h := (hinterior x hxW).2
      have hdiff : |(1-F x)-(1-x)| ≤ E := by
        simpa only [show (1-F x)-(1-x) = -(F x-x) by ring, abs_neg] using hF
      have hb := abs_div_sub_le_of_half (s := -1) (by norm_num) hk h
        (show (1-x)/2 ≤ 1-F x by linarith [(abs_le.mp hF).2]) hE hdiff
      simpa [blockRowScore, cellSlope, blockDirection, cellMass, hx, hxW,
        fixedTruthWindowTail, fixedTruthWindowInvSq] using hb
    · simp [blockRowScore, cellSlope, blockDirection, hx, fixedTruthWindowTail,
        fixedTruthWindowInvSq, indicator_apply]
      split_ifs <;> positivity

/-- The deterministic part of (S15.6). The two empirical budgets
control the score between any pair of jumps on the same sample. -/
theorem fixed_truth_recorded_score_between_jumps {n : ℕ} {row : Rows Cell n}
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1)
    (htruth : ∀ i, 0 < cellMass id (row i))
    {y w D k E : ℝ} (hwD : w ≤ D) (hk : 0 < k) (hD : 0 < D)
    (hE : 0 ≤ E) (hEk : 2*E ≤ k) (hED : 4*E ≤ D)
    (hinterior : ∀ x ∈ Ioc (y-w) y, k ≤ x ∧ k ≤ 1-x)
    (hball : ∀ x ∈ labelledGrid row, |leastOccupiedValue row x-x| ≤ E)
    (hshort : ∀ i (p : ℝ × ℝ), row i = .inr (.inl p) →
      (p.1 ∈ Ioc (y-w) y ∨ p.2 ∈ Ioc (y-w) y) → D < p.2-p.1)
    {a b : ℝ} (hab : a ≤ b) (ha : a ∈ Ioc (y-w) y) (hb : b ∈ Ioc (y-w) y)
    (hja : leastOccupiedJump row a) (hjb : leastOccupiedJump row b) :
    let W := Ioc (y-w) y
    |fixedTruthRecordedPrefixLeft row W D b - fixedTruthRecordedPrefixLeft row W D a| ≤
      (2*E/k^2) * (∑ i, fixedTruthWindowTail W (row i)) +
        (4*E) * ∑ i, fixedTruthWindowInvSq W D (row i) := by
  dsimp only
  have hS : Ico a b ⊆ Ioc (y-w) y :=
    fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.le.trans hb.2⟩
  rw [fixed_truth_recorded_prefix_sub row _ D hab]
  simp_rw [fixed_truth_recorded_part_eq hwD hS (hshort _)]
  have hzero := leastOccupied_score_zero_between_jumps hgrid htruth hja hjb
  rw [← sub_zero (∑ i, blockRowScore (Ico a b) id (row i)), ← hzero, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (by
    simpa only [abs_sub_comm] using fixed_truth_row_score_difference hS hk hD hE hEk hED hinterior
      (fun x hx => hball x (cellEndpoints_subset_labelledGrid row i hx)) (hshort i))

#print axioms measurable_fixedTruthRecord
#print axioms measurable_fixedTruthRecordedScore
#print axioms fixed_truth_recorded_part_eq
#print axioms measurable_fixedTruthWindowInvSq
#print axioms fixed_truth_recorded_score_between_jumps

end
end GW.LEANFULLB
