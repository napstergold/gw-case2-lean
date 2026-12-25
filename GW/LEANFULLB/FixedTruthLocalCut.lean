import GW.LEANFULLB.FixedTruthBlock

/-! The penalized grid cut in the positive-error comparison of ESM S15.3. -/

open Set

namespace GW.LEANFULLB

private theorem fixedTruth_penalty_difference (y r x z : ℝ) :
    max (|x-y|-r) 0 - max (|z-y|-r) 0 ≤ |x-z| := by
  have h1 := abs_max_sub_max_le_abs (|x-y|-r) (|z-y|-r) 0
  have h2 : |(|x-y|-r) - (|z-y|-r)| ≤ |x-z| := by
    rw [sub_sub_sub_cancel_right]
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x-y) (z-y)
  exact (le_abs_self _).trans (h1.trans h2)

/-- A large error in the inner window gives a strict left jump in the
larger window and an upper bound on each local partner's error. -/
theorem fixed_truth_local_cut {F : ℝ → ℝ} (hF : Monotone F) (grid : Finset ℝ)
    {y ρ E δ ℓ : ℝ} (hρ : 0 < ρ) (hE : 0 ≤ E) (hδ : 0 < δ)
    (hsmall : 4*E/ρ < 1)
    (hfit : ∀ x ∈ grid, |F x-x| ≤ E)
    (hleft : ∀ a ∈ grid, |a-y| < 3*ρ/4 →
      ∃ p ∈ grid, |p-y| ≤ ρ ∧ p < a)
    (hbad : ∃ x ∈ grid, |x-y| ≤ ρ/2 ∧ δ < F x-x) :
    ∃ a ∈ grid, |a-y| < 3*ρ/4 ∧ δ < F a-a ∧
      (∀ p ∈ grid, p < a → F p < F a) ∧
      (∀ x ∈ Ico a (a+ℓ), F a-a-ℓ ≤ F x-x) ∧
      (∀ v ∈ grid, |v-y| ≤ ρ → F v-v ≤ F a-a+(4*E/ρ)*|v-a|) := by
  classical
  let q := 4*E/ρ
  let penalty := fun x : ℝ => max (|x-y|-ρ/2) 0
  let obj := fun x : ℝ => F x-x-q*penalty x
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  obtain ⟨x, hx, hxNear, hxErr⟩ := hbad
  have hgrid : (grid.filter (fun t => |t-y| ≤ ρ)).Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨hx, by linarith⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ obj hgrid
  obtain ⟨haGrid, haNear⟩ := Finset.mem_filter.mp ha
  have hobj : δ < obj a := by
    have h := hmax x (Finset.mem_filter.mpr ⟨hx, by linarith⟩)
    have hp : penalty x = 0 := max_eq_right (sub_nonpos.mpr hxNear)
    exact (show δ < obj x by
      simpa only [obj, hp, mul_zero, sub_zero] using hxErr).trans_le h
  have hErr : δ < F a-a := hobj.trans_le (sub_le_self _ (mul_nonneg hq (le_max_right _ _)))
  have haInner : |a-y| < 3*ρ/4 := by
    by_contra h
    have hband : 3*ρ/4 ≤ |a-y| := le_of_not_gt h
    have hp : ρ/4 ≤ penalty a :=
      (show ρ/4 ≤ |a-y|-ρ/2 by linarith).trans (le_max_left _ _)
    have hqρ : q*(ρ/4) = E := by
      dsimp only [q]
      field_simp
    have hDrop := (mul_le_mul_of_nonneg_left hp hq)
    rw [hqρ] at hDrop
    have hu := (le_abs_self _).trans (hfit a haGrid)
    dsimp only [obj] at hobj
    linarith
  have hpartner (v : ℝ) (hv : v ∈ grid) (hNear : |v-y| ≤ ρ) :
      F v-v ≤ F a-a+q*|v-a| := by
    have h := hmax v (Finset.mem_filter.mpr ⟨hv, hNear⟩)
    dsimp only [obj] at h
    have hd := mul_le_mul_of_nonneg_left (fixedTruth_penalty_difference y (ρ/2) v a) hq
    change q * (penalty v - penalty a) ≤ _ at hd
    rw [mul_sub] at hd
    linarith
  have hlocalJump (v : ℝ) (hv : v ∈ grid) (hNear : |v-y| ≤ ρ) (hva : v < a) :
      F v < F a := by
    have h := hpartner v hv hNear
    rw [abs_of_neg (sub_neg.mpr hva)] at h
    have hstrict := mul_pos (sub_pos.mpr hsmall) (sub_pos.mpr hva)
    linarith only [h, hstrict]
  obtain ⟨p, hp, hpNear, hpa⟩ := hleft a haGrid haInner
  refine ⟨a, haGrid, haInner, hErr, fun z hz hza => ?_, ?_, hpartner⟩
  · by_cases hzp : z ≤ p
    · exact (hF hzp).trans_lt (hlocalJump p hp hpNear hpa)
    · have hzNear : |z-y| ≤ ρ := abs_le.mpr
        ⟨by linarith [(abs_le.mp hpNear).1], by linarith [(abs_le.mp haNear).2]⟩
      exact hlocalJump z hz hzNear hza
  · intro t ht
    linarith [hF ht.1, ht.2]

/-- The penalized cut supports a nonnegative lower-block score for every
ordinary maximizing CDF with positive mass at the observed cells. -/
theorem fixed_truth_local_cut_score {n : ℕ} {row : Rows LEANMIX.Cell n}
    {F : ℝ → ℝ} (hF : F ∈ maximizingCDFs row) (hpos : ∀ i, 0 < LEANMIX.cellMass F (row i))
    (grid : Finset ℝ) (hgrid : (grid : Set ℝ) ⊆ Ioo 0 1)
    (hend : ∀ i, (cellEndpoints (row i) : Set ℝ) ⊆ grid)
    {y ρ E δ ℓ : ℝ} (hρ : 0 < ρ) (hE : 0 ≤ E) (hδ : 0 < δ)
    (hsmall : 4*E/ρ < 1)
    (hfit : ∀ x ∈ grid, |F x-x| ≤ E)
    (hleft : ∀ a ∈ grid, |a-y| < 3*ρ/4 →
      ∃ p ∈ grid, |p-y| ≤ ρ ∧ p < a)
    (hbad : ∃ x ∈ grid, |x-y| ≤ ρ/2 ∧ δ < F x-x) :
    ∃ a ∈ grid, |a-y| < 3*ρ/4 ∧ δ < F a-a ∧
      (0 ≤ ∑ i, blockRowScore (Ico a (a+ℓ)) F (row i)) ∧
      (∀ x ∈ Ico a (a+ℓ), F a-a-ℓ ≤ F x-x) ∧
      (∀ v ∈ grid, |v-y| ≤ ρ → F v-v ≤ F a-a+(4*E/ρ)*|v-a|) := by
  have hm : Monotone F := by
    obtain ⟨ν, _, rfl⟩ := hF.1
    exact ProbabilityTheory.monotone_cdf ν
  obtain ⟨a, ha, haNear, haErr, hjump, hlower, hpartner⟩ :=
    fixed_truth_local_cut (ℓ := ℓ) hm grid hρ hE hδ hsmall hfit hleft hbad
  have haPos : 0 < a := (hgrid ha).1
  have hFPos : 0 < F a := by linarith
  exact ⟨a, ha, haNear, haErr, block_score_nonneg_of_left_jump hgrid hend hF hpos ha hFPos hjump,
    hlower, hpartner⟩

#print axioms fixed_truth_local_cut
#print axioms fixed_truth_local_cut_score

end GW.LEANFULLB
