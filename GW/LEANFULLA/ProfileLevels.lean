import GW.LEANFULLA.ProfileFrozen

/-! The order of the least minimizing splits used in the level integral. -/

open Set
open scoped BigOperators

noncomputable section

namespace GW.LEANFULLA

/-- A prefix contains the first `k` informative coordinates. -/
def profilePrefix (score : ℕ → ℝ → ℝ) (v : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, score i v

/-- Choose the leftmost split among all prefixes with the smallest score. -/
def IsLeastProfileSplit (score : ℕ → ℝ → ℝ) (v : ℝ) (cuts : Finset ℕ) (k : ℕ) : Prop :=
  k ∈ cuts ∧
    (∀ j ∈ cuts, profilePrefix score v k ≤ profilePrefix score v j) ∧
    (∀ j ∈ cuts, profilePrefix score v j ≤ profilePrefix score v k → k ≤ j)

theorem exists_least_profile_split (score : ℕ → ℝ → ℝ) (v : ℝ) {cuts : Finset ℕ}
    (hne : cuts.Nonempty) : ∃ k, IsLeastProfileSplit score v cuts k := by
  classical
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image cuts (profilePrefix score v) hne
  let mins := cuts.filter (fun i => profilePrefix score v i ≤ profilePrefix score v j)
  have hm : mins.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj,le_rfl⟩⟩
  let k := mins.min' hm
  obtain ⟨hk,hkj⟩ := Finset.mem_filter.mp (Finset.min'_mem mins hm)
  refine ⟨k,hk,fun i hi => hkj.trans (hmin i hi),?_⟩
  intro i hi hik
  exact Finset.min'_le mins i (Finset.mem_filter.mpr ⟨hi,hik.trans hkj⟩)

/-- For concave coordinate objectives, the prefix difference for two
ordered splits decreases with level because it is a sum over the
coordinates between the two splits. This orders even tied minima. -/
theorem least_profile_split_mono {score : ℕ → ℝ → ℝ} {levels : Set ℝ}
    (hscore : ∀ i, AntitoneOn (score i) levels)
    {cuts : Finset ℕ} {v w : ℝ} (hv : v ∈ levels) (hw : w ∈ levels) (hvw : v ≤ w)
    {j k : ℕ} (hj : IsLeastProfileSplit score v cuts j) (hk : IsLeastProfileSplit score w cuts k) :
    j ≤ k := by
  by_contra! hkj
  have heq (x : ℝ) : profilePrefix score x j - profilePrefix score x k =
      ∑ i ∈ Finset.range (j-k), score (k+i) x := by
    simp only [profilePrefix]
    nth_rw 1 [← Nat.add_sub_of_le hkj.le]
    rw [Finset.sum_range_add]
    ring
  have hdiff : profilePrefix score w j - profilePrefix score w k ≤
      profilePrefix score v j - profilePrefix score v k := by
    rw [heq,heq]
    exact Finset.sum_le_sum (fun i _ => hscore (k+i) hv hw hvw)
  have hv' : profilePrefix score v j - profilePrefix score v k = 0 := by
    have hw' := sub_nonneg.mpr (hk.2.1 j hj.1)
    exact le_antisymm (sub_nonpos.mpr (hj.2.1 k hk.1)) (hw'.trans hdiff)
  exact (not_le_of_gt hkj) (hj.2.2 k hk.1 (sub_nonneg.mp hv'.ge))

/-- The split at the pin belongs to both pinned candidate sets. -/
def pinnedProfileCuts (cuts : Finset ℕ) (atPin : ℕ) (pin v : ℝ) : Finset ℕ :=
  if v < pin then cuts.filter (· ≤ atPin) else cuts.filter (atPin ≤ ·)

/-- The pinned least split is monotone across the pin as well as on each side. -/
theorem least_pinned_profile_split_mono {score : ℕ → ℝ → ℝ} {levels : Set ℝ}
    (hscore : ∀ i, AntitoneOn (score i) levels)
    {cuts : Finset ℕ} {v w pin : ℝ} (hv : v ∈ levels) (hw : w ∈ levels) (hvw : v ≤ w)
    {j k atPin : ℕ}
    (hj : IsLeastProfileSplit score v (pinnedProfileCuts cuts atPin pin v) j)
    (hk : IsLeastProfileSplit score w (pinnedProfileCuts cuts atPin pin w) k) : j ≤ k := by
  by_cases hlt : w < pin
  · simp only [pinnedProfileCuts, if_pos hlt, if_pos (hvw.trans_lt hlt)] at hj hk
    exact least_profile_split_mono hscore hv hw hvw hj hk
  by_cases hlv : v < pin
  · have hj' := (Finset.mem_filter.mp (by
        simpa only [pinnedProfileCuts, if_pos hlv] using hj.1 :
        j ∈ cuts.filter (· ≤ atPin))).2
    have hk' := (Finset.mem_filter.mp (by
        simpa only [pinnedProfileCuts, if_neg hlt] using hk.1 :
        k ∈ cuts.filter (atPin ≤ ·))).2
    exact hj'.trans hk'
  · simp only [pinnedProfileCuts, if_neg hlt, if_neg hlv] at hj hk
    exact least_profile_split_mono hscore hv hw hvw hj hk

/-- A free least split admissible on the pinned side gives the same
minimum value for the two objectives at that level. -/
theorem profile_prefix_eq_of_admissible {score : ℕ → ℝ → ℝ} {cuts : Finset ℕ}
    {pin v : ℝ} {atPin j k : ℕ} (hj : IsLeastProfileSplit score v cuts j)
    (hk : IsLeastProfileSplit score v (pinnedProfileCuts cuts atPin pin v) k)
    (hmem : j ∈ pinnedProfileCuts cuts atPin pin v) :
    profilePrefix score v j = profilePrefix score v k := by
  have hsub : pinnedProfileCuts cuts atPin pin v ⊆ cuts := by
    unfold pinnedProfileCuts
    split <;> exact Finset.filter_subset _ _
  exact le_antisymm (hj.2.1 k (hsub hk.1)) (hk.2.1 j hmem)

/-- Once the endpoint splits lie on the correct sides, the gap
vanishes at all lower and higher levels within the cut-value interval. -/
theorem profile_prefix_eq_outside {score : ℕ → ℝ → ℝ} {levels : Set ℝ}
    (hscore : ∀ i, AntitoneOn (score i) levels)
    {cuts : Finset ℕ} {pin v vlo vhi : ℝ} {atPin j k klo khi : ℕ}
    (hv : v ∈ levels) (hlo : vlo ∈ levels) (hhi : vhi ∈ levels)
    (hlop : vlo < pin) (hhip : pin ≤ vhi)
    (hj : IsLeastProfileSplit score v cuts j)
    (hk : IsLeastProfileSplit score v (pinnedProfileCuts cuts atPin pin v) k)
    (hL : IsLeastProfileSplit score vlo cuts klo) (hleft : klo ≤ atPin)
    (hR : IsLeastProfileSplit score vhi cuts khi) (hright : atPin ≤ khi)
    (hout : v ≤ vlo ∨ vhi ≤ v) :
    profilePrefix score v j = profilePrefix score v k := by
  apply profile_prefix_eq_of_admissible hj hk
  rcases hout with hlo' | hhi'
  · rw [pinnedProfileCuts, if_pos (hlo'.trans_lt hlop)]
    exact Finset.mem_filter.mpr ⟨hj.1,(least_profile_split_mono hscore hv hlo hlo' hj hL).trans hleft⟩
  · rw [pinnedProfileCuts, if_neg (not_lt_of_ge (hhip.trans hhi'))]
    exact Finset.mem_filter.mpr ⟨hj.1,hright.trans (least_profile_split_mono hscore hhi hv hhi' hR hj)⟩

#print axioms profile_prefix_eq_outside
#print axioms exists_least_profile_split
#print axioms least_profile_split_mono
#print axioms least_pinned_profile_split_mono
#print axioms profile_prefix_eq_of_admissible

end GW.LEANFULLA
