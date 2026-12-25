import GW.LEANFULLA.ProfileContracted

/-! Express finite prefix minima as infima over spatial intervals. -/

open Set

noncomputable section

namespace GW.LEANFULLA

open private profile_vector_split_le from GW.LEANFULLA.ProfileContracted

theorem profile_vector_split_mono {N : ℕ} {T : Fin N → ℝ} (ht : Monotone T) :
    Monotone (profileVectorSplit T) := by
  intro a b hab
  by_contra! h
  let i : Fin N := ⟨profileVectorSplit T b,h.trans_le (profile_vector_split_le T a)⟩
  have ha := (profile_vector_split_iff ht a i).mpr h
  exact (lt_irrefl _) ((profile_vector_split_iff ht b i).mp (ha.trans hab))

theorem profile_vector_split_coord {N : ℕ} {T : Fin N → ℝ} (ht : StrictMono T) (i : Fin N) :
    profileVectorSplit T (T i) = i.1+1 := by
  have hl := (profile_vector_split_iff ht.monotone (T i) i).mp le_rfl
  apply le_antisymm _ (Nat.succ_le_of_lt hl)
  by_contra! hu
  let j : Fin N := ⟨i.1+1,hu.trans_le (profile_vector_split_le T (T i))⟩
  have hj := (profile_vector_split_iff ht.monotone (T i) j).mpr hu
  exact (not_le_of_gt (ht (show i < j from Nat.lt_succ_self _))) hj

/-- Every intermediate split is realized on a closed spatial interval,
including the two endpoint splits. -/
theorem profile_vector_split_image {N : ℕ} {T : Fin N → ℝ} (ht : StrictMono T)
    {a b : ℝ} (hab : a ≤ b) :
    profileVectorSplit T '' Icc a b = Icc (profileVectorSplit T a) (profileVectorSplit T b) := by
  ext k
  constructor
  · rintro ⟨t,ht',rfl⟩
    exact ⟨profile_vector_split_mono ht.monotone ht'.1,profile_vector_split_mono ht.monotone ht'.2⟩
  · intro hk
    by_cases he : k = profileVectorSplit T a
    · exact ⟨a,left_mem_Icc.mpr hab,he.symm⟩
    · have hka : profileVectorSplit T a < k := lt_of_le_of_ne hk.1 (fun h => he h.symm)
      have hkb : k ≤ profileVectorSplit T b := hk.2
      have hkn : k ≤ N := hkb.trans (profile_vector_split_le T b)
      let i : Fin N := ⟨k-1,by omega⟩
      have hi : i.1 + 1 = k := by dsimp only [i]; omega
      have hia : a ≤ T i := by
        by_contra h
        have hi' := (profile_vector_split_iff ht.monotone a i).mp (lt_of_not_ge h).le
        omega
      have hib : T i ≤ b := (profile_vector_split_iff ht.monotone b i).mpr (by omega)
      exact ⟨T i,⟨hia,hib⟩,(profile_vector_split_coord ht i).trans hi⟩

/-- Evaluate a prefix minimum over a spatial interval whose endpoint
splits are the smallest and largest candidate indices. -/
theorem profile_prefix_spatial_inf {N : ℕ} {T : Fin N → ℝ} (ht : StrictMono T)
    {a b : ℝ} (hab : a ≤ b) {score : ℕ → ℝ → ℝ} {v r : ℝ} (hr : 0 ≤ r)
    {cuts : Finset ℕ} {k : ℕ} (hk : IsLeastProfileSplit score v cuts k)
    (hcuts : (cuts : Set ℕ) = Icc (profileVectorSplit T a) (profileVectorSplit T b)) :
    sInf ((fun x => r*profilePrefix score v (profileVectorSplit T x)) '' Icc a b) =
      r*profilePrefix score v k := by
  let F (x : ℝ) := r*profilePrefix score v (profileVectorSplit T x)
  have hmem : ∀ x ∈ Icc a b, profileVectorSplit T x ∈ cuts := by
    intro x hx
    apply Finset.mem_coe.mp
    rw [hcuts,← profile_vector_split_image ht hab]
    exact mem_image_of_mem _ hx
  have hle : ∀ z ∈ F '' Icc a b, r*profilePrefix score v k ≤ z := by
    rintro z ⟨x,hx,rfl⟩
    exact mul_le_mul_of_nonneg_left (hk.2.1 _ (hmem x hx)) hr
  have hk' : k ∈ profileVectorSplit T '' Icc a b := by
    rw [profile_vector_split_image ht hab,← hcuts]
    exact Finset.mem_coe.mpr hk.1
  obtain ⟨x,hx,hkx⟩ := hk'
  have hz : r*profilePrefix score v k ∈ F '' Icc a b :=
    ⟨x,hx,by simp only [F,hkx]⟩
  exact le_antisymm (csInf_le ⟨_,hle⟩ hz) (le_csInf ⟨_,hz⟩ hle)

#print axioms profile_vector_split_mono
#print axioms profile_vector_split_coord
#print axioms profile_vector_split_image
#print axioms profile_prefix_spatial_inf

private theorem profile_vector_split_window_ends {N : ℕ} {T : Fin N → ℝ} (ht : Monotone T)
    {a b : ℝ} (hw : ∀ i, T i ∈ Ioo a b) :
    profileVectorSplit T a = 0 ∧ profileVectorSplit T b = N := by
  constructor
  · by_contra he
    have hh := Nat.pos_of_ne_zero he
    let i : Fin N := ⟨0,hh.trans_le (profile_vector_split_le T a)⟩
    exact (not_le_of_gt (hw i).1) ((profile_vector_split_iff ht a i).mpr hh)
  · apply le_antisymm (profile_vector_split_le T b)
    by_contra! hh
    let i : Fin N := ⟨profileVectorSplit T b,hh⟩
    exact (lt_irrefl _) ((profile_vector_split_iff ht b i).mp (hw i).2.le)

/-- The pinned minimum uses the left half below the pin level and the
right half at and above it. Both include the split at the pin position. -/
theorem profile_window_minima_eq {N : ℕ} {T : Fin N → ℝ} (ht : StrictMono T)
    {a b t : ℝ} (hpin : t ∈ Icc a b) (hw : ∀ i, T i ∈ Ioo a b)
    {score : ℕ → ℝ → ℝ} {v y r : ℝ} (hr : 0 ≤ r) {cu cp : ℕ}
    (hu : IsLeastProfileSplit score v (Finset.range (N+1)) cu)
    (hp : IsLeastProfileSplit score v
      (pinnedProfileCuts (Finset.range (N+1)) (profileVectorSplit T t) y v) cp) :
    let F (x : ℝ) := r*profilePrefix score v (profileVectorSplit T x)
    sInf (F '' Icc a b) = r*profilePrefix score v cu ∧
      sInf (F '' (if v < y then Icc a t else Icc t b)) = r*profilePrefix score v cp := by
  obtain ⟨ha,hb⟩ := profile_vector_split_window_ends ht.monotone hw
  have htN := profile_vector_split_le T t
  refine ⟨profile_prefix_spatial_inf ht (hpin.1.trans hpin.2) hr hu ?_,?_⟩
  · rw [ha,hb]
    ext k
    simp only [Finset.mem_coe,Finset.mem_range,mem_Icc,zero_le,true_and,Nat.lt_succ_iff]
  · by_cases h : v < y
    · simp only [if_pos h]
      rw [pinnedProfileCuts,if_pos h] at hp
      exact profile_prefix_spatial_inf ht hpin.1 hr hp (by
        rw [ha]
        ext k
        simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_range,mem_Icc,zero_le,true_and,Nat.lt_succ_iff]
        exact ⟨And.right,fun hk => ⟨hk.trans htN,hk⟩⟩)
    · simp only [if_neg h]
      rw [pinnedProfileCuts,if_neg h] at hp
      exact profile_prefix_spatial_inf ht hpin.2 hr hp (by
        rw [hb]
        ext k
        simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_range,mem_Icc,Nat.lt_succ_iff,and_comm])

#print axioms profile_window_minima_eq

end GW.LEANFULLA
