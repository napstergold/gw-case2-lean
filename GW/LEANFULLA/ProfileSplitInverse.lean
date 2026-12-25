import GW.LEANFULLA.ProfileLevelIntegral

/-! Reconstruct an ordered fitted vector from its least splits. -/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

/-- Appending the upper cut gives the boundary value when the
coordinate is never reached inside the band. -/
def profileSplitInverse {N : ℕ} (a b : ℝ) (cut : ℝ → ℕ) (i : Fin N) : ℝ :=
  sInf (insert b {v ∈ Icc a b | i.1 < cut v})

theorem profile_split_inverse_mem {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    (cut : ℝ → ℕ) (i : Fin N) : profileSplitInverse a b cut i ∈ Icc a b := by
  unfold profileSplitInverse
  have hl : ∀ v ∈ insert b {v ∈ Icc a b | i.1 < cut v}, a ≤ v := by
    intro v hv
    rcases mem_insert_iff.mp hv with rfl | hv
    · exact hab
    · exact hv.1.1
  exact ⟨le_csInf (insert_nonempty _ _) hl,csInf_le ⟨a,hl⟩ (mem_insert _ _)⟩

theorem profile_split_inverse_mono {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    (cut : ℝ → ℕ) : Monotone (profileSplitInverse (N := N) a b cut) := by
  intro i j hij
  unfold profileSplitInverse
  have hs : BddBelow (insert b {v ∈ Icc a b | i.1 < cut v}) := by
    refine ⟨a,fun v hv => ?_⟩
    rcases mem_insert_iff.mp hv with rfl | hv
    · exact hab
    · exact hv.1.1
  apply csInf_le_csInf hs (insert_nonempty _ _)
  intro v hv
  rcases mem_insert_iff.mp hv with rfl | hv
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨hv.1,(Fin.le_iff_val_le_val.mp hij).trans_lt hv.2⟩

/-- Below the upper cut, the split reaches every coordinate whose
inverse lies strictly below the level. The converse can fail only
at that coordinate's fitted level. -/
theorem profile_split_inverse_level {N : ℕ} {a b v : ℝ} (hv : v ∈ Ico a b)
    {cut : ℝ → ℕ} (hmono : MonotoneOn cut (Icc a b)) (i : Fin N)
    (hne : v ≠ profileSplitInverse a b cut i) :
    profileSplitInverse a b cut i ≤ v ↔ i.1 < cut v := by
  let S := insert b {w ∈ Icc a b | i.1 < cut w}
  have hS : S.Nonempty := insert_nonempty _ _
  have hl : BddBelow S := by
    refine ⟨a,fun w hw => ?_⟩
    rcases mem_insert_iff.mp hw with rfl | hw
    · exact hv.1.trans hv.2.le
    · exact hw.1.1
  constructor
  · intro h
    have hlt : sInf S < v := lt_of_le_of_ne h hne.symm
    obtain ⟨w,hw,hwv⟩ := exists_lt_of_csInf_lt hS hlt
    have hw' : w ∈ {w ∈ Icc a b | i.1 < cut w} :=
      (mem_insert_iff.mp hw).resolve_left (hwv.trans hv.2).ne
    exact hw'.2.trans_le (hmono hw'.1 ⟨hv.1,hv.2.le⟩ hwv.le)
  · intro h
    exact csInf_le hl (mem_insert_of_mem _ ⟨⟨hv.1,hv.2.le⟩,h⟩)

/-- Almost every level has the intended set of coordinates below it.
Only the upper endpoint and finitely many fitted levels are excluded. -/
theorem ae_profile_split_inverse_level {N : ℕ} {a b : ℝ} {cut : ℝ → ℕ}
    (hmono : MonotoneOn cut (Icc a b)) :
    ∀ᵐ v ∂(volume.restrict (Icc a b)),
      ∀ i : Fin N, profileSplitInverse a b cut i ≤ v ↔ i.1 < cut v := by
  have hnull (c : ℝ) : ∀ᵐ v ∂(volume.restrict (Icc a b)), v ≠ c := by
    apply ae_mono Measure.restrict_le_self
    change ∀ᵐ v ∂(volume : Measure ℝ), v ≠ c
    rw [ae_iff]
    simpa only [not_not,Set.setOf_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) c)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := a) (b := b)),
    hnull b, eventually_all.mpr (fun i : Fin N => hnull (profileSplitInverse a b cut i))]
    with v hv hb hi i
  exact profile_split_inverse_level ⟨hv.1,lt_of_le_of_ne hv.2 hb⟩ hmono i (hi i)

/-- An admissible split on either side of the pin puts each reconstructed
coordinate on the corresponding side as well. -/
theorem profile_split_inverse_pin {N : ℕ} {a b pin : ℝ} {atPin : ℕ}
    (hp : pin ∈ Icc a b) (cut : ℝ → ℕ)
    (hleft : ∀ v ∈ Icc a b, v < pin → cut v ≤ atPin)
    (hright : atPin ≤ cut pin) (i : Fin N) :
    (i.1 < atPin → profileSplitInverse a b cut i ≤ pin) ∧
    (atPin ≤ i.1 → pin ≤ profileSplitInverse a b cut i) := by
  let S := insert b {v ∈ Icc a b | i.1 < cut v}
  have hl : BddBelow S := by
    refine ⟨a,fun v hv => ?_⟩
    rcases mem_insert_iff.mp hv with rfl | hv
    · exact hp.1.trans hp.2
    · exact hv.1.1
  constructor
  · intro hi
    exact csInf_le hl (mem_insert_of_mem _ ⟨hp,hi.trans_le hright⟩)
  · intro hi
    refine le_csInf (insert_nonempty _ _) (fun v hv => ?_)
    rcases mem_insert_iff.mp hv with rfl | hv
    · exact hp.2
    · by_contra! h
      exact (not_lt_of_ge ((hleft v hv.1 h).trans hi)) hv.2

#print axioms profile_split_inverse_mem
#print axioms profile_split_inverse_mono
#print axioms ae_profile_split_inverse_level
#print axioms profile_split_inverse_pin

end GW.LEANFULLA
