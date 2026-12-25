import GW.LEANFULLC.CombCollarMeasure

/-! The parts eliminated in S10.2 use only finitely many strips,
even when the retained part contains infinitely many stages. -/

open Set
open scoped BigOperators

namespace GW.LEANFULLC

open private returnStrip_in_stage from GW.LEANFULLC.CombMass

noncomputable section

def combReturnEnd (D : CombDesign) : ℝ :=
  (4/5:ℝ) + ∑' k, 2*D.length k

def combOldReturns (D : CombDesign) (late : Bool) (j : ℕ) : Set ℝ :=
  ⋃ k : Fin j, ⋃ c : Fin (D.cells k), D.returnStrip late k c

private theorem comb_start_strictMono {D : CombDesign} (h : D.allowed) : StrictMono D.start :=
  strictMono_nat_of_lt_succ fun j => (lt_add_of_pos_right (D.start j)
    (div_pos (comb_stage_positive h j).1 (by norm_num))).trans (comb_stage_locations h j).2.1

theorem comb_return_end_bounds {D : CombDesign} (h : D.allowed) :
    (∀ j, D.start j ≤ combReturnEnd D) ∧ combReturnEnd D ≤ (69/80:ℝ) := by
  obtain ⟨ha,hcap⟩ := comb_mass_summable h
  have he (k : ℕ) : 2*D.length k = (1/2:ℝ)*D.a k := by unfold CombDesign.length; ring
  constructor
  · intro j
    unfold CombDesign.start combReturnEnd
    simp_rw [he]
    exact add_le_add_left ((ha.mul_left (1/2:ℝ)).sum_le_tsum (Finset.range j)
      (fun k _ => mul_nonneg (by norm_num) (comb_stage_positive h k).1.le)) _
  · unfold combReturnEnd
    simp_rw [he]
    rw [tsum_mul_left]
    linarith only [hcap]

private theorem strip_order {D : CombDesign} (h : D.allowed) (late : Bool)
    (j k : ℕ) (c : Fin (D.cells k)) {u : ℝ} (hu : u ∈ D.returnStrip late k c) :
    (u < D.start j ↔ k < j) ∧ u < combReturnEnd D := by
  have hmono := comb_start_strictMono h
  have hu₀ := returnStrip_in_stage h late k c hu
  have hlast := hu₀.2.trans (comb_stage_locations h k).2.1
  refine ⟨⟨?_, fun hj => hlast.trans_le (hmono.monotone (Nat.succ_le_of_lt hj))⟩,
    hlast.trans_le ((comb_return_end_bounds h).1 (k+1))⟩
  intro huj
  by_contra hkj
  exact huj.not_le ((hmono.monotone (Nat.le_of_not_gt hkj)).trans hu₀.1.le)

private theorem comb_resolved_strip_set {D : CombDesign} (h : D.allowed) (late : Bool) (j : ℕ) :
    (⋃ k, ⋃ c : Fin (D.cells k), D.returnStrip late k c) \ Icc (D.start j) (combReturnEnd D) =
      combOldReturns D late j := by
  ext u
  constructor
  · intro hu
    obtain ⟨k,c,hc⟩ := mem_iUnion₂.mp hu.1
    have hh := strip_order h late j k c hc
    have hu' : u < D.start j := lt_of_not_ge (fun h₀ => hu.2 ⟨h₀,hh.2.le⟩)
    exact mem_iUnion₂.mpr ⟨⟨k,hh.1.mp hu'⟩,c,hc⟩
  · intro hu
    obtain ⟨k,c,hc⟩ := mem_iUnion₂.mp hu
    refine ⟨mem_iUnion₂.mpr ⟨k,c,hc⟩,?_⟩
    exact fun hh => ((strip_order h late j k c hc).1.mpr k.isLt).not_le hh.1

/-- The retained interval removes exactly the strips of stage `j`
and all later stages. The same finite strip sets describe the cuts
within the eliminated filler. -/
theorem comb_eliminated_profile_regions {D : CombDesign} (h : D.allowed) (j : ℕ) :
    let R := Icc (D.start j) (combReturnEnd D)
    D.profileRegion 1 \ R = combOldReturns D false j ∧
    D.profileRegion 2 \ R = combOldReturns D true j ∧
    D.profileRegion 0 \ R =
      (Ico (3/4:ℝ) (D.start j) \ (combOldReturns D false j ∪ combOldReturns D true j)) ∪
        Ioc (combReturnEnd D) (87/100) := by
  intro R
  have he : D.earlyReturns \ R = combOldReturns D false j :=
    comb_resolved_strip_set h false j
  have hl : D.lateReturns \ R = combOldReturns D true j :=
    comb_resolved_strip_set h true j
  refine ⟨by simpa [CombDesign.profileRegion] using he,
    by simpa [CombDesign.profileRegion] using hl,?_⟩
  have hstart := (comb_stage_locations h j).1
  have hEnd := comb_return_end_bounds h
  have hleft {u : ℝ} (hu : u < D.start j) : u ∉ R := fun h => hu.not_le h.1
  have hright {u : ℝ} (hu : combReturnEnd D < u) : u ∉ R := fun h => hu.not_le h.2
  have hrStrip {u : ℝ} (hu : u ∈ D.earlyReturns ∪ D.lateReturns) : u < combReturnEnd D := by
    rcases hu with he' | hl'
    · obtain ⟨k,c,hc⟩ := mem_iUnion₂.mp he'
      exact (strip_order h false j k c hc).2
    · obtain ⟨k,c,hc⟩ := mem_iUnion₂.mp hl'
      exact (strip_order h true j k c hc).2
  ext u
  change u ∈ (Icc (3/4:ℝ) (87/100) \ (D.earlyReturns ∪ D.lateReturns)) \ R ↔ _
  constructor
  · intro hu
    by_cases hbefore : u < D.start j
    · refine Or.inl ⟨⟨hu.1.1.1,hbefore⟩,?_⟩
      rw [← he,← hl]
      exact fun hm => hu.1.2 (hm.elim (fun hm => Or.inl hm.1) (fun hm => Or.inr hm.1))
    · exact Or.inr ⟨lt_of_not_ge (fun hend => hu.2 ⟨le_of_not_gt hbefore,hend⟩),hu.1.1.2⟩
  · rintro (hu | hu)
    · have hR := hleft hu.1.2
      refine ⟨⟨⟨hu.1.1,by linarith only [hu.1.2,hEnd.1 j,hEnd.2]⟩,?_⟩,hR⟩
      intro hmem
      apply hu.2
      rw [← he,← hl]
      exact hmem.elim (fun h => Or.inl ⟨h,hR⟩) (fun h => Or.inr ⟨h,hR⟩)
    · exact ⟨⟨⟨by linarith only [hstart,hEnd.1 j,hu.1],hu.2⟩,
        fun h => hu.1.not_le (hrStrip h).le⟩,hright hu.1⟩

#print axioms comb_return_end_bounds
#print axioms comb_eliminated_profile_regions

end

end GW.LEANFULLC
