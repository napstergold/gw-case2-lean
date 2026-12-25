import GW.LEANFULLC.CombEarlyRankCuts
import GW.LEANFULLC.CombMass

/-! Identify the return labels on the four intervals of one construction cell. -/

open Set Finset

namespace GW.LEANFULLC

open LEANG1
open private returnStrip_in_cell returnStrip_in_stage from GW.LEANFULLC.CombMass

noncomputable section

private theorem comb_return_strip_unique_cell {D : CombDesign} (hD : D.allowed)
    {j k : ℕ} {i : Fin (D.cells j)} {l : Fin (D.cells k)} {late : Bool} {u : ℝ}
    (hu : u ∈ D.returnStrip late k l)
    (hc : u ∈ Set.Ioo (D.start j+(i.val : ℝ)*D.spacing j)
      (D.start j+((i.val : ℝ)+1)*D.spacing j)) :
    u ∈ D.returnStrip late j i := by
  have hs : 0 < D.spacing j := div_pos (div_pos (comb_stage_positive hD j).1 (by norm_num))
    (Nat.cast_pos.2 (Nat.zero_lt_of_lt i.isLt))
  have hsK : (D.cells j : ℝ)*D.spacing j = D.length j := by
    rw [mul_comm, CombDesign.spacing, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.ne_of_gt
      (Nat.zero_lt_of_lt i.isLt)))]
  have hi : (i.val : ℝ)+1 ≤ D.cells j := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hj : u ∈ Set.Ioo (D.start j) (D.start j+D.length j) :=
    ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs.le)).trans_lt hc.1,
      hc.2.trans_le (add_le_add_left ((mul_le_mul_of_nonneg_right hi hs.le).trans_eq hsK) _)⟩
  have hk := returnStrip_in_stage hD late k l hu
  have hloc := comb_stage_locations hD
  have hmono : StrictMono D.start := strictMono_nat_of_lt_succ fun m =>
    (lt_add_of_pos_right _ (div_pos (comb_stage_positive hD m).1 (by norm_num))).trans (hloc m).2.1
  have hdisj {a b : ℕ} (hab : a < b) : D.start a+D.length a ≤ D.start b :=
    (hloc a).2.1.le.trans (hmono.monotone (Nat.succ_le_of_lt hab))
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact (not_lt_of_ge (hdisj hjk) (hk.1.trans hj.2)).elim
  · have hl := returnStrip_in_cell hD late j l hu
    have hdisjCell {a b : Fin (D.cells j)} (hab : a < b) :
        D.start j+((a.val : ℝ)+1)*D.spacing j ≤ D.start j+(b.val : ℝ)*D.spacing j := by
      have hab' : (a.val : ℝ)+1 ≤ b.val := by
        exact_mod_cast (Nat.succ_le_of_lt (show a.val < b.val from hab))
      exact add_le_add_left (mul_le_mul_of_nonneg_right hab' hs.le) _
    rcases lt_trichotomy i l with hil | rfl | hli
    · exact (not_lt_of_ge (hdisjCell hil) (hl.1.trans hc.2)).elim
    · exact hu
    · exact (not_lt_of_ge (hdisjCell hli) (hc.1.trans hl.2)).elim
  · exact (not_lt_of_ge (hdisj hkj) (hj.1.trans hk.2)).elim

/-- Inside the open cell, the global strip sets agree with the two
strips of this cell. -/
theorem comb_early_cell_return_sets {D : CombDesign} (hD : D.allowed)
    (j : ℕ) (i : Fin (D.cells j)) {u : ℝ}
    (hu : u ∈ Set.Ioo (D.start j+(i.val : ℝ)*D.spacing j)
      (D.start j+((i.val : ℝ)+1)*D.spacing j)) :
    (u ∈ D.earlyReturns ↔ u ∈ D.returnStrip false j i) ∧
    (u ∈ D.lateReturns ↔ u ∈ D.returnStrip true j i) := by
  have hlocal (late : Bool) :
      (u ∈ ⋃ (k : ℕ) (l : Fin (D.cells k)), D.returnStrip late k l) ↔
        u ∈ D.returnStrip late j i := by
    constructor
    · intro h
      obtain ⟨k,l,hl⟩ := mem_iUnion₂.1 h
      exact comb_return_strip_unique_cell hD hl hu
    · exact fun h => mem_iUnion₂.2 ⟨j,i,h⟩
  exact ⟨hlocal false,hlocal true⟩

/-- All rows from the buffer through the late tooth lie inside the
open cell, and the five cut points lie between the checkpoints. -/
theorem comb_early_cell_cut_window {D : CombDesign} (hD : D.allowed)
    (j : ℕ) (i : Fin (D.cells j)) :
    let s := D.spacing j
    let w := D.stripWidth j
    let z := D.center j i
    let a := z-s/2+s/8
    78/100 ≤ a ∧ z+2*w ≤ 869/1000 ∧
      a ≤ z-2*w ∧ z-2*w ≤ z-w ∧ z-w ≤ z+w ∧ z+w ≤ z+2*w ∧
      Set.Icc a (z+2*w) ⊆ Set.Ioo (D.start j+(i.val : ℝ)*s)
        (D.start j+((i.val : ℝ)+1)*s) := by
  intro s w z a
  have ha := (comb_stage_locations hD j).1
  have ⟨hw, hws, hstrips⟩ := comb_strip_inside_cell hD j i
  change 0 < w at hw
  change 2*w ≤ s/16 at hws
  have hs : 0 < s := by linarith only [hw,hws]
  have hleft : a = D.start j+(i.val : ℝ)*s+s/8 := by
    dsimp only [a,z,CombDesign.center,s]
    ring
  have hright := (comb_return_sets hD).2.2
    (show z+2*w ∈ D.earlyReturns ∪ D.lateReturns from Or.inr
      (mem_iUnion₂.2 ⟨j,i,show z+2*w ∈ D.returnStrip true j i from
        ⟨by linarith only [hw],le_rfl⟩⟩))
  refine ⟨?_,by linarith only [hright.2],by dsimp [a]; linarith only [hws,hs],
    by linarith only [hw],by linarith only [hw],by linarith only [hw],?_⟩
  · rw [hleft]
    linarith only [ha,hs,mul_nonneg (Nat.cast_nonneg i.val) hs.le]
  · intro u hu
    have hl : D.start j+(i.val : ℝ)*s < a := by rw [hleft]; linarith only [hs]
    have hr := hstrips (Or.inr (show z+2*w ∈ Set.Icc (z+w) (z+2*w) from
      ⟨by linarith only [hw],le_rfl⟩))
    exact ⟨hl.trans_le hu.1, hu.2.trans_lt hr.2⟩

/-- The buffer and gap are filler and the two teeth have their own
profiles. A second visit exactly at the left endpoint of the late
tooth is excluded so a right-closed gap can be used for rank cuts. -/
theorem comb_early_cell_visit_profiles {D : CombDesign} (hD : D.allowed)
    (j : ℕ) (i : Fin (D.cells j)) {u : ℝ} :
    let s := D.spacing j
    let w := D.stripWidth j
    let z := D.center j i
    let a := z-s/2+s/8
    u ≠ z-2*w → u ≠ z+w →
    (u ∈ Set.Ioc a (z-2*w) → u ∈ D.profileRegion 0) ∧
    (u ∈ Set.Ioc (z-2*w) (z-w) → u ∈ D.profileRegion 1) ∧
    (u ∈ Set.Ioc (z-w) (z+w) → u ∈ D.profileRegion 0) ∧
    (u ∈ Set.Ioc (z+w) (z+2*w) → u ∈ D.profileRegion 2) := by
  intro s w z a h₁ h₂
  obtain ⟨ha,hb,h₀,h₁',h₂',h₃',hopen⟩ := comb_early_cell_cut_window hD j i
  have hfiller (hu : u ∈ Set.Icc a (z+2*w)) (he : u ∉ D.returnStrip false j i)
      (hl : u ∉ D.returnStrip true j i) : u ∈ D.profileRegion 0 := by
    have hp := comb_early_cell_return_sets hD j i (hopen hu)
    change u ∈ Set.Icc (3/4 : ℝ) (87/100) \ (D.earlyReturns ∪ D.lateReturns)
    exact ⟨⟨(by norm_num : (3:ℝ)/4 ≤ 78/100).trans (ha.trans hu.1),
      hu.2.trans (hb.trans (by norm_num))⟩,
      fun h => h.elim (he ∘ hp.1.1) (hl ∘ hp.2.1)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro hu
    have hlt := lt_of_le_of_ne hu.2 h₁
    exact hfiller ⟨hu.1.le,hu.2.trans (h₁'.trans (h₂'.trans h₃'))⟩
      (fun h => not_lt_of_ge h.1 hlt) (fun h => not_lt_of_ge h.1 (hlt.trans_le (h₁'.trans h₂')))
  · intro hu
    change u ∈ D.earlyReturns
    exact mem_iUnion₂.2 ⟨j,i,show u ∈ D.returnStrip false j i from ⟨hu.1.le,hu.2⟩⟩
  · intro hu
    have hlt := lt_of_le_of_ne hu.2 h₂
    exact hfiller ⟨(h₀.trans h₁').trans hu.1.le,hu.2.trans h₃'⟩
      (fun h => not_lt_of_ge h.2 hu.1) (fun h => not_lt_of_ge h.1 hlt)
  · intro hu
    change u ∈ D.lateReturns
    exact mem_iUnion₂.2 ⟨j,i,show u ∈ D.returnStrip true j i from ⟨hu.1.le,hu.2⟩⟩

#print axioms comb_early_cell_return_sets
#print axioms comb_early_cell_cut_window
#print axioms comb_early_cell_visit_profiles

end

end GW.LEANFULLC
