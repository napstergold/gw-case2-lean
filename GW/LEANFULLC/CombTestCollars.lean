import GW.LEANFULLC.CombCommonTest
import GW.LEANFULLC.CombBoundary
import GW.LEANFULLC.CombCollarGap
import GW.LEANFULLC.CombResolvedRegions

/-! The exceptional set for the smooth population test in S10.2. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open private openRectangleBand openProfileRegion from GW.LEANFULLC.CombPopulationTest
open private returnStrip_in_stage from GW.LEANFULLC.CombMass
open private strip_order from GW.LEANFULLC.CombResolvedRegions

noncomputable section

private def fixedStart (D : CombDesign) (i : Fin 3) : Fin 3 → ℝ :=
  ![68/100+(i:ℕ)/50, 3/4, combReturnEnd D]

private def fixedEnd (D : CombDesign) (i : Fin 3) (j : ℕ) : Fin 3 → ℝ :=
  ![70/100+(i:ℕ)/50, D.start j, 87/100]

private abbrev OldIndex (D : CombDesign) (j : ℕ) :=
  Bool × (Σ k : Fin j, Fin (D.cells k))

private def oldBounds {D : CombDesign} {j : ℕ} (z : OldIndex D j) : ℝ × ℝ :=
  let c := D.center z.2.1 z.2.2
  let w := D.stripWidth z.2.1
  if z.1 then (c+w,c+2*w) else (c-2*w,c-w)

private theorem mem_oldBounds {D : CombDesign} {j : ℕ} (z : OldIndex D j) {u : ℝ} :
    u ∈ Icc (oldBounds z).1 (oldBounds z).2 ↔ u ∈ D.returnStrip z.1 z.2.1 z.2.2 := by
  rcases z with ⟨late,k,c⟩
  cases late <;> rfl

private theorem oldBounds_ordered {D : CombDesign} (h : D.allowed) {j : ℕ}
    (z : OldIndex D j) : (oldBounds z).1 ≤ (oldBounds z).2 := by
  have hw : 0 < D.stripWidth z.2.1 :=
    by
      unfold CombDesign.stripWidth CombDesign.spacing CombDesign.length
      have hθ := h.2.2.1
      have ha := (comb_stage_positive h z.2.1).1
      have hc := (comb_cells_rounded h z.2.1).1
      have hn : (0:ℝ) < (D.cells z.2.1 : ℝ) := by exact_mod_cast (show 0 < D.cells z.2.1 by omega)
      positivity
  rcases z with ⟨l,k,c⟩
  cases l <;> simp [oldBounds] <;> linarith

private theorem oldBounds_range {D : CombDesign} (h : D.allowed) {j : ℕ}
    (z : OldIndex D j) :
    (3/4:ℝ) ≤ (oldBounds z).1 ∧ (oldBounds z).2 ≤ (87/100:ℝ) := by
  have hab := oldBounds_ordered h z
  have ha := (mem_oldBounds z).1 (show (oldBounds z).1 ∈ Icc _ _ from ⟨le_rfl,hab⟩)
  have hb := (mem_oldBounds z).1 (show (oldBounds z).2 ∈ Icc _ _ from ⟨hab,le_rfl⟩)
  exact ⟨by linarith only [(returnStrip_in_stage h _ _ _ ha).1,(comb_stage_locations h z.2.1).1],
    by linarith only [(strip_order h _ j _ _ hb).2,(comb_return_end_bounds h).2]⟩

private def coreOuter (i : Fin 3) (ε : ℝ) : Set ℝ :=
  Icc (coreStart i-ε) (coreStart i+1/10+ε) \ core i

private def fixedCollar (D : CombDesign) (i : Fin 3) (j : ℕ) (ε : ℝ) : Set ℝ :=
  combIntervalBoundary Finset.univ (fixedStart D i)
    (fixedEnd D i j) ε

private def oldCollar (D : CombDesign) (j : ℕ) (ε : ℝ) : Set ℝ :=
  combIntervalBoundary (Finset.univ : Finset (OldIndex D j))
    (fun z => (oldBounds z).1) (fun z => (oldBounds z).2) ε

private theorem fixed_bounds {D : CombDesign} (h : D.allowed) (i : Fin 3) (j : ℕ) (k : Fin 3) :
    fixedStart D i k ∈ Icc (68/100:ℝ) (87/100) ∧
    fixedEnd D i j k ∈ Icc (68/100:ℝ) (87/100) := by
  have hs := (comb_stage_locations h j).1
  have he := comb_return_end_bounds h
  have hi : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  have hi' : ((i:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show (i:ℕ) ≤ 2 by omega)
  fin_cases k <;> norm_num [fixedStart,fixedEnd] <;>
    (try constructor) <;> (try constructor) <;> linarith only [hs,he.1 j,he.2,hi,hi']

private theorem collar_measurable {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ε : ℝ) :
    MeasurableSet (combIntervalBoundary s a b ε) :=
  MeasurableSet.biUnion s.finite_toSet.countable (fun _ _ => measurableSet_Icc.union measurableSet_Icc)

private theorem boundary_subset {ι : Type*} {s : Finset ι} {a b : ι → ℝ} {ε : ℝ}
    (hε : ε ≤ 1/100)
    (hab : ∀ z ∈ s, a z ∈ Icc (68/100:ℝ) (87/100) ∧ b z ∈ Icc (68/100:ℝ) (87/100)) :
    combIntervalBoundary s a b ε ⊆ Icc (67/100:ℝ) (88/100) := by
  intro x hx
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨ha,hb⟩ := hab z hz
  rcases hx with hx | hx
  · exact ⟨by linarith only [ha.1,hx.1,hε],by linarith only [ha.2,hx.2,hε]⟩
  · exact ⟨by linarith only [hb.1,hx.1,hε],by linarith only [hb.2,hx.2,hε]⟩

private theorem old_endpoint_range {D : CombDesign} (h : D.allowed) {j : ℕ} (z : OldIndex D j) :
    (oldBounds z).1 ∈ Icc (68/100:ℝ) (87/100) ∧
      (oldBounds z).2 ∈ Icc (68/100:ℝ) (87/100) := by
  have hab := oldBounds_ordered h z
  obtain ⟨ha,hb⟩ := oldBounds_range h z
  exact ⟨⟨by linarith only [ha],hab.trans hb⟩,⟨by linarith only [ha,hab],hb⟩⟩

private theorem coreOuter_mass (i : Fin 3) {ε : ℝ} (hε : 0 ≤ ε) :
    volume (coreOuter i ε) ≤ ENNReal.ofReal (2*ε) := by
  simpa [coreOuter,core,iUnion_const] using
    (comb_interval_collar_measure ({()} : Finset Unit) (fun _ => coreStart i)
      (fun _ => coreStart i+1/10) hε)

private theorem comb_old_stable {D : CombDesign} {j : ℕ} {ε x y : ℝ}
    (hx : x ∉ oldCollar D j ε) (hy : |y-x| ≤ ε) (late : Bool) :
    y ∈ combOldReturns D late j ↔ x ∈ combOldReturns D late j := by
  have he (k : Fin j) (c : Fin (D.cells k)) :
      y ∈ D.returnStrip late k c ↔ x ∈ D.returnStrip late k c := by
    let z : OldIndex D j := ⟨late,k,c⟩
    obtain ⟨hl,hr⟩ := comb_interval_boundary_stable hx hy z (Finset.mem_univ z)
    change y ∈ D.returnStrip z.1 z.2.1 z.2.2 ↔ x ∈ D.returnStrip z.1 z.2.1 z.2.2
    rw [← mem_oldBounds, ← mem_oldBounds]
    exact and_congr hl.1 hr.2
  simp only [combOldReturns,mem_iUnion]
  exact exists_congr (fun k => exists_congr (he k))

set_option maxHeartbeats 800000 in
/-- The three cutoffs of the test can use one exceptional set. Its
length counts each old early or late strip once. -/
theorem comb_test_collars {D : CombDesign} (h : D.allowed) (i : Fin 3) (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1/100) :
    ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ combCollarRegion i ε ∧
      volume B ≤ ENNReal.ofReal (ε*(14+8*∑ k ∈ Finset.range j, (D.cells k : ℝ))) ∧
      coreOuter i ε ⊆ B ∧
      combStableMembership (openRectangleBand i) B (ε/2) ∧
      combStableMembership (openProfileRegion D i ∩ (Icc (D.start j) (combReturnEnd D))ᶜ)
        B (ε/2) := by
  let C := coreOuter i ε
  let R := fixedCollar D i j ε
  let S := oldCollar D j ε
  let B := C ∪ (R ∪ S)
  have hRi : R ⊆ Icc (67/100:ℝ) (88/100) :=
    boundary_subset hε₁ (fun z _ => fixed_bounds h i j z)
  have hSi : S ⊆ Icc (67/100:ℝ) (88/100) :=
    boundary_subset hε₁ (fun z _ => old_endpoint_range h z)
  refine ⟨B, (measurableSet_Icc.diff measurableSet_Icc).union
      ((collar_measurable ..).union (collar_measurable ..)),
    union_subset (fun _ hx => Or.inl hx) ((union_subset hRi hSi).trans subset_union_right),
    ?_,subset_union_left,?_,?_⟩
  · have hR := comb_interval_boundary_measure (Finset.univ : Finset (Fin 3)) (fixedStart D i)
      (fixedEnd D i j) hε.le
    have hS := comb_interval_boundary_measure (Finset.univ : Finset (OldIndex D j))
      (fun z => (oldBounds z).1) (fun z => (oldBounds z).2) hε.le
    have hcard : (Fintype.card (OldIndex D j) : ℝ) =
        2*∑ k ∈ Finset.range j, (D.cells k : ℝ) := by
      simp [OldIndex,Fin.sum_univ_eq_sum_range]
    calc
      _ ≤ volume C + (volume R+volume S) := (measure_union_le _ _).trans
        (add_le_add_left (measure_union_le _ _) _)
      _ ≤ ENNReal.ofReal (2*ε) +
          (ENNReal.ofReal (4*ε*(Finset.univ : Finset (Fin 3)).card) +
            ENNReal.ofReal (4*ε*(Finset.univ : Finset (OldIndex D j)).card)) :=
        add_le_add (coreOuter_mass i hε.le) (add_le_add hR hS)
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,hcard]
        ring
  · intro x hx y hy
    have hd : |y-x| ≤ ε := hy.trans (by linarith)
    obtain ⟨hl,hr⟩ := comb_interval_boundary_stable (fun hx' : x ∈ R => hx (Or.inr (Or.inl hx')))
      hd (0 : Fin 3) (Finset.mem_univ _)
    have h' := and_congr (not_congr hl.2) (not_congr hr.1)
    simpa [openRectangleBand,fixedStart,fixedEnd] using h'
  · intro x hx y hy
    have hd : |y-x| ≤ ε := hy.trans (by linarith)
    have hw (k : Fin 3) := comb_interval_boundary_stable
      (fun hx' : x ∈ R => hx (Or.inr (Or.inl hx'))) hd k (Finset.mem_univ k)
    have hleft := hw 1
    have hright := hw 2
    simp [fixedStart,fixedEnd] at hleft hright
    have hearly := comb_old_stable (fun hx' : x ∈ S => hx (Or.inr (Or.inr hx'))) hd false
    have hlate := comb_old_stable (fun hx' : x ∈ S => hx (Or.inr (Or.inr hx'))) hd true
    obtain ⟨he,hl,hf⟩ := comb_eliminated_profile_regions h j
    have hform : openProfileRegion D i ∩ (Icc (D.start j) (combReturnEnd D))ᶜ =
        (D.profileRegion i \ Icc (D.start j) (combReturnEnd D)) ∩ Ioo (3/4:ℝ) (87/100) := by
      ext z
      change ((z ∈ D.profileRegion i ∧ z ∈ Ioo (3/4:ℝ) (87/100)) ∧
        z ∉ Icc (D.start j) (combReturnEnd D)) ↔
        ((z ∈ D.profileRegion i ∧ z ∉ Icc (D.start j) (combReturnEnd D)) ∧
          z ∈ Ioo (3/4:ℝ) (87/100))
      exact ⟨fun ⟨⟨hp,hz⟩,hn⟩ => ⟨⟨hp,hn⟩,hz⟩, fun ⟨⟨hp,hn⟩,hz⟩ => ⟨⟨hp,hz⟩,hn⟩⟩
    rw [hform]
    have hband : y ∈ Ioo (3/4:ℝ) (87/100) ↔ x ∈ Ioo (3/4:ℝ) (87/100) := by
      have hh := and_congr (not_congr hleft.1.2) (not_congr hright.2.1)
      simpa only [mem_Ioo, lt_iff_not_ge] using hh
    refine and_congr ?_ hband
    fin_cases i
    · change y ∈ D.profileRegion 0 \ Icc (D.start j) (combReturnEnd D) ↔
        x ∈ D.profileRegion 0 \ Icc (D.start j) (combReturnEnd D)
      rw [hf]
      have hh := or_congr
        (and_congr (and_congr hleft.1.1 (not_congr hleft.2.1)) (not_congr (or_congr hearly hlate)))
        (and_congr (not_congr hright.1.2) hright.2.2)
      simpa only [mem_union,mem_diff,mem_Ico,mem_Ioc,lt_iff_not_ge] using hh
    · change y ∈ D.profileRegion 1 \ Icc (D.start j) (combReturnEnd D) ↔
        x ∈ D.profileRegion 1 \ Icc (D.start j) (combReturnEnd D)
      rw [he]
      exact hearly
    · change y ∈ D.profileRegion 2 \ Icc (D.start j) (combReturnEnd D) ↔
        x ∈ D.profileRegion 2 \ Icc (D.start j) (combReturnEnd D)
      rw [hl]
      exact hlate

#print axioms comb_test_collars

end
end GW.LEANFULLC
