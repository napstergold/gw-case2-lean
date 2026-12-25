import GW.LEANFULLC.CombGeometry

/-! Exact Lebesgue lengths of the early and late returns in S10.1. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

/-- A single early or late return interval. -/
noncomputable def CombDesign.returnStrip (D : CombDesign) (late : Bool) (j : ℕ)
    (i : Fin (D.cells j)) : Set ℝ :=
  let x := D.center j i
  let w := D.stripWidth j
  if late then Icc (x+w) (x+2*w) else Icc (x-2*w) (x-w)

private theorem returnStrip_measurable (D : CombDesign) (late : Bool) (j : ℕ)
    (i : Fin (D.cells j)) : MeasurableSet (D.returnStrip late j i) := by
  cases late <;> exact measurableSet_Icc

private theorem returnStrip_in_cell {D : CombDesign} (h : D.allowed) (late : Bool) (j : ℕ)
    (i : Fin (D.cells j)) :
    D.returnStrip late j i ⊆ Ioo (D.start j+(i:ℕ)*D.spacing j)
      (D.start j+((i:ℕ)+1)*D.spacing j) := by
  have hsub := (comb_strip_inside_cell h j i).2.2
  cases late
  · exact subset_union_left.trans hsub
  · exact subset_union_right.trans hsub

private theorem returnStrip_in_stage {D : CombDesign} (h : D.allowed) (late : Bool) (j : ℕ)
    (i : Fin (D.cells j)) :
    D.returnStrip late j i ⊆ Ioo (D.start j) (D.start j+D.length j) := by
  have hn : 0 < (D.cells j : ℝ) := by
    have := (comb_cells_rounded h j).1
    exact_mod_cast (by omega : 0 < D.cells j)
  have hs : 0 < D.spacing j := div_pos
    (div_pos (comb_stage_positive h j).1 (by norm_num)) hn
  have hclose : (D.cells j : ℝ)*D.spacing j = D.length j := by
    rw [mul_comm, CombDesign.spacing, div_mul_cancel₀ _ hn.ne']
  have hi : ((i:ℕ):ℝ)+1 ≤ (D.cells j : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  exact (returnStrip_in_cell h late j i).trans (Ioo_subset_Ioo
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs.le))
    (add_le_add_left ((mul_le_mul_of_nonneg_right hi hs.le).trans_eq hclose) _))

private theorem returnStrip_volume (D : CombDesign) (late : Bool)
    (j : ℕ) (i : Fin (D.cells j)) :
    volume (D.returnStrip late j i) = ENNReal.ofReal (D.stripWidth j) := by
  cases late
  · change volume (Icc (D.center j i-2*D.stripWidth j) (D.center j i-D.stripWidth j)) = _
    rw [Real.volume_Icc]
    congr 1
    ring
  · change volume (Icc (D.center j i+D.stripWidth j) (D.center j i+2*D.stripWidth j)) = _
    rw [Real.volume_Icc]
    congr 1
    ring

private theorem return_strips_disjoint_cells {D : CombDesign} (h : D.allowed) (late : Bool) (j : ℕ) :
    Pairwise (fun i k : Fin (D.cells j) => Disjoint (D.returnStrip late j i) (D.returnStrip late j k)) := by
  have hn : 0 < (D.cells j : ℝ) := by
    have := (comb_cells_rounded h j).1
    exact_mod_cast (by omega : 0 < D.cells j)
  have hs : 0 < D.spacing j := div_pos
    (div_pos (comb_stage_positive h j).1 (by norm_num)) hn
  have hdisj {i k : Fin (D.cells j)} (hik : i < k) :
      Disjoint (D.returnStrip late j i) (D.returnStrip late j k) := by
    refine Disjoint.mono (returnStrip_in_cell h late j i) (returnStrip_in_cell h late j k) ?_
    have hh : ((i:ℕ):ℝ)+1 ≤ ((k:ℕ):ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (show (i:ℕ) < (k:ℕ) from hik))
    refine Set.disjoint_left.2 (fun u hu hv => ?_)
    exact (not_lt_of_ge (add_le_add_left (mul_le_mul_of_nonneg_right hh hs.le) (D.start j)))
      (lt_trans hv.1 hu.2)
  intro i k hik
  rcases lt_or_gt_of_ne hik with hi | hk
  · exact hdisj hi
  · exact (hdisj hk).symm

private theorem return_strips_disjoint_stages {D : CombDesign} (h : D.allowed) (late : Bool) :
    Pairwise (fun j k : ℕ => Disjoint (⋃ i, D.returnStrip late j i) (⋃ i, D.returnStrip late k i)) := by
  have hloc := comb_stage_locations h
  have hmono : StrictMono D.start := strictMono_nat_of_lt_succ fun j =>
    (lt_add_of_pos_right (D.start j) (div_pos (comb_stage_positive h j).1 (by norm_num))).trans
      (hloc j).2.1
  have hsub (j : ℕ) : (⋃ i, D.returnStrip late j i) ⊆ Ioo (D.start j) (D.start j+D.length j) :=
    iUnion_subset fun i => returnStrip_in_stage h late j i
  have hd {j k : ℕ} (hjk : j < k) :
      Disjoint (⋃ i, D.returnStrip late j i) (⋃ i, D.returnStrip late k i) := by
    refine Disjoint.mono (hsub j) (hsub k) (Set.disjoint_left.2 fun u hu hv => ?_)
    exact (not_lt_of_ge ((hloc j).2.1.le.trans (hmono.monotone (Nat.succ_le_of_lt hjk))))
      (hv.1.trans hu.2)
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with hj | hk
  · exact hd hj
  · exact (hd hk).symm

/-- The return strips of each orientation in stage j have total
length theta times the stage mass divided by sixteen. -/
theorem comb_stage_return_length {D : CombDesign} (h : D.allowed) (late : Bool) (j : ℕ) :
    volume (⋃ i, D.returnStrip late j i) = ENNReal.ofReal (D.theta*D.a j/16) := by
  have hw (i : Fin (D.cells j)) : 0 ≤ D.stripWidth j := (comb_strip_inside_cell h j i).1.le
  have hn : 0 < (D.cells j : ℝ) := by
    have := (comb_cells_rounded h j).1
    exact_mod_cast (by omega : 0 < D.cells j)
  rw [measure_iUnion (return_strips_disjoint_cells h late j) (returnStrip_measurable D late j)]
  simp_rw [returnStrip_volume D late]
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  unfold CombDesign.stripWidth CombDesign.spacing CombDesign.length
  field_simp [hn.ne']
  ring

/-- The two return orientations each have one sixteenth of theta times
the total stage mass as their Lebesgue length. -/
theorem comb_total_return_length {D : CombDesign} (h : D.allowed) :
    volume D.earlyReturns = ENNReal.ofReal (D.theta*(∑' j, D.a j)/16) ∧
      volume D.lateReturns = ENNReal.ofReal (D.theta*(∑' j, D.a j)/16) := by
  have hθ : 0 ≤ D.theta := h.2.2.1.le
  have ha := (comb_mass_summable h).1
  have hlen (late : Bool) :
      volume (⋃ j, ⋃ i, D.returnStrip late j i) = ENNReal.ofReal (D.theta*(∑' j, D.a j)/16) := by
    rw [measure_iUnion (return_strips_disjoint_stages h late)
      (fun j => MeasurableSet.iUnion (returnStrip_measurable D late j))]
    simp_rw [comb_stage_return_length h late]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j => div_nonneg (mul_nonneg hθ (comb_stage_positive h j).1.le) (by norm_num))
      ((ha.mul_left D.theta).div_const 16), tsum_div_const, tsum_mul_left]
  exact ⟨hlen false,hlen true⟩

/-- Both return sets are measurable and lie inside the filler interval. -/
theorem comb_return_sets {D : CombDesign} (h : D.allowed) :
    MeasurableSet D.earlyReturns ∧ MeasurableSet D.lateReturns ∧
      D.earlyReturns ∪ D.lateReturns ⊆ Icc (4/5 : ℝ) (69/80) := by
  have hm (late : Bool) : MeasurableSet (⋃ j, ⋃ i, D.returnStrip late j i) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion (returnStrip_measurable D late j)
  have hs (late : Bool) : (⋃ j, ⋃ i, D.returnStrip late j i) ⊆ Icc (4/5 : ℝ) (69/80) := by
    refine iUnion_subset fun j => iUnion_subset fun i => (returnStrip_in_stage h late j i).trans ?_
    have hl := comb_stage_locations h j
    exact fun _ hx => ⟨hl.1.trans hx.1.le,hx.2.le.trans (hl.2.1.le.trans hl.2.2)⟩
  exact ⟨hm false,hm true,union_subset (hs false) (hs true)⟩

/-- A second visit belongs to at most one of the return orientations. -/
theorem comb_return_sets_disjoint {D : CombDesign} (h : D.allowed) :
    Disjoint D.earlyReturns D.lateReturns := by
  refine Set.disjoint_left.2 fun x hx hy => ?_
  obtain ⟨j,hx⟩ := mem_iUnion.mp hx
  obtain ⟨i,hx⟩ := mem_iUnion.mp hx
  obtain ⟨k,hy⟩ := mem_iUnion.mp hy
  obtain ⟨l,hy⟩ := mem_iUnion.mp hy
  change x ∈ D.returnStrip false j i at hx
  change x ∈ D.returnStrip true k l at hy
  have hloc := comb_stage_locations h
  have hstage : StrictMono D.start := strictMono_nat_of_lt_succ fun j =>
    (lt_add_of_pos_right (D.start j) (div_pos (comb_stage_positive h j).1 (by norm_num))).trans
      (hloc j).2.1
  have hstage' {j k : ℕ} (hjk : j < k) :
      D.start j+D.length j ≤ D.start k :=
    (hloc j).2.1.le.trans (hstage.monotone (Nat.succ_le_of_lt hjk))
  have hxj := returnStrip_in_stage h false j i hx
  have hyk := returnStrip_in_stage h true k l hy
  rcases lt_trichotomy j k with hjk | hjk | hkj
  · exact (not_lt_of_ge (hstage' hjk)) (hyk.1.trans hxj.2)
  · subst k
    have hn : 0 < (D.cells j : ℝ) := by
      have := (comb_cells_rounded h j).1
      exact_mod_cast (by omega : 0 < D.cells j)
    have hs : 0 < D.spacing j := div_pos
      (div_pos (comb_stage_positive h j).1 (by norm_num)) hn
    have hcell {i l : Fin (D.cells j)} (hil : i < l) :
        D.start j+((i:ℕ)+1)*D.spacing j ≤ D.start j+(l:ℕ)*D.spacing j := by
      have hil' : ((i:ℕ):ℝ)+1 ≤ ((l:ℕ):ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (show (i:ℕ) < (l:ℕ) from hil))
      exact add_le_add_left (mul_le_mul_of_nonneg_right hil' hs.le) _
    have hx' := returnStrip_in_cell h false j i hx
    have hy' := returnStrip_in_cell h true j l hy
    rcases lt_trichotomy i l with hil | hil | hli
    · exact (not_lt_of_ge (hcell hil)) (hy'.1.trans hx'.2)
    · subst l
      have hw := (comb_strip_inside_cell h j i).1
      have hx₁ : x ≤ D.center j i-D.stripWidth j := hx.2
      have hy₁ : D.center j i+D.stripWidth j ≤ x := hy.1
      linarith only [hw,hx₁,hy₁]
    · exact (not_lt_of_ge (hcell hli)) (hx'.1.trans hy'.2)
  · exact (not_lt_of_ge (hstage' hkj)) (hxj.1.trans hyk.2)

/-- The length removed from the filler interval is theta times the
total stage mass divided by eight. -/
theorem comb_combined_return_length {D : CombDesign} (h : D.allowed) :
    volume (D.earlyReturns ∪ D.lateReturns) = ENNReal.ofReal (D.theta*(∑' j, D.a j)/8) := by
  have ha : 0 ≤ ∑' j, D.a j := tsum_nonneg fun j => (comb_stage_positive h j).1.le
  have hθ : 0 ≤ D.theta := h.2.2.1.le
  have hnonneg : 0 ≤ D.theta*(∑' j, D.a j)/16 := by positivity
  rw [measure_union (comb_return_sets_disjoint h) (comb_return_sets h).2.1,
    (comb_total_return_length h).1,(comb_total_return_length h).2,
    ← ENNReal.ofReal_add hnonneg hnonneg]
  congr 1
  ring

#print axioms comb_stage_return_length
#print axioms comb_total_return_length
#print axioms comb_return_sets

#print axioms comb_return_sets_disjoint
#print axioms comb_combined_return_length

end GW.LEANFULLC
