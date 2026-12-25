import GW.LEANFULLC.CombEarlyConstruction

/-! Complete cells between two truncated exterior comparisons give
a lower bound on the distance between their likelihood ranks. -/

open Finset

namespace GW.LEANFULLC

open LEANG1

noncomputable section

/-- Both teeth of the earlier cell lie between its early cut and the
left buffer cut of any later cell. -/
theorem comb_early_rank_separation {D : CombDesign} (hD : D.allowed) (j : ℕ)
    {i l : Fin (D.cells j)} (hil : i < l) (w : Sample (D.n j))
    (hend : ∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000)
    {r : CombReturnSlabRank (D.n j)}
    (hr : combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
      (fun a => (combReturnObserved (w a)).1) r)
    (hcnt : combEarlyCellCounts D j i w) :
    let N := (D.n j : ℝ)*D.a j/D.cells j
    let b := combReturnVisitCut w r (D.center j l-D.spacing j/2+D.spacing j/8)
    let k := combReturnVisitCut w r (D.center j i-2*D.stripWidth j)
    (k : ℝ)+N/4 ≤ b := by
  classical
  intro N b k
  let s := D.spacing j
  let d := D.stripWidth j
  let z := D.center j i
  let a := D.center j l-s/2+s/8
  let c := combReturnVisitCut w r
  let m := c (z-d)
  let g := c (z+d)
  let e := c (z+2*d)
  have ⟨ha,he,hak,hkm,hmg,hge,hiCell⟩ := comb_early_cell_cut_window hD j i
  have ⟨_,he',hak',hkm',hmg',hge',hlCell⟩ := comb_early_cell_cut_window hD j l
  have hj : (i.val : ℝ)+1 ≤ (l.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hil
  have hd : 0 < d := (comb_strip_inside_cell hD j i).1
  have hs' := (comb_strip_inside_cell hD j i).2.1
  change 2*d ≤ s/16 at hs'
  have hs : 0 ≤ s := by linarith only [hd,hs']
  have hcell := mul_le_mul_of_nonneg_right hj hs
  have hei := (hiCell ⟨hak.trans (hkm.trans (hmg.trans hge)),le_rfl⟩).2
  change z+2*d < D.start j+((i.val:ℝ)+1)*s at hei
  have hal := (hlCell ⟨le_rfl,hak'.trans (hkm'.trans (hmg'.trans hge'))⟩).1
  change D.start j+(l.val:ℝ)*s < a at hal
  have hea : z+2*d ≤ a := hei.le.trans ((add_le_add_left hcell _).trans hal.le)
  have hle : e ≤ b := comb_return_visit_cut_mono w r hea
  have hk : k ≤ m := comb_return_visit_cut_mono w r hkm
  have hm : m ≤ g := comb_return_visit_cut_mono w r hmg
  have hg : g ≤ e := comb_return_visit_cut_mono w r hge
  have hc (x y : ℝ) (hx : (78:ℝ)/100 ≤ x) (hy : y ≤ (869:ℝ)/1000) :
      ((Ico (c x) (c y)).card : ℝ) = combSampleSlabCount w x y := by
    rw [comb_return_visit_stretch_card D w hend hr hx hy]
    unfold combSampleSlabCount
    apply congrArg (fun S : Finset (Fin (D.n j)) => (S.card : ℝ))
    ext t
    simp only [mem_filter,mem_univ,true_and,combReturnSlab,Set.mem_setOf_eq]
  have hE : N/8 ≤ (m:ℝ)-k := by
    have h := hcnt.1.1.trans_eq
      (hc _ _ (ha.trans hak) (hmg.trans (hge.trans he))).symm
    change N/8 ≤ ((Ico k m).card : ℝ) at h
    simpa only [Nat.card_Ico,Nat.cast_sub hk] using h
  have hL : N/8 ≤ (e:ℝ)-g := by
    have h := hcnt.2.1.1.trans_eq
      (hc _ _ (ha.trans (hak.trans (hkm.trans hmg))) he).symm
    change N/8 ≤ ((Ico g e).card : ℝ) at h
    simpa only [Nat.card_Ico,Nat.cast_sub hg] using h
  have hm' : (m:ℝ) ≤ g := by exact_mod_cast hm
  have hle' : (e:ℝ) ≤ b := by exact_mod_cast hle
  linarith only [hE,hL,hm',hle']

/-- The spacing gains from successive cells add. This is the distance
used when checking whether two truncated stretches overlap. -/
theorem comb_early_rank_gap_chain {K : ℕ} (b k : ℕ → ℝ) (g : ℝ)
    (horder : ∀ i < K, b i ≤ k i) (hstep : ∀ i, i+1 < K → k i+g ≤ b (i+1))
    {i l : ℕ} (hil : i < l) (hl : l < K) :
    k i+((l-i : ℕ) : ℝ)*g ≤ b l := by
  have hchain (t : ℕ) (ht : i+1 ≤ t) :
      t < K → k i+((t-i : ℕ) : ℝ)*g ≤ b t := by
    induction t, ht using Nat.le_induction with
    | base =>
      intro ht
      simpa only [Nat.add_sub_cancel_left,Nat.cast_one,one_mul] using hstep i ht
    | succ t ht ih =>
      intro hk
      have ht' : t < K := (Nat.lt_succ_self t).trans hk
      have hprev := ih ht'
      have hnext := hstep t hk
      have hmid := horder t ht'
      have he : t+1-i = (t-i)+1 := by omega
      rw [he,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
      exact (add_le_add_right (hprev.trans hmid) g).trans hnext
  exact hchain l hil hl

#print axioms comb_early_rank_separation
#print axioms comb_early_rank_gap_chain

end

end GW.LEANFULLC
