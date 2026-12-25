import GW.LEANFULLC.CombEarlyPrefixSplit
import GW.LEANFULLC.CombEarlyAllCounts
import GW.LEANFULLC.CombReturnInitialBall

/-! The incoming comparison (S10.14) at the actual likelihood ranks. -/

open Finset

namespace GW.LEANFULLC

open LEANG1 LEANSW LEANJ4A

noncomputable section

def combEarlyRankLabel {n : ℕ} (D : CombDesign) (w : Sample n)
    (r : CombReturnSlabRank n) (p : ℕ) : Fin 3 :=
  if hp : p < r.1.val then (combReturnLabel D (w (r.2 ⟨p,hp⟩))).getD 0 else 0

def combEarlyRankNoise {n : ℕ} (D : CombDesign) (w : Sample n) (r : CombReturnSlabRank n)
    (J : Finset ℕ) : ℝ :=
  |combReturnRankOracle w r J| +
    ∑ i : Fin 3, combReturnRankDiscrepancy D w r (J.filter (fun p => combEarlyRankLabel D w r p = i)) i

/-- The two exterior maxima and the buffer maximum in S10.4. -/
def combEarlyIncomingBound (D : CombDesign) (j : ℕ) (i : Fin (D.cells j))
    (w : Sample (D.n j)) (r : CombReturnSlabRank (D.n j)) (F : ℝ → ℝ) (B : ℝ) : Prop :=
  let N := (D.n j : ℝ)*D.a j/D.cells j
  let s := D.spacing j
  let z := D.center j i
  let b := combReturnVisitCut w r (z-s/2+s/8)
  let k := combReturnVisitCut w r (z-2*D.stripWidth j)
  let Z := combEarlyRankNoise D w r
  let L := combEarlyPrefixMax 0 b (fun p => Z (Ico p b)-(b-p : ℕ)*(s/16))
  let R := combEarlyPrefixMax k r.1.val (fun p => Z (Ico k p)-(p-k : ℕ)*(s/16))
  let W := combEarlyPrefixMax b k (fun p => Z (Ico p k))
  let e₀ := coarseRadius (D.n j)
  combPrefixPotential w F (combReturnRankCut w r k) ≤
    L+R+W+205*D.filler*D.lambda*Real.sqrt N/4+N*(3*B+80*e₀^2)

set_option maxHeartbeats 900000 in
theorem comb_early_incoming_at_cell {D : CombDesign} (hD : D.allowed)
    (j : ℕ) (i : Fin (D.cells j)) (w : Sample (D.n j)) {F : ℝ → ℝ} (hF : F ∈ fits w)
    (hleft : |F (78/100)-78/100| ≤ 1/1000) (hright : |F (869/1000)-869/1000| ≤ 1/1000)
    (hfirst : ∀ a, (visitPair (w a).1).1 < 78/100)
    (hend : ∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000)
    (hends : ∀ a, (visitPair (w a).1).2 ≠ D.center j i-2*D.stripWidth j ∧
      (visitPair (w a).1).2 ≠ D.center j i+D.stripWidth j)
    (hpeak : ∀ a b, combReturnLabel D (w a) = some b →
      (visitPair (w a).1).1 ∈ combPeakInterval D b)
    {r : CombReturnSlabRank (D.n j)}
    (hr : combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
      (fun a => (combReturnObserved (w a)).1) r)
    (hcounts : combEarlyCellCounts D j i w) {B : ℝ} (hB : 0 ≤ B)
    (he₁ : coarseRadius (D.n j) ≤ 1/1000) (he₂ : coarseRadius (D.n j) ≤ D.peakWidth)
    (herr : ∀ b x, x ∈ combPeakInterval D b → |F x-x| ≤ coarseRadius (D.n j))
    (hsmall : 3*B+80*coarseRadius (D.n j)^2 ≤ D.spacing j/16)
    (hforce : ∀ a u, u ∈ combCheckpointBand →
      |∫ x, (F x-x)*combReturnForcing D a u (D.center j i-D.spacing j/4) x ∂combCoreLaw a| ≤ B) :
    combEarlyIncomingBound D j i w r F B := by
  classical
  let s := D.spacing j
  let d := D.stripWidth j
  let z := D.center j i
  let y := z-s/4
  let a := z-s/2+s/8
  let u := z-2*d
  let c := combReturnVisitCut w r
  let b := c a
  let k := c u
  let N := (D.n j : ℝ)*D.a j/D.cells j
  let S p := (combReturnRankMark w r F p).score y
  let Z := combEarlyRankNoise D w r
  let ℓ := combEarlyRankLabel D w r
  let e₀ := coarseRadius (D.n j)
  let A := 3*B+80*e₀^2
  have he₀ : 0 ≤ e₀ := by dsimp [e₀,coarseRadius]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  change A ≤ s/16 at hsmall
  have hs : 0 ≤ s := by
    have hh := (le_div_iff₀ (by norm_num : (0:ℝ) < 16)).1 (hA.trans hsmall)
    simpa only [zero_mul] using hh
  have hwidth : 500*D.peakWidth ≤ 1 := by
    have h := hD.2.2.2.2.2.2.2.1
    linarith only [h]
  have hy : y ∈ Set.Icc (4/5 : ℝ) (69/80) := (comb_early_cell_tests hD j i).1
  have hy' : y ∈ Set.Icc (79/100 : ℝ) (87/100) :=
    ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  obtain ⟨ha,hu,hab,hb₁,hb₂,hb₃,_⟩ := comb_early_cell_cut_window hD j i
  have hu' : u ≤ (869:ℝ)/1000 := hb₁.trans (hb₂.trans (hb₃.trans hu))
  obtain ⟨_,hay,huy,hnear,_⟩ := comb_early_cell_offsets hD j i
  change a = y-s/8 at hay
  change y+3*s/16 ≤ u at huy
  have hbk : b ≤ k := comb_return_visit_cut_mono w r hab
  have hkr : k ≤ r.1.val := cutCount_le _ _ _
  have hR := hr.1.trans (comb_return_likelihood_rows D w hend)
  have hrow {p : ℕ} (hp : p < r.1.val) :
      combReturnRankVisit w r p ∈ combCheckpointBand ∧
      combReturnRankFirst w r p ∈ combPeakInterval D (ℓ p) := by
    let l := r.2 ⟨p,hp⟩
    have hm : l ∈ Set.range r.2 := Set.mem_range_self (⟨p,hp⟩ : Fin r.1.val)
    have hrow := hm
    rw [hR] at hrow
    have hs' := hm
    rw [hr.1] at hs'
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.1 hs'.1
    refine ⟨?_,?_⟩
    · exact ⟨by simpa only [combReturnRankVisit,dif_pos hp] using hrow.1.1.le,
        by simpa only [combReturnRankVisit,dif_pos hp] using hrow.1.2.le⟩
    · have hq' : combReturnLabel D (w l) = some q := hq
      simpa only [combReturnRankFirst,ℓ,combEarlyRankLabel,dif_pos hp,l,hq',Option.getD_some]
        using hpeak l q hq'
  have htestGap p (hp : p < r.1.val) : 0 < (combReturnRankMark w r F p).gap y := by
    have hx := (comb_peak_interval_range hD (ℓ p) (hrow hp).2).2
    have hf := (abs_le.1 (herr _ _ (hrow hp).2)).2
    rw [combReturnRankMark,dif_pos hp,combReturnLikelihoodMark]
    simp only [combReturnRankFirst,dif_pos hp] at hx hf
    split_ifs
    · change 0 < y-F (visitPair (w (r.2 ⟨p,hp⟩)).1).1
      apply sub_pos.2
      have hf' : F (visitPair (w (r.2 ⟨p,hp⟩)).1).1 ≤ 556/1000 := by
        linarith only [hx,hf,he₁]
      exact (hf'.trans_lt (by norm_num : (556:ℝ)/1000 < 4/5)).trans_le hy.1
    · change 0 < 1-y
      exact sub_pos.2 (hy.2.trans_lt (by norm_num))
  have hleft' := abs_le.1 hleft
  have hright' := abs_le.1 hright
  obtain ⟨_,hcmpL,hcmpR⟩ := comb_return_incoming_comparison D w hF
    (by linarith only [hleft'.1]) hfirst hend hr (z := y)
    (by linarith only [hleft'.2,hy.1]) (by linarith only [hright'.1,hy.2]) htestGap hkr
  let q := cutCount r.1.val (F ∘ combReturnRankVisit w r) y
  have hext (J : Finset ℕ) (hJ : ∀ p ∈ J, p < r.1.val) (backward : Bool)
      (hsep : ∀ p ∈ J, if backward then combReturnRankVisit w r p ≤ y-s/8
        else y+s/8 ≤ combReturnRankVisit w r p) :
      (if backward then (1:ℝ) else -1)*∑ p ∈ J, S p ≤ Z J - J.card*(s/16) := by
    have hS : (∑ p ∈ J, S p) =
        ∑ p ∈ J, combReturnScore (combReturnRankMiddle w r p) y (F (combReturnRankFirst w r p)) := by
      apply sum_congr rfl
      intro p hp
      simpa only [S,combReturnRankMark,combReturnRankMiddle,combReturnRankFirst,dif_pos (hJ p hp)]
        using comb_return_likelihood_mark_score F (w (r.2 ⟨p,hJ p hp⟩)) y
    rw [hS]
    exact comb_early_exterior_score hD J ℓ (combReturnRankFirst w r) (combReturnRankVisit w r)
      (combReturnRankMiddle w r) F hF.1.1 backward hy' he₀ he₁ he₂ hB hwidth hsmall herr
      (fun p hp => (hrow (hJ p hp)).2) (fun p hp => (hrow (hJ p hp)).1) hsep
      (fun p hp => hforce _ _ (hrow (hJ p hp)).1)
  have hBufLabel := (comb_early_cell_rank_profiles hD j i w hend hends hr).1
  have hbuffer (p : ℕ) (hp : p ∈ Icc b k) :
      ∑ m ∈ Ico p k, S m ≤ Z (Ico p k) + (D.filler*N/4)*(205*(s/2)+A) := by
    let J := Ico p k
    have hsub : J ⊆ Ico b k := fun m hm => mem_Ico.2
      ⟨(mem_Icc.1 hp).1.trans (mem_Ico.1 hm).1,(mem_Ico.1 hm).2⟩
    have hjr (m : ℕ) (hm : m ∈ J) : m < r.1.val := (mem_Ico.1 hm).2.trans_le hkr
    have hlabel (m : ℕ) (hm : m ∈ J) : ℓ m = 0 := by
      simp only [ℓ,combEarlyRankLabel,dif_pos (hjr m hm),hBufLabel ⟨m,hjr m hm⟩ (hsub hm),
        Option.getD_some]
    have hclose (m : ℕ) (hm : m ∈ J) : |combReturnRankVisit w r m-y| ≤ s/2 := by
      have hmem := ((comb_return_visit_stretch_mem D w hr a u m).1 (hsub hm)).2
      exact hnear _ ⟨hmem.1.le,hmem.2⟩
    obtain ⟨hdisc,hperturb⟩ := comb_return_rank_near_test hD w r J 0 hF.1.1 hy'
      he₀ he₁ he₂ hB herr hjr (fun m hm => hlabel m hm ▸ (hrow (hjr m hm)).2)
      (fun m hm => (hrow (hjr m hm)).1) hclose (hforce 0)
    have hfilters : (∑ i : Fin 3, combReturnRankDiscrepancy D w r
        (J.filter (fun m => ℓ m = i)) i) = combReturnRankDiscrepancy D w r J 0 := by
      rw [sum_eq_single 0]
      · congr 1
        exact filter_eq_self.2 hlabel
      · intro i _ hi
        have hempty : J.filter (fun m => ℓ m = i) = ∅ := by
          apply filter_eq_empty_iff.2
          intro m hm
          simpa only [hlabel m hm] using (Ne.symm hi)
        simp [hempty,combReturnRankDiscrepancy,combReturnDiscrepancy,combReturnCut]
      · simp
    have hcount' : ((Ico b k).card : ℝ) ≤ D.filler*N/4 := by
      rw [comb_return_visit_stretch_card D w hend hr ha hu']
      have hh := hcounts.2.2.2
      simp only [combSampleSlabCount,combReturnSlab,Set.mem_setOf_eq] at hh
      convert hh using 1
      apply congrArg (fun S : Finset (Fin (D.n j)) => (S.card : ℝ))
      ext m
      simp only [mem_filter,mem_univ,true_and]
      rfl
    have hcard := mul_le_mul_of_nonneg_right
      ((show (J.card : ℝ) ≤ (Ico b k).card by exact_mod_cast card_le_card hsub).trans hcount')
      (show 0 ≤ 205*(s/2)+A by positivity)
    change _ ≤ Z J + _
    dsimp only [Z,combEarlyRankNoise]
    rw [hfilters]
    rw [add_assoc (205*(s/2)) (3*B) (80*e₀^2)] at hperturb
    change |(∑ m ∈ J, S m)-combReturnRankOracle w r J| ≤
      J.card*(205*(s/2)+A)+500*D.peakWidth*combReturnRankDiscrepancy D w r J 0 at hperturb
    have hdisc' := mul_le_of_le_one_left hdisc hwidth
    linarith only [le_abs_self ((∑ m ∈ J, S m)-combReturnRankOracle w r J),
      hperturb,hcard,hdisc',le_abs_self (combReturnRankOracle w r J)]
  let cost := (D.filler*N/4)*(205*(s/2)+A)
  have ha₀ : 0 < D.a j := (comb_stage_positive hD j).1
  have hf : 0 ≤ D.filler := hD.2.2.2.2.2.2.2.2.1.le
  have hcost : 0 ≤ cost := by dsimp only [cost,N]; positivity
  have hleftExt (p : ℕ) (_hp : p ≤ b) :
      ∑ m ∈ Ico p b, S m ≤ Z (Ico p b)-(b-p : ℕ)*(s/16) := by
    have hbnd (m : ℕ) (hm : m ∈ Ico p b) : m < r.1.val :=
      (mem_Ico.1 hm).2.trans_le (hbk.trans hkr)
    have hh := hext (Ico p b) hbnd true (fun m hm => by
      have hle := (comb_return_visit_cut_mem D w hr (hbnd m hm) a).1 (mem_Ico.1 hm).2
      simpa only [if_true,hay] using hle)
    simpa only [if_true,one_mul,Nat.card_Ico] using hh
  have hrightExt (p : ℕ) (hp : p ∈ Icc k r.1.val) :
      -(∑ m ∈ Ico k p, S m) ≤ Z (Ico k p)-(p-k : ℕ)*(s/16) := by
    have hbnd (m : ℕ) (hm : m ∈ Ico k p) : m < r.1.val :=
      (mem_Ico.1 hm).2.trans_le (mem_Icc.1 hp).2
    have hh := hext (Ico k p) hbnd false (fun m hm => by
      have hlt : u < combReturnRankVisit w r m := lt_of_not_ge fun h =>
        (not_lt_of_ge (mem_Ico.1 hm).1) ((comb_return_visit_cut_mem D w hr (hbnd m hm) u).2 h)
      simp only [Bool.false_eq_true,if_false]
      have hds : s/8 ≤ 3*s/16 := by
        have hh := mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/8 ≤ 3/16) hs
        convert hh using 1 <;> ring
      exact ((add_le_add_left hds y).trans huy).trans hlt.le)
    simpa only [Bool.false_eq_true,if_false,neg_one_mul,Nat.card_Ico] using hh
  have hsplit := comb_early_prefix_split hbk (q := q) (cutCount_le _ _ _) S Z (s/16)
    cost hcost hcmpL hcmpR hleftExt hbuffer hrightExt
  have ⟨hN,_,hsN,_⟩ := comb_early_cell_scale hD j
  have hNs : N*s ≤ 2*D.lambda*Real.sqrt N := by
    have hx := mul_le_mul_of_nonneg_right hsN (Real.sqrt_nonneg N)
    change s*Real.sqrt N*Real.sqrt N ≤ _ at hx
    rwa [mul_assoc, ← sq,Real.sq_sqrt hN.le,mul_comm s] at hx
  have hf₁ : D.filler/4 ≤ 1 := by
    have := hD.2.2.2.2.2.2.2.2.2.1
    linarith
  have hc : cost ≤ 205*D.filler*D.lambda*Real.sqrt N/4+N*A := by
    dsimp only [cost]
    have h₁ := mul_le_mul_of_nonneg_left hNs (show 0 ≤ 205*D.filler/8 by positivity)
    have h₂ := mul_le_of_le_one_left (mul_nonneg hN.le hA) hf₁
    nlinarith only [h₁,h₂]
  exact hsplit.trans (by linarith only [hc])

#print axioms comb_early_incoming_at_cell

end

end GW.LEANFULLC
