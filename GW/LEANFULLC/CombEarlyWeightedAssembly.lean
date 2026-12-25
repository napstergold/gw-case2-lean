import GW.LEANFULLC.CombEarlyLocalSample
import GW.LEANFULLC.CombEarlyLocalScoreIdentity
import GW.LEANFULLC.CombEarlyAverage

/-! Combine the conditional local score and the incoming exterior
bound with the two likelihood comparisons. -/

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A
open private rankedVisit combEarlyExteriorSum exteriorGood exteriorThreshold
  from GW.LEANFULLC.CombEarlyExteriorSample

noncomputable section

def combEarlyWeightedRankScore (D : CombDesign) (j : ℕ) (w : Sample (D.n j))
    (r : CombReturnSlabRank (D.n j)) (F : ℝ → ℝ) (i : Fin (D.cells j)) : ℝ :=
  let c := combReturnVisitCut w r
  let y := F ∘ combReturnRankVisit w r
  ∑ p ∈ Finset.Ico (c (D.center j i-2*D.stripWidth j)) (c (D.center j i-D.stripWidth j)),
    (1-y p)*(combReturnRankMark w r F p).score (y p)

private theorem comb_early_exterior_on_rank_eq (D : CombDesign) (j : ℕ) (w : Sample (D.n j))
    (r : CombReturnSlabRank (D.n j)) :
    let u (a : Fin r.1.val) := combReturnRankVisit w r a.val
    let label (a : Fin r.1.val) := combEarlyRankLabel D w r a.val
    let z (a : Fin r.1.val) := (combReturnObserved (w (r.2 a))).2
    let V (i : Fin (D.cells j)) :=
      let b := combReturnVisitCut w r (combEarlyCellCuts D j i 0)
      let k := combReturnVisitCut w r (combEarlyCellCuts D j i 1)
      combEarlyExterior D label u b k (LEANSW.cutCount_le ..) r.1.val (D.spacing j/16) z
    combEarlyExteriorOnRank D j w r = ∑ i, V i := by
  intro u label z V
  have he : rankedVisit u = combReturnRankVisit w r := by
    funext k
    by_cases hk : k < r.1.val
    · simp only [u,rankedVisit,dif_pos hk]
    · simp only [u,rankedVisit,combReturnRankVisit,dif_neg hk]
  simp only [combEarlyExteriorOnRank,combEarlyExteriorSum]
  apply sum_congr rfl
  intro i _
  change combEarlyExterior D label u (LEANSW.cutCount _ (rankedVisit u) _)
    (LEANSW.cutCount _ (rankedVisit u) _) _ _ _ z = V i
  exact congrArg (fun q : ℕ → ℝ =>
    combEarlyExterior D label u
      (LEANSW.cutCount _ q (combEarlyCellCuts D j i 0))
      (LEANSW.cutCount _ q (combEarlyCellCuts D j i 1))
      (LEANSW.cutCount_le ..) r.1.val (D.spacing j/16) z) he

set_option maxHeartbeats 1200000 in
theorem comb_early_weighted_rank_average {D : CombDesign} (hD : D.allowed) (j : ℕ)
    (w : Sample (D.n j)) (r : CombReturnSlabRank (D.n j)) {F : ℝ → ℝ} (hF : F ∈ fits w)
    (hcoarse : ∀ x ∈ Set.Icc (1/10 : ℝ) (9/10), |F x-x| ≤ coarseRadius (D.n j))
    (he : coarseRadius (D.n j) ≤ 1/1000)
    (hfirst : ∀ a, (visitPair (w a).1).1 < 78/100)
    (hend : ∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000)
    (hends : ∀ i a, (visitPair (w a).1).2 ≠ D.center j i-2*D.stripWidth j ∧
      (visitPair (w a).1).2 ≠ D.center j i+D.stripWidth j)
    (hr : combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
      (fun a => (combReturnObserved (w a)).1) r)
    (hcounts : ∀ i, combEarlyCellCounts D j i w)
    {B : ℝ} (hpot : ∀ i, combEarlyOutgoingBound D j i w r F B ∧ combEarlyIncomingBound D j i w r F B)
    (hLocal : combEarlyLocalThreshold D j ≤ combEarlyLocalOnRank D j w r)
    (hExterior : combEarlyExteriorOnRank D j w r ≤ exteriorThreshold D j)
    (hErr : Real.sqrt ((D.n j:ℝ)*D.a j/D.cells j)*(3*B+80*coarseRadius (D.n j)^2) ≤
      (1/1000:ℝ)/256) :
    (1/1000:ℝ)/32*(D.cells j)*Real.sqrt ((D.n j:ℝ)*D.a j/D.cells j) ≤
      ∑ i, combEarlyWeightedRankScore D j w r F i := by
  classical
  let n := D.n j
  let K := D.cells j
  let N := (n:ℝ)*D.a j/K
  let s := D.spacing j
  let d := D.stripWidth j
  let A := 3*B+80*coarseRadius n^2
  let E := Real.sqrt N
  let C := (13/100:ℝ)*(410*D.theta*D.lambda*E+2*N*A)+205*D.filler*D.lambda*E/4+N*A
  let u (a : Fin r.1.val) := combReturnRankVisit w r a.val
  let label (a : Fin r.1.val) := combEarlyRankLabel D w r a.val
  let z (a : Fin r.1.val) := (combReturnObserved (w (r.2 a))).2
  let Z i := combEarlyLocalSignedScore D label u (combEarlyRowsOfCuts (combEarlyCellRanks D j i u)) z
  let V (i : Fin K) :=
    let b := combReturnVisitCut w r (combEarlyCellCuts D j i 0)
    let k := combReturnVisitCut w r (combEarlyCellCuts D j i 1)
    combEarlyExterior D label u b k (LEANSW.cutCount_le ..) r.1.val (s/16) z
  have hu (a : Fin r.1.val) : u a ∈ combCheckpointBand := by
    have ha := (hr.1 ▸ Set.mem_range_self a : r.2 a ∈ combReturnSlabRows false 0
      (fun i => combReturnLabel D (w i)) (fun i => (combReturnObserved (w i)).1))
    simpa only [u,combReturnRankVisit,dif_pos a.isLt] using ha.2.1
  have hz (a : Fin r.1.val) :
      z a = (combReturnRankFirst w r a.val,combReturnRankMiddle w r a.val) := by
    simp only [z,combReturnObserved,combReturnRankFirst,combReturnRankMiddle,dif_pos a.isLt]
  have hcell (i : Fin K) : Z i-V i-C ≤ combEarlyWeightedRankScore D j w r F i := by
    let c := combReturnVisitCut w r
    let t := D.center j i
    have hV := comb_early_exterior_eq_rank hD w r hu
      (LEANSW.cutCount_le r.1.val (combReturnRankVisit w r) (t-s/2+s/8))
      (LEANSW.cutCount_le r.1.val (combReturnRankVisit w r) (t-2*d)) (s/16)
    have hzEq : z = fun a => (combReturnRankFirst w r a.val,combReturnRankMiddle w r a.val) :=
      funext hz
    rw [← hzEq] at hV
    have hV' : V i = _ := hV
    have hl := comb_early_local_score_le_rank_score hD j i w r hend (hends i) hr hu
    dsimp only at hl
    simp only [comb_early_cell_ranks_realized] at hl
    change Z i ≤ _ at hl
    have hw := comb_early_cell_weighted_score hD j i w hF hcoarse he hfirst hend hr (hcounts i)
    change _ ≤ combEarlyWeightedRankScore D j w r F i at hw
    obtain ⟨ho,hi⟩ := hpot i
    rw [combEarlyOutgoingBound] at ho
    rw [combEarlyIncomingBound] at hi
    dsimp only [C,A,N,n,K,s,d,t,c,E] at hV' hl hw ho hi ⊢
    have ht₀ : combEarlyCellCuts D j i 0 = D.center j i-D.spacing j/2+D.spacing j/8 := rfl
    have ht₁ : combEarlyCellCuts D j i 1 = D.center j i-2*D.stripWidth j := rfl
    have ht₂ : combEarlyCellCuts D j i 2 = D.center j i-D.stripWidth j := rfl
    have ht₃ : combEarlyCellCuts D j i 3 = D.center j i+D.stripWidth j := rfl
    have ht₄ : combEarlyCellCuts D j i 4 = D.center j i+2*D.stripWidth j := rfl
    simp only [ht₀,ht₁,ht₂,ht₃,ht₄,Function.comp_apply,combReturnVisitCut] at hl hw ho hi hV'
    linarith only [hl,hw,ho,hi,hV']
  have hsum := sum_le_sum (s := univ) fun i _ => hcell i
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul] at hsum
  have hL : (1/1000:ℝ)/12*K*E ≤ ∑ i, Z i := hLocal
  have hV : (∑ i, V i) ≤ (1/1000:ℝ)/128*K*E :=
    (comb_early_exterior_on_rank_eq D j w r).symm.trans_le hExterior
  have hN : 0 < N := (comb_early_cell_scale hD j).1
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hK : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  have hNE : N*A ≤ ((1/1000:ℝ)/256)*E := by
    have h := mul_le_mul_of_nonneg_right hErr hE
    change (E*A)*E ≤ _ at h
    rwa [mul_right_comm, ← pow_two, Real.sq_sqrt hN.le] at h
  have hθ := mul_le_mul_of_nonneg_right hD.2.2.2.2.1 hE
  have hLam : 205*D.filler*D.lambda/4 ≤ (1/1000:ℝ)/128 := by
    have h := hD.2.2.2.2.2.2.2.2.2.2.1
    linarith only [h, mul_nonneg (by norm_num : (0:ℝ) ≤ 1028) (Real.sqrt_nonneg D.filler)]
  have hLamE := mul_le_mul_of_nonneg_right hLam hE
  have hC : C ≤ (1/1000:ℝ)/25*E := by
    dsimp only [C]
    linarith only [hNE,hθ,hLamE,hE]
  have hCK := mul_le_mul_of_nonneg_left hC hK
  change (1/1000:ℝ)/32*K*E ≤ _
  calc
    _ ≤ (1/1000:ℝ)/12*K*E-(1/1000:ℝ)/128*K*E-K*((1/1000:ℝ)/25*E) := by
      linarith only [mul_nonneg hK hE]
    _ ≤ _ := (sub_le_sub (sub_le_sub hL hV) hCK).trans hsum

#print axioms comb_early_weighted_rank_average

end

end GW.LEANFULLC
