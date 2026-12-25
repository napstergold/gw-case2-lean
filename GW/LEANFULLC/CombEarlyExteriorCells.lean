import GW.LEANFULLC.CombEarlyExteriorAverage
import GW.LEANFULLC.CombEarlyStretchIdentity

/-! Exterior concentration at the actual cell cuts for fixed
conditioning data. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1

noncomputable section

theorem comb_early_exterior_at_cell_cuts {D : CombDesign} (hD : D.allowed) (j : ℕ)
    (w : Sample (D.n j)) (r : CombReturnSlabRank (D.n j))
    (hend : ∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000)
    (hrank : combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
      (fun a => (combReturnObserved (w a)).1) r)
    (hcounts : ∀ i, combEarlyCellCounts D j i w)
    (hu : ∀ a : Fin r.1.val, combReturnRankVisit w r a.val ∈ combCheckpointBand)
    {H B : ℕ} (hH : 0 < H) (hB : 0 < B) {δ : ℝ} (hδ : 0 < δ)
    (hBW : (8:ℝ)*H ≤ (B:ℝ)*((D.n j:ℝ)*D.a j/D.cells j)) :
    let K := D.cells j
    let s := D.spacing j
    let label (a : Fin r.1.val) := combEarlyRankLabel D w r a.val
    let u (a : Fin r.1.val) := combReturnRankVisit w r a.val
    let μ := Measure.pi fun a => combReturnRowKernel D (label a) (u a)
    let b (i : Fin K) := combReturnVisitCut w r (D.center j i-s/2+s/8)
    let k (i : Fin K) := combReturnVisitCut w r (D.center j i-2*D.stripWidth j)
    let V (i : Fin K) := combEarlyExterior D label u (b i) (k i) (LEANSW.cutCount_le ..) r.1.val (s/16)
    μ {z | (K:ℝ)*(2*10^8/s) + δ ≤ ∑ i : Fin K, V i z} ≤
      ENNReal.ofReal ((B:ℝ)*K*(3456000*(H:ℝ))/δ^2) +
        (K:ℝ≥0∞)*8*ENNReal.ofReal (60*Real.exp (-((H:ℝ)*(s/16/4)^2/3600))) := by
  classical
  intro K s label u μ b k V
  let N := (D.n j:ℝ)*D.a j/K
  let bf (i : ℕ) := if hi : i < K then b ⟨i,hi⟩ else 0
  let kf (i : ℕ) := if hi : i < K then k ⟨i,hi⟩ else 0
  have hb i : bf i ≤ r.1.val := by
    by_cases hi : i < K
    · simpa only [bf,dif_pos hi,b] using (LEANSW.cutCount_le ..)
    · simp only [bf,dif_neg hi,Nat.zero_le]
  have horder i (hi : i < K) : bf i ≤ kf i := by
    have hg := (comb_early_cell_cut_window hD j ⟨i,hi⟩).2.2.1
    simpa only [bf,kf,dif_pos hi,b,k] using comb_return_visit_cut_mono w r hg
  have hstep i (hi : i+1 < K) : (kf i:ℝ)+N/4 ≤ bf (i+1) := by
    have hi' : i < K := by omega
    have hp : (⟨i,hi'⟩ : Fin K) < ⟨i+1,hi⟩ := Nat.lt_succ_self _
    have hg := comb_early_rank_separation hD j hp w hend hrank (hcounts ⟨i,hi'⟩)
    simpa only [bf,kf,dif_pos hi,dif_pos hi',b,k] using hg
  have hN : 0 ≤ N := (comb_early_cell_scale hD j).1.le
  have hs : 0 < s := by
    exact div_pos (div_pos (comb_stage_positive hD j).1 (by norm_num))
      (Nat.cast_pos.mpr ((by decide : 0 < 4).trans_le (comb_cells_rounded hD j).1))
  have hv := comb_early_exterior_average hD label u hu bf kf hb horder hN hs hδ hB hH hBW hstep
  convert hv using 2
  ext z
  change ((K:ℝ)*(2*10^8/s) + δ ≤ ∑ i : Fin K, V i z) ↔
    ((K:ℝ)*(2*10^8/s) + δ ≤ ∑ i ∈ range K,
      combEarlyExterior D label u (bf i) (kf i) (hb i) r.1.val (s/16) z)
  have heq : (∑ i : Fin K, V i z) = ∑ i ∈ range K,
      combEarlyExterior D label u (bf i) (kf i) (hb i) r.1.val (s/16) z := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp only [V,bf,kf,dif_pos i.isLt]
  rw [heq]

#print axioms comb_early_exterior_at_cell_cuts

end

end GW.LEANFULLC
