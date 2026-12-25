import GW.LEANFULLC.CombReturnSlabLikelihood

/-! The switch on the full increasing retained order, with the positive
test gaps supplied by the first-visit peak and error bounds. -/

open MeasureTheory Set Function

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open LEANSW (Mark cutCount prefixScore)

noncomputable section

def combReturnRankVisit {n : ℕ} (w : Sample n) (r : CombReturnSlabRank n) (j : ℕ) : ℝ :=
  if hj : j < r.1.val then (visitPair (w (r.2 ⟨j, hj⟩)).1).2 else 0

def combReturnRankMark {n : ℕ} (w : Sample n) (r : CombReturnSlabRank n)
    (F : ℝ → ℝ) (j : ℕ) : Mark :=
  if hj : j < r.1.val then combReturnLikelihoodMark F (w (r.2 ⟨j, hj⟩)) else .rightTail

theorem comb_return_likelihood_mark_score (F : ℝ → ℝ) (o : Observation) (y : ℝ) :
    (combReturnLikelihoodMark F o).score y =
      combReturnScore (combReturnObserved o).2.2 y (F (visitPair o.1).1) := by
  by_cases hm : o.2 = 1 <;>
    simp [combReturnLikelihoodMark, combReturnObserved, combReturnScore, hm, Mark.score,
      Mark.sign, Mark.gap, neg_div]

theorem comb_return_retained_peak_ae {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (n : ℕ) :
    ∀ᵐ w ∂sampleLaw μ id n, ∀ (j : Fin n) (i : Fin 3),
      combReturnLabel D (w j) = some i → (visitPair (w j).1).1 ∈ combPeakInterval D i := by
  filter_upwards [comb_sample_checkpoint_non_left_peak h μ hμ n] with w hw j i hj
  have he := (comb_return_label_some h (w j) i).1 hj
  exact hw j i he.1 he.2

theorem comb_return_full_rank_test_cut {D : CombDesign} (h : D.allowed) {n : ℕ}
    {w : Sample n} {F : ℝ → ℝ} (hF : F ∈ fits w)
    (hfirst : ∀ j, (visitPair (w j).1).1 < 78/100)
    (hdist : Injective (fun j => (visitPair (w j).1).2))
    (hend : ∀ j, (visitPair (w j).1).2 ≠ 78/100 ∧ (visitPair (w j).1).2 ≠ 869/1000)
    (hpeak : ∀ (j : Fin n) (i : Fin 3),
      combReturnLabel D (w j) = some i → (visitPair (w j).1).1 ∈ combPeakInterval D i)
    (herr : ∀ i z, z ∈ combPeakInterval D i → |F z-z| ≤ 1/1000)
    {r : CombReturnSlabRank n}
    (hr : combReturnSlabOrder false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r)
    {y : ℝ} (hy : y ∈ Icc (79/100 : ℝ) (87/100))
    (hlo : F (78/100) ≤ y) (hhi : y < F (869/1000)) :
    let c := cutCount r.1.val (F ∘ combReturnRankVisit w r) y
    let P := prefixScore (fun j => (combReturnRankMark w r F j).score y)
    (∀ k ≤ r.1.val, P c ≤ P k) ∧ ∀ k ≤ r.1.val, c < k → P c < P k := by
  have ht : StrictMonoOn (combReturnRankVisit w r) (Iio r.1.val) := by
    intro i hi j hj hij
    change i < r.1.val at hi
    change j < r.1.val at hj
    have hh := hr.2 (show (⟨i, hi⟩ : Fin r.1.val) < ⟨j, hj⟩ from hij)
    simpa only [combReturnRankVisit, dif_pos hi, dif_pos hj] using hh
  have hw (j : Fin r.1.val) : (visitPair (w (r.2 j)).1).2 ∈ combReturnWindow ∧
      (w (r.2 j)).2 ≠ 0 := by
    have hrows := comb_return_likelihood_rows D w hend
    change r.2 j ∈ {j | (visitPair (w j).1).2 ∈ combReturnWindow ∧ (w j).2 ≠ 0}
    rw [← hrows, ← hr.1]
    exact mem_range_self j
  have hpos (j : ℕ) (hj : j < r.1.val) : 0 < (combReturnRankMark w r F j).gap y := by
    let p := w (r.2 ⟨j, hj⟩)
    have hmem := hw ⟨j, hj⟩
    have hs : combReturnLabel D p ≠ none := by
      intro hnone
      exact (comb_return_label_none D p).1 hnone ⟨⟨hmem.1.1.le, hmem.1.2.le⟩, hmem.2⟩
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hs
    have hp := hpeak (r.2 ⟨j, hj⟩) i hi
    have hz := (comb_peak_interval_range h i hp).2
    have hf := (abs_le.1 (herr i _ hp)).2
    rw [combReturnRankMark, dif_pos hj]
    change 0 < (combReturnLikelihoodMark F p).gap y
    unfold combReturnLikelihoodMark
    split_ifs
    · change 0 < y - F (visitPair p.1).1
      linarith only [hy.1, hz, hf]
    · change 0 < 1-y
      linarith only [hy.2]
  apply comb_return_fit_test_cut hF (by norm_num) (by norm_num [mem_Ioo])
    (by norm_num [mem_Ioo]) ht ?_ hlo hhi ?_ ?_ hpos
  · intro j hj
    simpa only [combReturnRankVisit, dif_pos hj] using (hw ⟨j,hj⟩).1
  · intro o ho
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho
    exact (comb_return_checkpoint_localize F (w j) (hfirst j)).1
  · have hen := comb_return_likelihood_order D w F hfirst hdist hend hr
    simpa only [combReturnRankVisit, combReturnRankMark, dif_pos, Fin.isLt] using hen

#print axioms comb_return_likelihood_mark_score
#print axioms comb_return_retained_peak_ae
#print axioms comb_return_full_rank_test_cut

end

end GW.LEANFULLC
