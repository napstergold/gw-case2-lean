import GW.LEANFULLB.FixedTruthAgreement
import GW.GWB1A.LikelihoodLattice

/-! Comparing ordinary likelihoods on the combined grid after replacements. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace GW.LEANFULLB

open LEANMIX (Cell cellMass reducedLikelihood)
open private cellMass_eq_of_agree from GW.LEANFULLB.Interpolation
open private maximizingCDFs_mass_pos from GW.LEANFULLB.FixedTruthAgreement

private theorem cdf_restriction {F : ℝ → ℝ} (hF : IsCDF F) :
    Monotone F ∧ ∀ x, F x ∈ Icc 0 1 := by
  obtain ⟨ν, _, rfl⟩ := hF
  exact ⟨monotone_cdf ν, fun x => ⟨cdf_nonneg ν x, cdf_le_one ν x⟩⟩

private theorem cellMass_nonneg_of_order {F : ℝ → ℝ} (hF : IsCDF F) {c : Cell}
    (hc : 0 < cellMass id c) : 0 ≤ cellMass F c := by
  obtain ⟨hm, hr⟩ := cdf_restriction hF
  rcases c with x | ⟨t,u⟩ | x
  · exact (hr x).1
  · exact sub_nonneg.mpr (hm (sub_pos.mp hc).le)
  · exact sub_nonneg.mpr (hr x).2

private theorem common_cell_product_le (f g : ℝ → ℝ) (c : Cell) :
    cellMass f c * cellMass g c ≤ cellMass (fun x => min (f x) (g x)) c *
      cellMass (fun x => max (f x) (g x)) c := by
  rcases c with x | ⟨t,u⟩ | x
  · rcases le_total (f x) (g x) with h | h
    · simp [cellMass, min_eq_left h, max_eq_right h]
    · simp [cellMass, min_eq_right h, max_eq_left h, mul_comm]
  · have h := GW.GWB1A.sorted_gap_product (f t) (f u) (g t) (g u)
    change (f u - f t) * (g u - g t) ≤ (min (f u) (g u) - min (f t) (g t)) *
      (max (f u) (g u) - max (f t) (g t))
    rw [mul_comm (min (f u) (g u) - min (f t) (g t)), h]
    exact le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (le_max_right _ _)) |>.trans
      (le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
  · rcases le_total (f x) (g x) with h | h
    · simp [cellMass, min_eq_left h, max_eq_right h]
    · simp [cellMass, min_eq_right h, max_eq_left h, mul_comm]

/-- The meet maximizes the original likelihood and the join maximizes the
modified likelihood, on any finite grid containing both sets of endpoints. -/
theorem maximizingCDFs_meet_join_of_replacements {n : ℕ} {row row' : Rows Cell n}
    {grid : Finset ℝ} (hgrid : (grid : Set ℝ) ⊆ Ioo 0 1)
    (hend : ∀ i, (cellEndpoints (row i) : Set ℝ) ⊆ grid)
    (hend' : ∀ i, (cellEndpoints (row' i) : Set ℝ) ⊆ grid)
    (htruth : ∀ i, 0 < cellMass id (row i)) (htruth' : ∀ i, 0 < cellMass id (row' i))
    (hchange : ∀ i, row i = row' i ∨ ∃ u v, row i = .inr (.inr u) ∧ row' i = .inl v)
    {f g : ℝ → ℝ} (hf : f ∈ maximizingCDFs row) (hg : g ∈ maximizingCDFs row') :
    ∃ F ∈ maximizingCDFs row, ∃ G ∈ maximizingCDFs row',
      EqOn F (fun x => min (f x) (g x)) grid ∧ EqOn G (fun x => max (f x) (g x)) grid := by
  obtain ⟨hfm, hfr⟩ := cdf_restriction hf.1
  obtain ⟨hgm, hgr⟩ := cdf_restriction hg.1
  let fmin (x : ℝ) := min (f x) (g x)
  let fmax (x : ℝ) := max (f x) (g x)
  have hmMin : Monotone fmin := fun _ _ h => min_le_min (hfm h) (hgm h)
  have hmMax : Monotone fmax := fun _ _ h => max_le_max (hfm h) (hgm h)
  obtain ⟨F, hF, hFfit⟩ := exists_cdf_eqOn_finset zero_lt_one grid hgrid (hmMin.monotoneOn _)
    (F := fmin) (fun x _ => ⟨le_min (hfr x).1 (hgr x).1, (min_le_left _ _).trans (hfr x).2⟩)
  obtain ⟨G, hG, hGfit⟩ := exists_cdf_eqOn_finset zero_lt_one grid hgrid (hmMax.monotoneOn _)
    (F := fmax) (fun x _ => ⟨(hfr x).1.trans (le_max_left _ _), max_le (hfr x).2 (hgr x).2⟩)
  have hp := maximizingCDFs_mass_pos hf htruth (fun i => (hend i).trans hgrid)
  have hq := maximizingCDFs_mass_pos hg htruth' (fun i => (hend' i).trans hgrid)
  have hpair (i : Fin n) : cellMass f (row i) * cellMass g (row' i) ≤
      cellMass F (row i) * cellMass G (row' i) := by
    rw [cellMass_eq_of_agree _ (fun _ ht => hFfit (hend i ht)),
      cellMass_eq_of_agree _ (fun _ ht => hGfit (hend' i ht))]
    rcases hchange i with h | ⟨u, v, hu, hv⟩
    · rw [← h]
      exact common_cell_product_le f g (row i)
    · rw [hu, hv]
      change (1 - f u) * g v ≤ (1 - min (f u) (g u)) * max (f v) (g v)
      exact mul_le_mul (sub_le_sub_left (min_le_left _ _) _) (le_max_right _ _)
        (hgr v).1 (sub_nonneg.mpr ((min_le_left _ _).trans (hfr u).2))
  have hprod : reducedLikelihood row f * reducedLikelihood row' g ≤
      reducedLikelihood row F * reducedLikelihood row' G := by
    unfold reducedLikelihood
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => mul_nonneg (hp i).le (hq i).le) (fun i _ => hpair i)
  have hpF : 0 ≤ reducedLikelihood row F :=
    Finset.prod_nonneg fun i _ => cellMass_nonneg_of_order hF (htruth i)
  have hpG : 0 ≤ reducedLikelihood row' G :=
    Finset.prod_nonneg fun i _ => cellMass_nonneg_of_order hG (htruth' i)
  have hposf : 0 < reducedLikelihood row f := Finset.prod_pos fun i _ => hp i
  have hposg : 0 < reducedLikelihood row' g := Finset.prod_pos fun i _ => hq i
  have hFmax := le_of_mul_le_mul_right (hprod.trans (mul_le_mul_of_nonneg_left (hg.2 G hG) hpF)) hposg
  have hGmax := le_of_mul_le_mul_left (hprod.trans (mul_le_mul_of_nonneg_right (hf.2 F hF) hpG)) hposf
  exact ⟨F, ⟨hF, fun H hH => (hf.2 H hH).trans hFmax⟩,
    G, ⟨hG, fun H hH => (hg.2 H hH).trans hGmax⟩, hFfit, hGfit⟩

/-- The least original fit on the combined grid lies below every modified
fit on that grid. No leastness premise is needed for the modified fit. -/
theorem least_grid_fit_le_of_replacements {n : ℕ} {row row' : Rows Cell n}
    {grid : Finset ℝ} (hgrid : (grid : Set ℝ) ⊆ Ioo 0 1)
    (hend : ∀ i, (cellEndpoints (row i) : Set ℝ) ⊆ grid)
    (hend' : ∀ i, (cellEndpoints (row' i) : Set ℝ) ⊆ grid)
    (htruth : ∀ i, 0 < cellMass id (row i)) (htruth' : ∀ i, 0 < cellMass id (row' i))
    (hchange : ∀ i, row i = row' i ∨ ∃ u v, row i = .inr (.inr u) ∧ row' i = .inl v)
    {f g : ℝ → ℝ} (hf : f ∈ maximizingCDFs row) (hg : g ∈ maximizingCDFs row')
    (hleast : ∀ F ∈ maximizingCDFs row, ∀ x ∈ grid, f x ≤ F x) :
    ∀ x ∈ grid, f x ≤ g x := by
  obtain ⟨F, hF, _, _, hFfit, _⟩ :=
    maximizingCDFs_meet_join_of_replacements hgrid hend hend' htruth htruth' hchange hf hg
  intro x hx
  exact (hleast F hF x hx).trans ((hFfit hx).trans_le (min_le_right _ _))

#print axioms maximizingCDFs_meet_join_of_replacements
#print axioms least_grid_fit_le_of_replacements

end GW.LEANFULLB
