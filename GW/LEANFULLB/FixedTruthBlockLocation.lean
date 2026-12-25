import GW.LEANFULLB.FixedTruthSelection

/-! The two cuts for the score comparison in S15.5. -/

open Set

namespace GW.LEANFULLB

open LEANMIX (Cell cellMass)
open private leastPrefix leastPrefix_le leastPrefix_congr from GW.LEANFULLB.FixedTruthSelection
open private leastOccupiedValue_isCDF from GW.LEANFULLB.FixedTruthSelection
open private cdf_restriction from GW.LEANFULLB.FixedTruthOrder

/-- For a cutoff below 1, the step fit at the last grid point below the
cutoff equals the step fit at the cutoff. The grid may contain labels
from another sample. -/
theorem leastOccupiedValue_eq_of_last_grid {n : ℕ} (row : Rows Cell n) {grid : Finset ℝ}
    (hsub : labelledGrid row ⊆ grid) {x t : ℝ} (hxt : x ≤ t) (ht : t < 1)
    (hlast : ∀ z ∈ grid, z ≤ t → z ≤ x) :
    leastOccupiedValue row x = leastOccupiedValue row t := by
  rw [leastOccupiedValue, leastOccupiedValue, if_neg (not_le.mpr (hxt.trans_lt ht)),
    if_neg (not_le.mpr ht)]
  exact leastPrefix_congr fun i =>
    ⟨fun hi => hi.trans hxt, hlast _ (hsub (mem_labelledGrid.mpr ⟨i, rfl⟩))⟩

private theorem exists_last_grid_of_fit_pos {n : ℕ} {row : Rows Cell n} {t : ℝ}
    (ht : t < 1) (hpos : 0 < leastOccupiedValue row t) :
    ∃ x ∈ labelledGrid row, x ≤ t ∧ leastOccupiedValue row x = leastOccupiedValue row t := by
  classical
  let A := (labelledGrid row).filter (· ≤ t)
  have hA : A.Nonempty := by
    by_contra! h
    apply not_lt_of_ge _ hpos
    rw [leastOccupiedValue, if_neg (not_le.mpr ht)]
    exact leastPrefix_le _ le_rfl fun i hi =>
      (h ⟨_, Finset.mem_filter.mpr ⟨mem_labelledGrid.mpr ⟨i, rfl⟩, hi⟩⟩).elim
  have hx := Finset.mem_filter.mp (Finset.max'_mem A hA)
  exact ⟨_, hx.1, hx.2, leastOccupiedValue_eq_of_last_grid row (fun _ hz => hz) hx.2 ht
    (fun z hz hzt => Finset.le_max' A z (Finset.mem_filter.mpr ⟨hz, hzt⟩))⟩

/-- A nearby occupied coordinate on the left transfers the grid error
bound to the evaluation at the target. -/
theorem fixed_truth_lower_step_target_bound {n : ℕ} {row : Rows Cell n}
    {y e δ : ℝ} (hy : y < 1)
    (herror : ∀ t ∈ labelledGrid row, t ∈ Icc (y-e) y → |leastOccupiedValue row t-t| ≤ δ)
    (hanchor : ∃ t ∈ labelledGrid row, t ∈ Icc (y-e) y) :
    y-e-δ ≤ leastOccupiedValue row y ∧ leastOccupiedValue row y ≤ y+δ := by
  classical
  obtain ⟨z, hz, hzy⟩ := hanchor
  let A := (labelledGrid row).filter (· ≤ y)
  have hA : A.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, hzy.2⟩⟩
  let x := A.max' hA
  have hx := Finset.mem_filter.mp (Finset.max'_mem A hA)
  have hzx : z ≤ x := Finset.le_max' A z (Finset.mem_filter.mpr ⟨hz, hzy.2⟩)
  have heq : leastOccupiedValue row x = leastOccupiedValue row y :=
    leastOccupiedValue_eq_of_last_grid row (fun _ ht => ht) hx.2 hy
      (fun t ht hty => Finset.le_max' A t (Finset.mem_filter.mpr ⟨ht, hty⟩))
  obtain ⟨hl, hu⟩ := abs_le.mp (herror x hx.1 ⟨hzy.1.trans hzx, hx.2⟩)
  have hleft : y-e ≤ x := hzy.1.trans hzx
  rw [← heq]
  exact ⟨by linarith only [hleft, hl], by linarith only [hx.2, hu]⟩

/-- A nearby left anchor for each step fit locates its target level. The
outer anchors then locate the two cuts, and the original fit's no-jump
interval moves the left cut at least `s` away from the target. -/
theorem fixed_truth_locate_block {n : ℕ} {row row' : Rows Cell n}
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1)
    (hgrid' : (labelledGrid row' : Set ℝ) ⊆ Ioo 0 1)
    {y δ e s : ℝ} (hδ : 0 < δ) (he : 0 < e) (hscale : 2*e < δ) (hs : 0 < s)
    (hy : Icc (y-3*δ) (y+3*δ) ⊆ Ioo 0 1)
    (herror : ∀ t ∈ labelledGrid row, t ∈ Icc (y-3*δ) (y+3*δ) →
      |leastOccupiedValue row t-t| ≤ δ)
    (herror' : ∀ t ∈ labelledGrid row', t ∈ Icc (y-3*δ) (y+3*δ) →
      |leastOccupiedValue row' t-t| ≤ δ)
    (hcenter : ∃ t ∈ labelledGrid row, t ∈ Icc (y-e) y)
    (hcenter' : ∃ t ∈ labelledGrid row', t ∈ Icc (y-e) y)
    (hleft : ∃ t ∈ labelledGrid row, t ∈ Icc (y-3*δ) (y-3*δ+e))
    (hright : ∃ t ∈ labelledGrid row', t ∈ Icc (y+3*δ-e) (y+3*δ))
    (hjump : ∀ t ∈ Ioc (y-s) y, ¬ leastOccupiedJump row t) :
    let grid := labelledGrid row ∪ labelledGrid row'
    let f := leastOccupiedValue row
    let g := leastOccupiedValue row'
    ∃ x ∈ grid, x ≤ y ∧ (∀ t ∈ grid, t ≤ y → t ≤ x) ∧ f x = f y ∧ g x = g y ∧
      ∃ a ∈ grid, ∃ b ∈ grid,
        a ∈ Icc (y-3*δ) (y-s) ∧ b ∈ Ioc y (y+3*δ) ∧
        (∃ t ∈ grid, t < a) ∧
        f a = f x ∧ 0 < f a ∧ g x < g b ∧
        (∀ t ∈ grid, t < a → f t < f a) ∧
        (∀ t ∈ grid, t < b → g t ≤ g x) := by
  classical
  dsimp only
  let grid := labelledGrid row ∪ labelledGrid row'
  let f := leastOccupiedValue row
  let g := leastOccupiedValue row'
  have hsub : labelledGrid row ⊆ grid := Finset.subset_union_left
  have hsub' : labelledGrid row' ⊆ grid := Finset.subset_union_right
  have hy' := hy (show y ∈ Icc (y-3*δ) (y+3*δ) from ⟨by linarith, by linarith⟩)
  have hy₀ := (hy (show y-3*δ ∈ Icc (y-3*δ) (y+3*δ) from ⟨le_rfl, by linarith⟩)).1
  have hcenterSub : Icc (y-e) y ⊆ Icc (y-3*δ) (y+3*δ) := by
    intro t ht
    exact ⟨by linarith only [ht.1, hscale, he], by linarith only [ht.2, hδ]⟩
  obtain ⟨hflo, _⟩ := fixed_truth_lower_step_target_bound hy'.2
    (fun t ht ht' => herror t ht (hcenterSub ht')) hcenter
  obtain ⟨_, hghi⟩ := fixed_truth_lower_step_target_bound hy'.2
    (fun t ht ht' => herror' t ht (hcenterSub ht')) hcenter'
  obtain ⟨hmf, _⟩ := cdf_restriction (leastOccupiedValue_isCDF hgrid)
  obtain ⟨hmg, _⟩ := cdf_restriction (leastOccupiedValue_isCDF hgrid')
  obtain ⟨z, hz, hzy⟩ := hcenter
  let A := grid.filter (· ≤ y)
  have hA : A.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hsub hz, hzy.2⟩⟩
  let x := A.max' hA
  have hx := Finset.mem_filter.mp (Finset.max'_mem A hA)
  have hlast (t : ℝ) (ht : t ∈ grid) (hty : t ≤ y) : t ≤ x :=
    Finset.le_max' A t (Finset.mem_filter.mpr ⟨ht, hty⟩)
  have hfx : f x = f y := leastOccupiedValue_eq_of_last_grid row hsub hx.2 hy'.2 hlast
  have hgx : g x = g y := leastOccupiedValue_eq_of_last_grid row' hsub' hx.2 hy'.2 hlast
  refine ⟨x, hx.1, hx.2, hlast, hfx, hgx, ?_⟩
  have hback : f (y-s) = f y := leastOccupiedValue_eq_of_noJump (by linarith) hy'.2 hjump
  have hpos : 0 < f (y-s) := by
    rw [hback]
    linarith only [hy₀, hflo, hscale, he]
  obtain ⟨u, hu, hus, hfu⟩ := exists_last_grid_of_fit_pos (by linarith only [hy'.2, hs]) hpos
  let left := grid.filter (fun t => f x ≤ f t)
  let right := grid.filter (fun t => g x < g t)
  have hleft_n : left.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx.1, le_rfl⟩⟩
  obtain ⟨l, hl, hly⟩ := hleft
  obtain ⟨r, hr, hry⟩ := hright
  have hfl : f l < f x := by
    rw [hfx]
    have h := (abs_le.mp (herror l hl ⟨hly.1, by linarith only [hly.2, hscale, he]⟩)).2
    linarith only [h, hly.2, hflo, hscale]
  have hgr : g x < g r := by
    rw [hgx]
    have h := (abs_le.mp (herror' r hr ⟨by linarith only [hry.1, hscale, he], hry.2⟩)).1
    linarith only [h, hry.1, hghi, hscale, he]
  have hright_n : right.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hsub' hr, hgr⟩⟩
  let a := left.min' hleft_n
  let b := right.min' hright_n
  have ha := Finset.mem_filter.mp (Finset.min'_mem left hleft_n)
  have hb := Finset.mem_filter.mp (Finset.min'_mem right hright_n)
  have hax : a ≤ x := Finset.min'_le left x (Finset.mem_filter.mpr ⟨hx.1, le_rfl⟩)
  have hfa : f a = f x := le_antisymm (hmf hax) ha.2
  have hla : l < a :=
    lt_of_not_ge fun h => (not_le_of_gt hfl) (ha.2.trans (hmf h))
  have has : a ≤ y-s := by
    have hux : f x = f u := hfx.trans (hfu.trans hback).symm
    exact (Finset.min'_le left u (Finset.mem_filter.mpr ⟨hsub hu, hux.le⟩)).trans hus
  have hyb : y < b :=
    lt_of_not_ge fun h => (not_le_of_gt hb.2) (hmg (hlast b hb.1 h))
  have hbr : b ≤ r := Finset.min'_le right r (Finset.mem_filter.mpr ⟨hsub' hr, hgr⟩)
  refine ⟨a, ha.1, b, hb.1, ⟨hly.1.trans hla.le, has⟩, ⟨hyb, hbr.trans hry.2⟩,
    ⟨l, hsub hl, hla⟩, hfa, ?_, hb.2, ?_, ?_⟩
  · change 0 < f a
    rw [hfa, hfx, ← hback]
    exact hpos
  · intro t ht hta
    change f t < f a
    rw [hfa]
    exact lt_of_not_ge fun h => (not_le_of_gt hta) (Finset.min'_le left t (Finset.mem_filter.mpr ⟨ht, h⟩))
  · intro t ht htb
    exact le_of_not_gt fun h => (not_le_of_gt htb) (Finset.min'_le right t (Finset.mem_filter.mpr ⟨ht, h⟩))

private theorem leastOccupiedValue_le_of_grid {n : ℕ} {row : Rows Cell n} {G : ℝ → ℝ}
    (hmono : Monotone G) (hnonneg : ∀ t, 0 ≤ G t)
    (hgrid : ∀ t ∈ labelledGrid row, leastOccupiedValue row t ≤ G t) {t : ℝ} (ht : t < 1) :
    leastOccupiedValue row t ≤ G t := by
  by_cases hpos : 0 < leastOccupiedValue row t
  · obtain ⟨x, hx, hxt, heq⟩ := exists_last_grid_of_fit_pos ht hpos
    exact heq.ge.trans ((hgrid x hx).trans (hmono hxt))
  · exact (le_of_not_gt hpos).trans (hnonneg t)

/-- The order of the two least fits holds on the entire line. Leastness
on the combined grid follows from leastness on the occupied grid and
the lower step extension. -/
theorem fixed_truth_replacement_step_order {n : ℕ} {row row' : Rows Cell n}
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1)
    (hgrid' : (labelledGrid row' : Set ℝ) ⊆ Ioo 0 1)
    (htruth : ∀ i, 0 < cellMass id (row i)) (htruth' : ∀ i, 0 < cellMass id (row' i))
    (hchange : ∀ i, row i = row' i ∨ ∃ u v, row i = .inr (.inr u) ∧ row' i = .inl v) :
    leastOccupiedValue row ≤ leastOccupiedValue row' := by
  classical
  let grid := labelledGrid row ∪ labelledGrid row'
  have hsub : labelledGrid row ⊆ grid := Finset.subset_union_left
  have hsub' : labelledGrid row' ⊆ grid := Finset.subset_union_right
  have hunion : (grid : Set ℝ) ⊆ Ioo 0 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hgrid hx
    · exact hgrid' hx
  obtain ⟨hf, hleast⟩ := leastOccupiedValue_maximizes hgrid htruth
  obtain ⟨hg, _⟩ := leastOccupiedValue_maximizes hgrid' htruth'
  have hleast' (F : ℝ → ℝ) (hF : F ∈ maximizingCDFs row) (t : ℝ) (ht : t ∈ grid) :
      leastOccupiedValue row t ≤ F t := by
    obtain ⟨hm, hr⟩ := cdf_restriction hF.1
    exact leastOccupiedValue_le_of_grid hm (fun x => (hr x).1) (hleast F hF) (hunion ht).2
  have hfg := least_grid_fit_le_of_replacements (grid := grid) hunion
    (fun i x hx => hsub (cellEndpoints_subset_labelledGrid row i hx))
    (fun i x hx => hsub' (cellEndpoints_subset_labelledGrid row' i hx))
    htruth htruth' hchange hf hg hleast'
  obtain ⟨hmono, hbounds⟩ := cdf_restriction hg.1
  intro t
  by_cases ht : t < 1
  · exact leastOccupiedValue_le_of_grid hmono (fun x => (hbounds x).1)
      (fun x hx => hfg x (hsub hx)) ht
  · simp only [leastOccupiedValue, if_pos (le_of_not_gt ht), le_refl]

/-- The bound at the two cuts extends to all points of the block.
For the upper bound on the modified fit, use its last occupied
coordinate whenever its current value is positive. -/
theorem fixed_truth_step_block_levels {n : ℕ} {row row' : Rows Cell n}
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1)
    {x a b : ℝ} (hb : b < 1)
    (hfa : leastOccupiedValue row a = leastOccupiedValue row x)
    (hgb : ∀ t ∈ labelledGrid row', t < b → leastOccupiedValue row' t ≤ leastOccupiedValue row' x)
    (hfg : leastOccupiedValue row ≤ leastOccupiedValue row')
    (hfpos : 0 < leastOccupiedValue row a) :
    ∀ t ∈ Ico a b, leastOccupiedValue row x ≤ leastOccupiedValue row t ∧
      leastOccupiedValue row t ≤ leastOccupiedValue row' t ∧
      leastOccupiedValue row' t ≤ leastOccupiedValue row' x := by
  obtain ⟨hm, _⟩ := cdf_restriction (leastOccupiedValue_isCDF hgrid)
  intro t ht
  have hft := hm ht.1
  have hpos := hfpos.trans_le (hft.trans (hfg t))
  obtain ⟨u, hu, hut, heq⟩ := exists_last_grid_of_fit_pos (ht.2.trans hb) hpos
  exact ⟨hfa.ge.trans hft, hfg t, heq.ge.trans (hgb u hu (hut.trans_lt ht.2))⟩

end GW.LEANFULLB
