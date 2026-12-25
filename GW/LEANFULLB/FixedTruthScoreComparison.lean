import GW.LEANFULLB.FixedTruthTrackingWindows
import GW.LEANFULLB.FixedTruthCurvatureTracking
import GW.LEANFULLB.FixedTruthInsertionEvent

/-! Use the two cuts to compare the scores of the actual coupled samples. -/

open Set
open scoped BigOperators

namespace GW.LEANFULLB

open LEANMIX (Cell cellMass)
open LEANFULLA (taggedCell)
open private cdf_restriction from GW.LEANFULLB.FixedTruthOrder
open private maximizingCDFs_mass_pos from GW.LEANFULLB.FixedTruthAgreement
open private rightMark from GW.LEANFULLB.FixedTruthReplacementModel

noncomputable def fixedTruthCommonRows {n : ℕ} (row row' : Rows Cell n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => row i = row' i)

private theorem insertionRow_indicator {S : Set ℝ} (c d : Cell) :
    (fixedTruthInsertionRows S).indicator (fun _ => (1 : ℝ)) (c,d) =
      match c, d with
      | .inr (.inr _), .inl v => blockDirection S v
      | _, _ => 0 := by
  classical
  rcases c with u | p | u <;> rcases d with v | q | v <;>
    simp [fixedTruthInsertionRows, fixedTruthRightRows, fixedTruthLeftRows, rightMark,
      blockDirection, indicator_apply]

/-- Inequality (S15.4) for the ordinary step fits on the original and
modified samples. The count is the same count used by the insertion
event, with one contribution per replaced row. -/
theorem fixed_truth_replacement_block_score {n : ℕ} {row row' : Rows Cell n}
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1)
    (hgrid' : (labelledGrid row' : Set ℝ) ⊆ Ioo 0 1)
    (htruth : ∀ i, 0 < cellMass id (row i)) (htruth' : ∀ i, 0 < cellMass id (row' i))
    (hchange : ∀ i, row i = row' i ∨ ∃ u v, row i = .inr (.inr u) ∧ row' i = .inl v)
    {x a b : ℝ} (ha : a ∈ labelledGrid row ∪ labelledGrid row')
    (hb : b ∈ labelledGrid row ∪ labelledGrid row')
    (hfa : leastOccupiedValue row a = leastOccupiedValue row x)
    (hpos : 0 < leastOccupiedValue row a) (hgb : leastOccupiedValue row' x < leastOccupiedValue row' b)
    (hleft : ∀ t ∈ labelledGrid row ∪ labelledGrid row', t < a →
      leastOccupiedValue row t < leastOccupiedValue row a)
    (hright : ∀ t ∈ labelledGrid row ∪ labelledGrid row', t < b →
      leastOccupiedValue row' t ≤ leastOccupiedValue row' x) :
    let f := leastOccupiedValue row
    let g := leastOccupiedValue row'
    let S := Ico a b
    fixedTruthCount (fixedTruthInsertionRows S) (fun i => (row i, row' i)) ≤
      (g x-f x) * ∑ i ∈ fixedTruthCommonRows row row', trackingWeight S f g (row i) := by
  classical
  dsimp only
  let f := leastOccupiedValue row
  let g := leastOccupiedValue row'
  let S := Ico a b
  let grid := labelledGrid row ∪ labelledGrid row'
  have hsub : labelledGrid row ⊆ grid := Finset.subset_union_left
  have hsub' : labelledGrid row' ⊆ grid := Finset.subset_union_right
  have hunion : (grid : Set ℝ) ⊆ Ioo 0 1 := by
    intro t ht
    exact (Finset.mem_union.mp ht).elim (fun h => hgrid h) (fun h => hgrid' h)
  have hend (i : Fin n) : (cellEndpoints (row i) : Set ℝ) ⊆ grid :=
    fun _ ht => hsub (cellEndpoints_subset_labelledGrid row i ht)
  have hend' (i : Fin n) : (cellEndpoints (row' i) : Set ℝ) ⊆ grid :=
    fun _ ht => hsub' (cellEndpoints_subset_labelledGrid row' i ht)
  obtain ⟨hf, _⟩ := leastOccupiedValue_maximizes hgrid htruth
  obtain ⟨hg, _⟩ := leastOccupiedValue_maximizes hgrid' htruth'
  have hpf := maximizingCDFs_mass_pos hf htruth (fun i => (hend i).trans hunion)
  have hpg := maximizingCDFs_mass_pos hg htruth' (fun i => (hend' i).trans hunion)
  have hfg := fixed_truth_replacement_step_order hgrid hgrid' htruth htruth' hchange
  have hlevels := fixed_truth_step_block_levels hgrid (hunion hb).2 hfa
    (fun t ht htb => hright t (hsub' ht) htb) hfg hpos
  obtain ⟨_, hgr⟩ := cdf_restriction hg.1
  have hdiff (t : ℝ) (ht : t ∈ S) : g t-f t ≤ g x-f x := by
    obtain ⟨hl, _, hu⟩ := hlevels t ht
    exact sub_le_sub hu hl
  have hlower : 0 ≤ ∑ i, blockRowScore S f (row i) :=
    block_score_nonneg_of_left_jump hunion hend hf hpf ha hpos hleft
  have hraise : (∑ i, blockRowScore S g (row' i)) ≤ 0 :=
    block_score_nonpos_of_right_jump hunion hend' hg hpg hb
      (fun t ht htb => (hright t ht htb).trans_lt hgb)
  let inserted (i : Fin n) : ℝ := (fixedTruthInsertionRows S).indicator (fun _ => 1) (row i,row' i)
  let weight (i : Fin n) : ℝ := trackingWeight S f g (row i)
  have hrow (i : Fin n) : inserted i + blockRowScore S f (row i) - blockRowScore S g (row' i) ≤
      if row i = row' i then (g x-f x)*weight i else 0 := by
    rcases hchange i with he | ⟨u, v, hu, hv⟩
    · have hz : inserted i = 0 := by
        dsimp only [inserted]
        rw [← he, insertionRow_indicator]
        rcases row i with t | ts | t <;> rfl
      rw [hz, zero_add, if_pos he]
      have h := blockRowScore_sub_le (sub_nonneg.mpr (hfg x)) (fun t _ => hfg t)
        (fun t _ ht => hdiff t ht) (hpf i) (he ▸ hpg i)
      rw [← he]
      exact h
    · have hne : row i ≠ row' i := by rw [hu, hv]; simp
      rw [if_neg hne]
      have hpu := hpf i
      have hpv := hpg i
      rw [hu] at hpu
      rw [hv] at hpv
      change 0 < 1-f u at hpu
      change 0 < g v at hpv
      dsimp only [inserted]
      rw [hu, hv, insertionRow_indicator]
      have hf' : blockRowScore S f (.inr (.inr u)) ≤ 0 := by
        by_cases h : u ∈ S
        · simp only [blockRowScore, blockDirection, cellSlope, cellMass, indicator_of_mem h]
          exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hpu.le
        · simp [blockRowScore, blockDirection, cellSlope, h]
      have hg' : blockDirection S v ≤ blockRowScore S g (.inl v) := by
        by_cases h : v ∈ S
        · simp only [blockRowScore, blockDirection, cellSlope, cellMass, indicator_of_mem h]
          exact (one_le_div hpv).mpr (hgr v).2
        · simp [blockRowScore, blockDirection, cellSlope, h]
      linarith only [hf', hg']
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum] at hsum
  change fixedTruthCount (fixedTruthInsertionRows S) (fun i => (row i,row' i)) +
    (∑ i, blockRowScore S f (row i)) - (∑ i, blockRowScore S g (row' i)) ≤
    (g x-f x) * ∑ i ∈ fixedTruthCommonRows row row', weight i at hsum
  exact le_trans (by linarith only [hlower, hraise]) hsum

/-- The insertion lower bound and the original-sample curvature upper
bound share the same factor `n * (b-a)`. Cancelling it gives a shift
of the fitted value of order the insertion tilt. -/
theorem fixed_truth_shift_of_block_budgets {n : ℕ} {a b c C θ D count weight : ℝ}
    (hn : 0 < n) (hab : a < b) (hC : 0 < C) (hD : 0 ≤ D)
    (hcount : c*θ*(n : ℝ)*(b-a) ≤ count) (hscore : count ≤ D*weight)
    (hweight : weight ≤ C*((n : ℝ)*(b-a))) :
    (c/C)*θ ≤ D := by
  have hwidth : 0 < (n : ℝ)*(b-a) := mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr hab)
  have hcombined := hcount.trans (hscore.trans (mul_le_mul_of_nonneg_left hweight hD))
  rw [mul_assoc (c*θ), ← mul_assoc D] at hcombined
  have h := le_of_mul_le_mul_right hcombined hwidth
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hC).mpr h

/-- On the stated deterministic events from S15.5, the original and
modified least fits at the target separate by a fixed multiple of the
insertion tilt. The multiple uses the lower insertion intensity, the
original coordinate count, the common tail margin, and the true-gap
curvature constant. -/
theorem fixed_truth_replacement_shift {n : ℕ} {row row' : Rows Cell n} (hn : 0 < n)
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1)
    (hgrid' : (labelledGrid row' : Set ℝ) ⊆ Ioo 0 1)
    (htruth : ∀ i, 0 < cellMass id (row i)) (htruth' : ∀ i, 0 < cellMass id (row' i))
    (hchange : ∀ i, row i = row' i ∨ ∃ u v, row i = .inr (.inr u) ∧ row' i = .inl v)
    {y δ e s ρ E c C M k θ : ℝ}
    (hδ : 0 < δ) (he : 0 < e) (hscale : 2*e < δ) (hs : 0 < s)
    (hfar : 4*E+3*δ ≤ ρ/2) (hc : 0 < c) (hC : 0 ≤ C) (hM : 0 < M)
    (hc₀ : c ≤ y-e-δ) (hc₁ : y+δ+c ≤ 1)
    (hy : Icc (y-3*δ) (y+3*δ) ⊆ Ioo 0 1)
    (hloc : ∀ t ∈ labelledGrid row, t ∈ Icc (y-ρ/2) (y+ρ/2) →
      |leastOccupiedValue row t-t| ≤ δ)
    (hloc' : ∀ t ∈ labelledGrid row', t ∈ Icc (y-ρ/2) (y+ρ/2) →
      |leastOccupiedValue row' t-t| ≤ δ)
    (hglobal : ∀ t ∈ Icc (0 : ℝ) 1, |leastOccupiedValue row t-t| ≤ E ∧
      |leastOccupiedValue row' t-t| ≤ E)
    (hcenter : ∃ t ∈ labelledGrid row, t ∈ Icc (y-e) y)
    (hcenter' : ∃ t ∈ labelledGrid row', t ∈ Icc (y-e) y)
    (hleft : ∃ t ∈ labelledGrid row, t ∈ Icc (y-3*δ) (y-3*δ+e))
    (hright : ∃ t ∈ labelledGrid row', t ∈ Icc (y+3*δ-e) (y+3*δ))
    (hjump : ∀ t ∈ Ioc (y-s) y, ¬ leastOccupiedJump row t)
    (hshort : ∀ i u v, row i = .inr (.inl (u,v)) →
      (u ∈ Icc (y-3*δ) (y+3*δ) ∨ v ∈ Icc (y-3*δ) (y+3*δ)) → 4*δ ≤ v-u)
    (hcount : ∀ a ∈ Icc (y-3*δ) (y-s), ∀ b ∈ Ioc y (y+3*δ),
      (∑ i : Fin n, ((Ico a b).indicator (fun _ => (1 : ℝ)) (taggedCell (row i)).2.1 +
        (Ico a b).indicator (fun _ => 1) (taggedCell (row i)).2.2)) ≤ C*((n : ℝ)*(b-a)))
    (hcurve : ∀ a ∈ Icc (y-3*δ) (y-s), ∀ b ∈ Ioc y (y+3*δ),
      fixedTruthBlockCurvature row (Ico a b) ≤ M*((n : ℝ)*(b-a)))
    (hinsert : ∀ a ∈ Icc (y-3*δ) (y-s), ∀ b ∈ Ioc y (y+3*δ),
      k*θ*(n : ℝ)*(b-a) ≤ fixedTruthCount (fixedTruthInsertionRows (Ico a b))
        (fun i => (row i,row' i))) :
    (k / ((1/c^2)*C+4*M))*θ ≤ leastOccupiedValue row' y - leastOccupiedValue row y := by
  let f := leastOccupiedValue row
  let g := leastOccupiedValue row'
  have htiny (t : ℝ) (ht : t ∈ Icc (y-e) y) : t ∈ Icc (y-3*δ) (y+3*δ) :=
    ⟨by linarith only [ht.1, he, hscale], by linarith only [ht.2, hδ]⟩
  have hy' := hy (show y ∈ Icc (y-3*δ) (y+3*δ) from ⟨by linarith, by linarith⟩)
  have hE := (abs_nonneg (f y-y)).trans (hglobal y (Ioo_subset_Icc_self hy')).1
  have hlocalSub : Icc (y-3*δ) (y+3*δ) ⊆ Icc (y-ρ/2) (y+ρ/2) := by
    intro t ht
    exact ⟨by linarith only [ht.1, hfar, hE], by linarith only [ht.2, hfar, hE]⟩
  have herr t ht h := hloc t ht (hlocalSub h)
  have herr' t ht h := hloc' t ht (hlocalSub h)
  obtain ⟨x, _, _, _, hfx, hgx, a, ha, b, hb, ha', hb', _, hfa, hpos, hgb, hlt, hle⟩ :=
    fixed_truth_locate_block hgrid hgrid' hδ he hscale hs hy herr herr' hcenter hcenter' hleft hright hjump
  let S := Ico a b
  have hab : a < b := (ha'.2.trans (sub_le_self _ hs.le)).trans_lt hb'.1
  have hS : S ⊆ Icc (y-3*δ) (y+3*δ) := fun _ ht => ⟨ha'.1.trans ht.1, ht.2.le.trans hb'.2⟩
  have hb₁ := (hy (show b ∈ Icc (y-3*δ) (y+3*δ) from
    ⟨(sub_le_self _ (by positivity)).trans hb'.1.le, hb'.2⟩)).2
  have hfg := fixed_truth_replacement_step_order hgrid hgrid' htruth htruth' hchange
  have hlevels := fixed_truth_step_block_levels hgrid hb₁ hfa
    (fun t ht htb => hle t (Finset.mem_union_right _ ht) htb) hfg hpos
  have hflo := (fixed_truth_lower_step_target_bound hy'.2 (fun t ht h => herr t ht (htiny t h)) hcenter).1
  have hghi := (fixed_truth_lower_step_target_bound hy'.2 (fun t ht h => herr' t ht (htiny t h)) hcenter').2
  have hmargin := fixed_truth_tracking_block_margin (hfx.symm ▸ hflo) (hgx.symm ▸ hghi) hc₀ hc₁ hlevels
  have hgap i (hi : i ∈ fixedTruthCommonRows row row') u v hu (htouch : u ∈ S ∨ v ∈ S) := by
    classical
    have hsame := (Finset.mem_filter.mp hi).2
    have hu' : row' i = .inr (.inl (u,v)) := hsame.symm.trans hu
    have hmem (t : ℝ) (ht : t = u ∨ t = v) :
        t ∈ labelledGrid row ∧ t ∈ labelledGrid row' :=
      ⟨cellEndpoints_subset_labelledGrid row i (by simpa [hu, cellEndpoints] using ht),
       cellEndpoints_subset_labelledGrid row' i (by simpa [hu', cellEndpoints] using ht)⟩
    obtain ⟨hum, hum'⟩ := hmem u (Or.inl rfl)
    obtain ⟨hvm, hvm'⟩ := hmem v (Or.inr rfl)
    have hu₀ := hgrid hum
    have hv₀ := hgrid hvm
    have hgap₀ : 0 < v-u := by simpa [hu, cellMass] using htruth i
    have hgap₁ : v-u ≤ 1 := by linarith only [hu₀.1, hv₀.2]
    have ht := htouch.imp (fun h => hS h) (fun h => hS h)
    have hshort' := hshort i u v hu ht
    obtain ⟨hfu, hgu⟩ := hglobal u (Ioo_subset_Icc_self hu₀)
    obtain ⟨hfv, hgv⟩ := hglobal v (Ioo_subset_Icc_self hv₀)
    exact And.intro (show v-u ∈ Ioc (0 : ℝ) 1 from ⟨hgap₀, hgap₁⟩)
      (And.intro (fixed_truth_tracking_block_gap (sub_pos.mp hgap₀).le ht hfar hshort' hfu hfv
          (hloc u hum) (hloc v hvm))
        (fixed_truth_tracking_block_gap (sub_pos.mp hgap₀).le ht hfar hshort' hgu hgv
          (hloc' u hum') (hloc' v hvm')))
  have hbound := fixed_truth_tracking_curvature_le row (fixedTruthCommonRows row row') hc hmargin hgap
  have hcount' := mul_le_mul_of_nonneg_left (hcount a ha' b hb') (by positivity : 0 ≤ 1/c^2)
  have hcurve' := mul_le_mul_of_nonneg_left (hcurve a ha' b hb') (by norm_num : (0 : ℝ) ≤ 4)
  have hweight := hbound.trans (add_le_add hcount' hcurve')
  rw [← mul_assoc (1/c^2) C, ← mul_assoc (4 : ℝ) M, ← add_mul] at hweight
  have hscore := fixed_truth_replacement_block_score hgrid hgrid' htruth htruth' hchange
    ha hb hfa hpos hgb hlt hle
  rw [← hfx, ← hgx]
  exact fixed_truth_shift_of_block_budgets hn hab (by positivity) (sub_nonneg.mpr (hfg x))
    (hinsert a ha' b hb') hscore hweight

end GW.LEANFULLB
