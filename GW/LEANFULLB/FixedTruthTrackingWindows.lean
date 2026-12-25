import GW.LEANFULLB.FixedTruthBlockLocation
import GW.LEANFULLB.FixedTruthTailAnchors

/-! Rates and counts on the block used for the likelihood comparison. -/

open Set
open scoped BigOperators

namespace GW.LEANFULLB

open LEANMIX (Cell)
open LEANFULLA (taggedCell)

/-- The rectangle-count lemma and the step-fit construction work with
the same occupied coordinates. This equality also covers tied labels. -/
theorem fixed_truth_grid_eq_labelledGrid {n : ℕ} (row : Rows Cell n) :
    fixedTruthGrid row = labelledGrid row := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
    exact cellEndpoints_subset_labelledGrid row i hi
  · intro ht
    obtain ⟨⟨i, b⟩, hi⟩ := mem_labelledGrid.mp ht
    exact fixed_truth_endpoints_subset_grid row i (mem_cellEndpoints_iff_labelled.mpr ⟨b, hi⟩)

/-- For a half-open block of width at least `s`, the right-closed
rectangle count on `(a-e,b]` retains original coordinates at `a`.
The enlargement at most doubles the width. -/
theorem fixed_truth_tracking_window_count {n : ℕ} (row : Rows Cell n)
    {a b y r e s C : ℝ} (he : 0 < e) (hes : e ≤ s) (hs : s ≤ b-a) (hC : 0 ≤ C)
    (hleft : a-e ∈ Icc (y-r) (y+r)) (hright : b ∈ Icc (y-r) (y+r))
    (hmesh : Real.log n ^ 2 ≤ (n : ℝ)*e)
    (hcount : ∀ u v : ℝ, u ∈ Icc (y-r) (y+r) → v ∈ Icc (y-r) (y+r) → u ≤ v →
      Real.log n ^ 2 ≤ (n : ℝ)*(v-u) →
      (∑ i : Fin n, ((Ioc u v).indicator (fun _ => (1 : ℝ)) (taggedCell (row i)).2.1 +
        (Ioc u v).indicator (fun _ => 1) (taggedCell (row i)).2.2)) ≤ C*((n : ℝ)*(v-u))) :
    (∑ i : Fin n, ((Ico a b).indicator (fun _ => (1 : ℝ)) (taggedCell (row i)).2.1 +
        (Ico a b).indicator (fun _ => 1) (taggedCell (row i)).2.2)) ≤ (2*C)*((n : ℝ)*(b-a)) := by
  have hwidth : 0 ≤ b-a := (he.le.trans hes).trans hs
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsub : Ico a b ⊆ Ioc (a-e) b := by
    intro t ht
    exact ⟨(sub_lt_self _ he).trans_le ht.1, ht.2.le⟩
  have hle (t : ℝ) : (Ico a b).indicator (fun _ => (1 : ℝ)) t ≤
      (Ioc (a-e) b).indicator (fun _ => (1 : ℝ)) t :=
    indicator_le_indicator_of_subset hsub (fun _ => zero_le_one) _
  calc
    _ ≤ ∑ i : Fin n, ((Ioc (a-e) b).indicator (fun _ => (1 : ℝ)) (taggedCell (row i)).2.1 +
            (Ioc (a-e) b).indicator (fun _ => 1) (taggedCell (row i)).2.2) :=
      Finset.sum_le_sum fun i _ => add_le_add (hle _) (hle _)
    _ ≤ C*((n : ℝ)*(b-(a-e))) := hcount _ _ hleft hright (by linarith)
      (hmesh.trans (mul_le_mul_of_nonneg_left (by linarith) hn))
    _ ≤ C*((n : ℝ)*(2*(b-a))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hn) hC
    _ = (2*C)*((n : ℝ)*(b-a)) := by ring

/-- A positive original left count finds an occupied anchor in both
samples, since a replacement changes only an original right row. -/
theorem fixed_truth_tracking_common_anchor {n : ℕ} {row row' : Rows Cell n} {S : Set ℝ}
    (hchange : ∀ i, row i = row' i ∨ ∃ u v, row i = .inr (.inr u) ∧ row' i = .inl v)
    (hcount : 0 < fixedTruthTailCount row false S) :
    ∃ t ∈ S, t ∈ labelledGrid row ∧ t ∈ labelledGrid row' := by
  obtain ⟨t, ht, i, hi⟩ := tail_anchor_of_positive_count hcount
  change row i = .inl t at hi
  have hi' : row' i = .inl t := by
    rcases hchange i with h | ⟨u, _, hu, _⟩
    · exact h.symm.trans hi
    · rw [hi] at hu
      contradiction
  refine ⟨t, ht, cellEndpoints_subset_labelledGrid row i ?_,
    cellEndpoints_subset_labelledGrid row' i ?_⟩
  · simp [hi, cellEndpoints]
  · simp [hi', cellEndpoints]

/-- The two target levels bound both fitted values throughout the
block, once the ordered fits are trapped between those levels. -/
theorem fixed_truth_tracking_block_margin {S : Set ℝ} {f g : ℝ → ℝ} {y x e δ c : ℝ}
    (hf : y-e-δ ≤ f x) (hg : g x ≤ y+δ) (hc₀ : c ≤ y-e-δ) (hc₁ : y+δ+c ≤ 1)
    (hS : ∀ t ∈ S, f x ≤ f t ∧ f t ≤ g t ∧ g t ≤ g x) :
    ∀ t ∈ S, c ≤ f t ∧ c ≤ g t ∧ c ≤ 1-f t ∧ c ≤ 1-g t := by
  intro t ht
  obtain ⟨hl, hle, hu⟩ := hS t ht
  have hlo := (hc₀.trans hf).trans hl
  have hhi : c ≤ 1-g t := by linarith only [hu, hg, hc₁]
  exact ⟨hlo, hlo.trans hle, hhi.trans (sub_le_sub_left hle 1), hhi⟩

/-- A middle row touching the block has fitted gap at least half of its
true gap. For an exterior partner the distance to the block pays for
the global error at the two observed coordinates. -/
theorem fixed_truth_tracking_block_gap {F : ℝ → ℝ} {y ρ δ E u v : ℝ}
    (horder : u ≤ v) (htouch : u ∈ Icc (y-3*δ) (y+3*δ) ∨ v ∈ Icc (y-3*δ) (y+3*δ))
    (hscale : 4*E+3*δ ≤ ρ/2) (hshort : 4*δ ≤ v-u)
    (hgu : |F u-u| ≤ E) (hgv : |F v-v| ≤ E)
    (hlu : u ∈ Icc (y-ρ/2) (y+ρ/2) → |F u-u| ≤ δ)
    (hlv : v ∈ Icc (y-ρ/2) (y+ρ/2) → |F v-v| ≤ δ) :
    (v-u)/2 ≤ F v-F u := by
  let N := Icc (y-ρ/2) (y+ρ/2)
  have hE : 0 ≤ E := (abs_nonneg _).trans hgu
  have hsub : Icc (y-3*δ) (y+3*δ) ⊆ N := by
    intro t ht
    exact ⟨by linarith only [ht.1, hscale, hE], by linarith only [ht.2, hscale, hE]⟩
  by_cases h : u ∈ N ∧ v ∈ N
  · have h₁ := (abs_le.mp (hlu h.1)).2
    have h₂ := (abs_le.mp (hlv h.2)).1
    linarith only [h₁, h₂, hshort]
  · have hfar : 4*E ≤ v-u := by
      rcases htouch with hu | hv
      · have hvout : v ∉ N := fun hv => h ⟨hsub hu, hv⟩
        have hv' : y+ρ/2 < v := lt_of_not_ge fun hv' => hvout ⟨(hsub hu).1.trans horder, hv'⟩
        linarith only [hv', hu.2, hscale]
      · have huout : u ∉ N := fun hu => h ⟨hu, hsub hv⟩
        have hu' : u < y-ρ/2 := lt_of_not_ge fun hu' => huout ⟨hu', horder.trans (hsub hv).2⟩
        linarith only [hu', hv.1, hscale]
    have h₁ := (abs_le.mp hgu).2
    have h₂ := (abs_le.mp hgv).1
    linarith only [h₁, h₂, hfar]

end GW.LEANFULLB
