import GW.LEANFULLB.FixedTruthCurvatureEvent
import GW.LEANFULLB.FixedTruthTracking

/-! Comparison of fitted curvature with the inverse-square sum at the truth. -/

open Set

namespace GW.LEANFULLB

open LEANMIX
open LEANFULLA (taggedCell)

noncomputable section

/-- The local fitting error suffices for two local endpoints. When
one endpoint is outside the local region, use the global error
for both endpoints. -/
theorem fixed_truth_tracking_gap {F : ℝ → ℝ} {N : Set ℝ} {u v δ E : ℝ}
    (hloc : ∀ x ∈ N, |F x-x| ≤ δ) (hglobal : ∀ x, |F x-x| ≤ E)
    (hnear : u ∈ N → v ∈ N → 4*δ ≤ v-u)
    (hfar : u ∉ N ∨ v ∉ N → 4*E ≤ v-u) :
    (v-u)/2 ≤ F v-F u := by
  by_cases hn : u ∈ N ∧ v ∈ N
  · have hu := (abs_le.mp (hloc u hn.1)).2
    have hv := (abs_le.mp (hloc v hn.2)).1
    linarith only [hu, hv, hnear hn.1 hn.2]
  · have hu := (abs_le.mp (hglobal u)).2
    have hv := (abs_le.mp (hglobal v)).1
    linarith only [hu, hv, hfar (not_and_or.mp hn)]

private theorem curvature_reciprocal_bound {p d : ℝ} (hd : 0 < d) (hp : d/2 ≤ p) :
    1/p^2 ≤ 4*d⁻¹ ^ 2 := by
  have hh : 0 < d/2 := by positivity
  have h := pow_le_pow_left₀ (inv_nonneg.mpr (hh.trans_le hp).le) (inv_anti₀ hh hp) 2
  calc
    1/p^2 = p⁻¹ ^ 2 := by rw [one_div, inv_pow]
    _ ≤ (d/2)⁻¹ ^ 2 := h
    _ = _ := by rw [inv_div, div_eq_mul_inv]; ring

/-- A tail uses at most the inverse square of the common margin.
A middle contribution uses at most four times the true inverse
square if each fitted gap is at least half the true gap. The
two terms are paid for by the original sample. -/
theorem fixed_truth_tracking_curvature_le {n : ℕ} (row : Rows Cell n)
    (common : Finset (Fin n)) {S : Set ℝ} {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (htail : ∀ x ∈ S, c ≤ f x ∧ c ≤ g x ∧ c ≤ 1-f x ∧ c ≤ 1-g x)
    (hgap : ∀ i ∈ common, ∀ u v, row i = .inr (.inl (u,v)) →
      u ∈ S ∨ v ∈ S → v-u ∈ Ioc (0 : ℝ) 1 ∧ (v-u)/2 ≤ f v-f u ∧ (v-u)/2 ≤ g v-g u) :
    ∑ i ∈ common, trackingWeight S f g (row i) ≤
      (1/c^2) * (∑ i, (S.indicator (fun _ => (1 : ℝ)) (taggedCell (row i)).2.1 +
        S.indicator (fun _ => 1) (taggedCell (row i)).2.2)) + 4*fixedTruthBlockCurvature row S := by
  classical
  let hit (i : Fin n) : ℝ := S.indicator (fun _ => 1) (taggedCell (row i)).2.1 +
    S.indicator (fun _ => 1) (taggedCell (row i)).2.2
  let middle (i : Fin n) : ℝ := match row i with
    | .inr (.inl (u,v)) => if v-u ∈ Ioc (0 : ℝ) 1 ∧ (u ∈ S ∨ v ∈ S) then (v-u)⁻¹ ^ 2 else 0
    | _ => 0
  let budget (i : Fin n) := (1/c^2)*hit i + 4*middle i
  have hit₀ (i : Fin n) : 0 ≤ hit i :=
    add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (indicator_nonneg (fun _ _ => zero_le_one) _)
  have middle₀ (i : Fin n) : 0 ≤ middle i := by
    unfold middle
    rcases row i with x | ⟨u,v⟩ | x
    · exact le_rfl
    · split <;> positivity
    · exact le_rfl
  have tailBound {p q : ℝ} (hp : c ≤ p) (hq : c ≤ q) :
      1/(p*q) ≤ 1/c^2 := by
    apply div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hc)
    rw [sq]
    exact mul_le_mul hp hq hc.le (hc.le.trans hp)
  have htwice : 1/c^2 ≤ (1/c^2)*(1+1) :=
    le_mul_of_one_le_right (by positivity) (by norm_num)
  calc
    _ ≤ ∑ i ∈ common, budget i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hhit : 0 ≤ (1/c^2)*hit i := mul_nonneg (by positivity) (hit₀ i)
      have hmiddle : 0 ≤ 4*middle i := mul_nonneg (by norm_num) (middle₀ i)
      unfold budget
      rcases he : row i with x | ⟨u,v⟩ | x
      · by_cases hx : x ∈ S
        · have h := htail x hx
          simp [trackingWeight, hit, he, middle, taggedCell, hx]
          simpa using (tailBound h.1 h.2.1).trans htwice
        · simp only [trackingWeight, if_neg hx]
          exact add_nonneg hhit hmiddle
      · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp only [trackingWeight, hu, hv, not_true_eq_false, and_false, if_false]
          exact add_nonneg hhit hmiddle
        · obtain ⟨hd, _, hg⟩ := hgap i hi u v he (Or.inl hu)
          have hmem : v-u ∈ Ioc (0 : ℝ) 1 ∧ (u ∈ S ∨ v ∈ S) := ⟨hd, Or.inl hu⟩
          simp only [trackingWeight, middle, he, hu, hv, false_and, if_false, not_false_eq_true,
            and_self, if_true, hmem]
          exact (curvature_reciprocal_bound hd.1 hg).trans (le_add_of_nonneg_left hhit)
        · obtain ⟨hd, hf, _⟩ := hgap i hi u v he (Or.inr hv)
          have hmem : v-u ∈ Ioc (0 : ℝ) 1 ∧ (u ∈ S ∨ v ∈ S) := ⟨hd, Or.inr hv⟩
          simp only [trackingWeight, middle, he, hu, hv, not_false_eq_true, and_self, if_true, hmem]
          exact (curvature_reciprocal_bound hd.1 hf).trans (le_add_of_nonneg_left hhit)
        · simp only [trackingWeight, hu, hv, false_and, if_false]
          exact add_nonneg hhit hmiddle
      · by_cases hx : x ∈ S
        · have h := htail x hx
          simp [trackingWeight, hit, he, middle, taggedCell, hx]
          simpa using (tailBound h.2.2.1 h.2.2.2).trans htwice
        · simp only [trackingWeight, if_neg hx]
          exact add_nonneg hhit hmiddle
    _ ≤ ∑ i, budget i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => add_nonneg (by have := hit₀ i; positivity) (by have := middle₀ i; positivity))
    _ = _ := by
      change ∑ i, budget i = (1/c^2) * (∑ i, hit i) + 4 * ∑ i, middle i
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

end
end GW.LEANFULLB
