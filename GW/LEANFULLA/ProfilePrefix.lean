import GW.LEANFULLA.ProfileOptimality
import GW.LEANFULLA.ProfileDirection
import GW.LEANFULLA.ExteriorTerminal

/-! The strict preliminary prefix comparison for a true-pinned fit. -/

open Set MeasureTheory
open scoped BigOperators

noncomputable section

namespace GW.LEANFULLA

open LEANG1 (reduce)
open LEANMIX
open LEANJ4C LEANSW LeanHalv LEANFBALL LEANFBALL2 LEANHALV2
open private directional_cell_lower from GW.LEANJ4C.Boundary
open private boundaryMark_mem from GW.LEANPEEL2.Buckets
open private short_cutoff_eq from GW.LEANFULLA.ProfileDirection

/-- The ordinary prefix, gap and penalty estimates imply the strict
comparison when the adverse inequality makes the direction fix the pin. -/
theorem strict_right_of_pinned_sample_prefix {n : ℕ} {s : LEANG1.Sample n} {F : ℝ → ℝ}
    {pin : ℝ} (hF : PinnedRowFit s pin F)
    {l e u x r η D : ℝ} (heu : e ≤ u) (hr : 0 < r)
    (hη₁ : η ≤ 1) (hone : psi x r η 1 = 0)
    (hstop : psi x r η (F u) = 0) {B : Set ℝ} (hWB : Ico l u ⊆ B)
    (w : ℝ → ℝ) (H : Fin n → ℝ → ℝ)
    (hret : ∀ i t m, boundaryMark F (Ico l u) B (reduce (s i)) = some (t,m) →
      psi x r η (F t) * m.score (w t) -
        r * H i t * Real.exp (-(w t - x) / r) ≤ psi x r η (F t) * m.score (F t))
    (hprefix : ∀ c ∈ Icc e u, D ≤ boundaryPrefix s F w (Ico l u) B r c)
    (hpen : boundaryPenalty s F w (Ico l u) B H x r η < (1-η) * D)
    (hpreserve : F e ≤ x → direction F l x r η pin = 0) :
    x < F e := by
  classical
  by_contra! he
  let q (t : ℝ) := psi x r η (F t)
  have hq : Antitone q := (psi_antitone hr).comp_monotone hF.1.1
  have hqe : q e = 1-η := psi_plateau he hη₁
  have hq₀ (t : ℝ) : 0 ≤ q t := psi_nonneg ..
  have hqcap (t : ℝ) : q t ≤ q e := by
    rw [hqe]
    unfold q psi damping
    have he : Real.exp (-(max (F t - x) 0) / r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right ..)) hr.le)
    exact max_le (sub_le_sub_right he η) (sub_nonneg.mpr hη₁)
  let W := Ico l u
  let A (i : Fin n) := boundaryMark F W B (reduce (s i))
  let C (i : Fin n) := boundaryShort W B (reduce (s i))
  have ha (i : Fin n) (v : ℝ) (m : Mark) (h : A i = some (v,m)) : v ∈ W :=
    boundaryMark_mem h
  have hc (i : Fin n) (v : ℝ) (h : C i = some v) : v ∈ W := by
    change boundaryShort W B (reduce (s i)) = some v at h
    generalize reduce (s i) = cell at h
    rcases cell with a | (⟨a,b⟩ | b)
    · simp [boundaryShort] at h
    · by_cases ha : a ∈ W ∧ b ∈ B <;> simp_all [boundaryShort]
    · simp [boundaryShort] at h
  let t : Fin n ⊕ Fin n → ℝ := Sum.elim
    (fun i => ((A i).map Prod.fst).getD e) (fun i => (C i).getD e)
  let b : Fin n ⊕ Fin n → ℝ := Sum.elim
    (fun i => ((A i).map fun (t,m) => m.score (w t)).getD 0)
    (fun i => ((C i).map fun _ => -(1/r)).getD 0)
  have ht (i) : t i ≤ u := by
    rcases i with i | i
    · cases h : A i with
      | none => simpa [t,h] using heu
      | some tm => simpa [t,h] using (ha i tm.1 tm.2 (by simpa using h)).2.le
    · cases h : C i with
      | none => simpa [t,h] using heu
      | some v => simpa [t,h] using (hc i v h).2.le
  have hprefix' (c : ℝ) (hcu : c ∈ Icc e u) : D ≤ ∑ i, if t i ≤ c then b i else 0 := by
    have heq : (∑ i, if t i ≤ c then b i else 0) = boundaryPrefix s F w W B r c := by
      rw [Fintype.sum_sum_type]
      unfold boundaryPrefix
      rw [Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        cases h : A i with
        | none => simp [t,b,A,h, show boundaryMark F W B (reduce (s i)) = none from h]
        | some tm =>
          obtain ⟨v,m⟩ := tm
          change A i = some (v,m) at h
          simp [t,b,h, show boundaryMark F W B (reduce (s i)) = some (v,m) from h]
      · apply Finset.sum_congr rfl
        intro i _
        change (if t (.inr i) ≤ c then b (.inr i) else 0) = _
        cases h : C i with
        | none => simp [t,b,h, show boundaryShort W B (reduce (s i)) = none from h]
        | some v => by_cases hv : v ≤ c <;>
          simp [t,b,h,hv, show boundaryShort W B (reduce (s i)) = some v from h]
    rw [heq]
    exact hprefix c hcu
  have hmargin := weighted_prefix_of_antitone t b q e u D heu ht hq
    (fun _ => hq₀ _) (fun _ => hqcap _) (hq₀ e) hprefix'
  have hop := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    directional_cell_lower hF.1.1 hr hstop hWB w (H i) (reduce (s i))
      (hF.mass_pos i) (hret i)).trans (hF.damped_direction_nonpos hr hone (hpreserve he))
  have heq :
      (∑ i, q (t i) * b i) - boundaryPenalty s F w W B H x r η =
        ∑ i, (((A i).map fun (t,m) =>
          q t * m.score (w t) - r * H i t * Real.exp (-(w t - x) / r)).getD 0 -
          ((C i).map fun t => (q t + η) / r).getD 0) := by
    rw [Fintype.sum_sum_type]
    unfold boundaryPenalty
    change (∑ i, q (t (.inl i)) * b (.inl i)) + (∑ i, q (t (.inr i)) * b (.inr i)) -
      (∑ i, (((A i).map _).getD 0 + ((C i).map _).getD 0)) = _
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases ha' : A i with
    | none =>
      cases hc' : C i <;> simp [t,b,ha',hc',add_div,div_eq_mul_inv]
      all_goals ring
    | some tm =>
      obtain ⟨v,m⟩ := tm
      cases hc' : C i <;> simp [t,b,ha',hc',add_div,div_eq_mul_inv]
      all_goals ring
  rw [hqe] at hmargin
  have hnonpos : (∑ i, q (t i) * b i) - boundaryPenalty s F w W B H x r η ≤ 0 := by
    rw [heq]
    exact hop
  linarith

/-- A previously constructed prefix certificate also works at a pinned
optimum when its one-sided direction preserves the constraint. -/
theorem strict_right_of_pinned_margin {n : ℕ} {s : LEANG1.Sample n} {F : ℝ → ℝ}
    {pin e x : ℝ} (hF : PinnedRowFit s pin F) (m : SamplePrefixMargin s F e x)
    (hpreserve : F e ≤ x → direction F m.l x m.r m.η pin = 0) : x < F e := by
  refine strict_right_of_pinned_sample_prefix hF m.eval_le m.radius_pos m.eta_le_one
    m.stop_one m.stop_terminal m.window_subset m.w _ ?_ m.prefix_lower m.penalty_lt hpreserve
  intro i t mark hm
  obtain ⟨hx,hγ,hgap⟩ := m.segment_gap i t mark hm
  exact retained_score_of_gap mark m.radius_pos m.eta_nonneg hx hγ hgap

#print axioms strict_right_of_pinned_sample_prefix
#print axioms strict_right_of_pinned_margin

end GW.LEANFULLA
