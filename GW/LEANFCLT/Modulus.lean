import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith

/-!
# Finite-grid oscillation bound for the oracle process

The fourth moments here are those of measurable majorants of the within-cell prefix
suprema. The oscillation event itself can be evaluated by outer measure.
-/

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace GW.LEANFCLT

/-- Two points in the same cell or in consecutive cells of a mesh. An endpoint
belongs to either cell, so the choice can include a boundary in the latter cell. -/
def MeshNeighbors {m : ℕ} (a : ℕ → ℝ) (s t : ℝ) : Prop :=
  ∃ i j : Fin m, s ∈ Icc (a i) (a (i.val + 1)) ∧
    t ∈ Icc (a j) (a (j.val + 1)) ∧ (j = i ∨ j.val = i.val + 1)

/-- Within a cell or across one cell boundary, control the increment by the
two anchored prefix bounds. -/
theorem abs_sub_le_of_meshNeighbors {m : ℕ} {f : ℝ → ℝ}
    {grid : ℕ → ℝ} {s t u : ℝ} (hst : MeshNeighbors (m := m) grid s t)
    (h : ∀ i : Fin m, ∀ x ∈ Icc (grid i) (grid (i.val + 1)),
      |f x - f (grid i)| ≤ u)
    (ha : Monotone grid) :
    |f t - f s| ≤ 3 * u := by
  obtain ⟨i, j, hs, ht, hj⟩ := hst
  have hu : 0 ≤ u := (abs_nonneg _).trans
    (h i (grid i) ⟨le_rfl, ha (Nat.le_succ _)⟩)
  rcases hj with hj | hj
  · subst j
    have hs' := h i s hs
    have ht' := h i t ht
    rw [abs_le] at hs' ht' ⊢
    constructor <;> linarith
  · have hs' := h i s hs
    have ht' := h j t ht
    have hb := h i (grid (i.val + 1)) ⟨ha (Nat.le_succ _), le_rfl⟩
    rw [← hj] at hb
    rw [abs_le] at hs' ht' hb ⊢
    constructor <;> linarith

/-- The finite-mesh union estimate, with a fourth-moment bound supplied separately
for each cell. For mesh width `δ` and jump bound `ζ`, take the cell budget
proportional to `δ^2 + ζ^2 * δ`. -/
theorem measure_mesh_oscillation_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} {grid : ℕ → ℝ} (ha : Monotone grid) {F : Ω → ℝ → ℝ}
    {V : Fin m → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    (hprefix : ∀ i : Fin m, ∀ ω, ∀ x ∈ Icc (grid i) (grid (i.val + 1)),
      |F ω x - F ω (grid i)| ≤ V i ω)
    (budget : Fin m → ℝ≥0∞)
    (hmoment : ∀ i, (∫⁻ ω, ENNReal.ofReal (V i ω ^ 4) ∂P) ≤ budget i)
    {u : ℝ} (hu : 0 < u) :
    P {ω | ∃ s t, MeshNeighbors (m := m) grid s t ∧ 3 * u < |F ω t - F ω s|} ≤
      ∑ i, budget i / ENNReal.ofReal (u ^ 4) := by
  classical
  let A : Fin m → Set Ω := fun i => {ω | ENNReal.ofReal (u ^ 4) ≤ ENNReal.ofReal (V i ω ^ 4)}
  have hcover : {ω | ∃ s t, MeshNeighbors (m := m) grid s t ∧
      3 * u < |F ω t - F ω s|} ⊆ ⋃ i, A i := by
    rintro ω ⟨s, t, hst, hbig⟩
    by_contra hnone
    have hsmall (i : Fin m) : V i ω ≤ u := by
      by_contra! hi
      apply hnone
      refine mem_iUnion.mpr ⟨i, ENNReal.ofReal_le_ofReal ?_⟩
      exact pow_le_pow_left₀ hu.le hi.le _
    exact (not_le_of_gt hbig) (abs_sub_le_of_meshNeighbors hst
      (fun i x hx => (hprefix i ω x hx).trans (hsmall i)) ha)
  refine (measure_mono hcover).trans ((measure_iUnion_le A).trans ?_)
  rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro i _
  have hmeas : Measurable (fun ω => ENNReal.ofReal (V i ω ^ 4)) :=
    ENNReal.measurable_ofReal.comp ((hV i).pow_const 4)
  have hden : ENNReal.ofReal (u ^ 4) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hu _))
  exact (meas_ge_le_lintegral_div hmeas.aemeasurable hden ENNReal.ofReal_ne_top).trans
    (ENNReal.div_le_div_right (hmoment i) _)

/-- Every pair at distance less than the mesh width lies in the same cell
or in consecutive cells. The final cell may be shorter than the mesh width. -/
theorem meshNeighbors_or_swap_of_close {m : ℕ} {grid : ℕ → ℝ} (ha : Monotone grid)
    {δ s t : ℝ} {i j : Fin m}
    (hstep : ∀ k : Fin m, k.val + 1 < m → δ ≤ grid (k.val + 1) - grid k)
    (hs : s ∈ Icc (grid i) (grid (i.val + 1)))
    (ht : t ∈ Icc (grid j) (grid (j.val + 1)))
    (hclose : |t - s| < δ) :
    MeshNeighbors (m := m) grid s t ∨ MeshNeighbors (m := m) grid t s := by
  have hgap {p q : Fin m} {x y : ℝ}
      (hx : x ∈ Icc (grid p) (grid (p.val + 1)))
      (hy : y ∈ Icc (grid q) (grid (q.val + 1))) (hxy : |y - x| < δ) :
      q.val ≤ p.val + 1 := by
    by_contra! hfar
    let k : Fin m := ⟨p.val + 1, hfar.trans q.isLt⟩
    have hkq : k.val + 1 ≤ q.val := hfar
    have hδ := hstep k (hkq.trans_lt q.isLt)
    have hleft : x ≤ grid k := hx.2
    have hright : grid (k.val + 1) ≤ y := (ha hkq).trans hy.1
    linarith [le_abs_self (y - x)]
  by_cases hij : i.val ≤ j.val
  · left
    have hji := hgap hs ht hclose
    refine ⟨i, j, hs, ht, ?_⟩
    by_cases h : j.val = i.val
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (by omega)
  · right
    have hij' := hgap ht hs (by rwa [abs_sub_comm])
    exact ⟨j, i, ht, hs, Or.inr (by omega)⟩

/-- Outer-measure bound for all short increments on the covered window.
Each cell except the last must have width at least `δ`. -/
theorem measure_window_oscillation_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} {grid : ℕ → ℝ} (ha : Monotone grid) {W : Set ℝ}
    (hcover : ∀ s ∈ W, ∃ i : Fin m, s ∈ Icc (grid i) (grid (i.val + 1)))
    {δ : ℝ} (hstep : ∀ k : Fin m, k.val + 1 < m → δ ≤ grid (k.val + 1) - grid k)
    {F : Ω → ℝ → ℝ} {V : Fin m → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    (hprefix : ∀ i : Fin m, ∀ ω, ∀ x ∈ Icc (grid i) (grid (i.val + 1)),
      |F ω x - F ω (grid i)| ≤ V i ω)
    (budget : Fin m → ℝ≥0∞)
    (hmoment : ∀ i, (∫⁻ ω, ENNReal.ofReal (V i ω ^ 4) ∂P) ≤ budget i)
    {u : ℝ} (hu : 0 < u) :
    P {ω | ∃ s ∈ W, ∃ t ∈ W, |t - s| < δ ∧ 3 * u < |F ω t - F ω s|} ≤
      ∑ i, budget i / ENNReal.ofReal (u ^ 4) := by
  refine le_trans (measure_mono ?_) (measure_mesh_oscillation_le P ha hV hprefix budget hmoment hu)
  rintro ω ⟨s, hs, t, ht, hclose, hlarge⟩
  obtain ⟨i, hi⟩ := hcover s hs
  obtain ⟨j, hj⟩ := hcover t ht
  rcases meshNeighbors_or_swap_of_close ha hstep hi hj hclose with h | h
  · exact ⟨s, t, h, hlarge⟩
  · exact ⟨t, s, h, by rwa [abs_sub_comm]⟩

#print axioms abs_sub_le_of_meshNeighbors
#print axioms measure_mesh_oscillation_le
#print axioms meshNeighbors_or_swap_of_close
#print axioms measure_window_oscillation_le

end GW.LEANFCLT
