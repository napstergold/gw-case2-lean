import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Half-open cut brackets with a quadratic count in the number of cells. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANM1

/-- Both cuts can be rounded with only `(N+1)^2` choices. The disagreement
is contained in two half-open mesh cells, even when the inward slab is empty. -/
theorem moving_cut_grid {a Δ s t : ℝ} {N : ℕ} (hΔ : 0 < Δ)
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ a + N * Δ) :
    ∃ j : Fin (N+1) × Fin (N+1),
    let l₀ := a + (j.1 : ℕ) * Δ
    let l₁ := l₀ + Δ
    let u₀ := a + (j.2 : ℕ) * Δ
    let u₁ := u₀ + Δ
    Ioc l₁ u₀ ⊆ Ioc s t ∧ Ioc s t ⊆ Ioc l₀ u₁ ∧
      Ioc l₀ u₁ \ Ioc l₁ u₀ ⊆ Ioc l₀ l₁ ∪ Ioc u₀ u₁ := by
  have hs' : 0 ≤ (s-a)/Δ := div_nonneg (sub_nonneg.mpr hs) hΔ.le
  have ht' : 0 ≤ (t-a)/Δ :=
    div_nonneg (sub_nonneg.mpr (hs.trans hst)) hΔ.le
  have bound (x : ℝ) (hx : x ≤ a + N * Δ) : ⌊(x-a)/Δ⌋₊ < N+1 := by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    exact (div_le_iff₀ hΔ).2 (by linarith)
  refine ⟨(⟨_, bound s (hst.trans ht)⟩, ⟨_, bound t ht⟩), ?_⟩
  have round (x : ℝ) (hx : 0 ≤ (x-a)/Δ) :
      a + (⌊(x-a)/Δ⌋₊ : ℝ) * Δ ≤ x ∧
        x < a + (⌊(x-a)/Δ⌋₊ : ℝ) * Δ + Δ := by
    have hl := (le_div_iff₀ hΔ).1 (Nat.floor_le hx)
    have hu := (div_lt_iff₀ hΔ).1 (Nat.lt_floor_add_one ((x-a)/Δ))
    constructor
    · linarith
    · linarith
  obtain ⟨hls, hsu⟩ := round s hs'
  obtain ⟨hlt, htu⟩ := round t ht'
  dsimp
  refine ⟨fun x hx => ⟨hsu.trans hx.1, hx.2.trans hlt⟩,
    fun x hx => ⟨hls.trans_lt hx.1, hx.2.trans htu.le⟩, ?_⟩
  intro x hx
  by_cases hxl : x ≤ a + (⌊(s-a)/Δ⌋₊ : ℝ) * Δ + Δ
  · exact Or.inl ⟨hx.1.1, hxl⟩
  · have hxu : a + (⌊(t-a)/Δ⌋₊ : ℝ) * Δ < x :=
      not_le.mp fun h => hx.2 ⟨lt_of_not_ge hxl, h⟩
    exact Or.inr ⟨hxu, hx.1.2⟩

/-- The measure of a disagreement set under a bounded local density. -/
theorem cut_disagreement_mass (P : Measure ℝ) {C : ℝ≥0∞} {Δ a b : ℝ}
    (hle : P ≤ C • volume) :
    P (Ioc a (a+Δ) ∪ Ioc b (b+Δ)) ≤ C * ENNReal.ofReal Δ + C * ENNReal.ofReal Δ := by
  refine (measure_union_le _ _).trans (add_le_add (hle _) (hle _)) |>.trans_eq ?_
  simp [Measure.smul_apply, smul_eq_mul, Real.volume_Ioc]

/-- Choose a finite mesh that spends at most half the squared radius on
the two uncertain strips. The remaining half is available for the score. -/
theorem moving_cut_mesh {L C δ : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ (N : ℕ) (Δ : ℝ), 0 < Δ ∧ (N : ℝ) * Δ = L ∧
      4 * C * Δ ≤ δ^2 / 2 ∧ (N : ℝ) + 1 ≤ 8 * C * L / δ^2 + 3 := by
  let x := 8 * C * L / δ^2
  let N := ⌈x⌉₊ + 1
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hxN : x ≤ (N : ℝ) :=
    (Nat.le_ceil x).trans (by simp [N])
  refine ⟨N, L/N, div_pos hL hN, ?_, ?_, ?_⟩
  · field_simp
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hN).2
    have h := (div_le_iff₀ (sq_pos_of_pos hδ)).1 hxN
    change 8 * C * L ≤ (N : ℝ) * δ^2 at h
    nlinarith
  · have h := Nat.ceil_lt_add_one hx
    dsimp [x, N] at *
    push_cast
    linarith

#print axioms moving_cut_grid
#print axioms cut_disagreement_mass
#print axioms moving_cut_mesh

end GW.LEANM1
