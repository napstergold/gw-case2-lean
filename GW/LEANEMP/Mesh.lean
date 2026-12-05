import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.Interval.Set.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The four strips that cover the discrepancy between the inward and outward mesh
approximations, independently of the edge convention of the original rectangle. -/

namespace GW.LEANEMP

open Set

theorem mesh_card_bound (n marks : ℕ) :
    Fintype.card (Fin marks × ((Fin (n ^ 4 + 1) × Fin (n ^ 4 + 1)) ×
      (Fin (n ^ 4 + 1) × Fin (n ^ 4 + 1)))) ≤ marks * (n + 1) ^ 16 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  have h : n ^ 4 + 1 ≤ (n + 1) ^ 4 := calc
    _ ≤ (n ^ 4 + 1) + (4 * n ^ 3 + 6 * n ^ 2 + 4 * n) := Nat.le_add_right _ _
    _ = _ := by ring
  calc
    _ = marks * (n ^ 4 + 1) ^ 4 := by ring
    _ ≤ marks * ((n + 1) ^ 4) ^ 4 := by gcongr
    _ = _ := by rw [← pow_mul]

theorem mesh_round_coordinate {m : ℕ} (hm : 0 < m) (x : ℝ) :
    let a := (⌊(m : ℝ) * x⌋ : ℝ) / m
    let b := (⌈(m : ℝ) * x⌉ : ℝ) / m
    a ≤ x ∧ x ≤ b ∧ b - a ≤ 2 / m := by
  dsimp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨(div_le_iff₀ hm').2 ?_, (le_div_iff₀ hm').2 ?_, ?_⟩
  · simpa [mul_comm] using Int.floor_le ((m : ℝ) * x)
  · simpa [mul_comm] using Int.le_ceil ((m : ℝ) * x)
  · rw [← sub_div, div_le_div_iff_of_pos_right hm']
    linarith [Int.lt_floor_add_one ((m : ℝ) * x), Int.ceil_lt_add_one ((m : ℝ) * x)]

theorem rectangle_round_sandwich
    {a b c d al au bl bu cl cu dl du : ℝ} {R : Set (ℝ × ℝ)}
    (ha : al ≤ a ∧ a ≤ au) (hb : bl ≤ b ∧ b ≤ bu)
    (hc : cl ≤ c ∧ c ≤ cu) (hd : dl ≤ d ∧ d ≤ du)
    (hR₁ : Ioo a b ×ˢ Ioo c d ⊆ R) (hR₂ : R ⊆ Icc a b ×ˢ Icc c d) :
    Ioo au bl ×ˢ Ioo cu dl ⊆ R ∧ R ⊆ Icc al bu ×ˢ Icc cl du := by
  constructor
  · intro z hz
    exact hR₁ ⟨⟨ha.2.trans_lt hz.1.1, hz.1.2.trans_le hb.1⟩,
      ⟨hc.2.trans_lt hz.2.1, hz.2.2.trans_le hd.1⟩⟩
  · intro z hz
    obtain ⟨⟨hz₁, hz₂⟩, hz₃, hz₄⟩ := hR₂ hz
    exact ⟨⟨ha.1.trans hz₁, hz₂.trans hb.2⟩, ⟨hc.1.trans hz₃, hz₄.trans hd.2⟩⟩

theorem rectangle_round_strips {al au bl bu cl cu dl du : ℝ} :
    (Icc al bu ×ˢ Icc cl du) \ (Ioo au bl ×ˢ Ioo cu dl) ⊆
      ((Icc al au ×ˢ (univ : Set ℝ)) ∪ (Icc bl bu ×ˢ (univ : Set ℝ))) ∪
      (((univ : Set ℝ) ×ˢ Icc cl cu) ∪ ((univ : Set ℝ) ×ˢ Icc dl du)) := by
  intro z hz
  obtain ⟨⟨⟨hal, hbu⟩, hcl, hdu⟩, hnot⟩ := hz
  by_cases hau : z.1 ≤ au
  · exact Or.inl (Or.inl ⟨⟨hal, hau⟩, mem_univ _⟩)
  by_cases hbl : bl ≤ z.1
  · exact Or.inl (Or.inr ⟨⟨hbl, hbu⟩, mem_univ _⟩)
  by_cases hcu : z.2 ≤ cu
  · exact Or.inr (Or.inl ⟨mem_univ _, hcl, hcu⟩)
  by_cases hdl : dl ≤ z.2
  · exact Or.inr (Or.inr ⟨mem_univ _, hdl, hdu⟩)
  exact (hnot ⟨⟨lt_of_not_ge hau, lt_of_not_ge hbl⟩,
    ⟨lt_of_not_ge hcu, lt_of_not_ge hdl⟩⟩).elim

open MeasureTheory

/-- Bounded coordinate marginals turn the four-strip cover into a mass gap.
The statement also applies to the subprobability measure of a single mark. -/
theorem rectangle_round_mass {P : Measure (ℝ × ℝ)} [IsFiniteMeasure P]
    {al au bl bu cl cu dl du C δ : ℝ} (hC : 0 ≤ C)
    (hx : ∀ a b : ℝ, a ≤ b → P.real (Icc a b ×ˢ (univ : Set ℝ)) ≤ C * (b - a))
    (hy : ∀ a b : ℝ, a ≤ b → P.real ((univ : Set ℝ) ×ˢ Icc a b) ≤ C * (b - a))
    (ha : al ≤ au) (hb : bl ≤ bu) (hc : cl ≤ cu) (hd : dl ≤ du)
    (ha' : au - al ≤ δ) (hb' : bu - bl ≤ δ) (hc' : cu - cl ≤ δ) (hd' : du - dl ≤ δ) :
    P.real (Icc al bu ×ˢ Icc cl du) - P.real (Ioo au bl ×ˢ Ioo cu dl) ≤ 4 * C * δ := by
  have hsub : Ioo au bl ×ˢ Ioo cu dl ⊆ Icc al bu ×ˢ Icc cl du :=
    (rectangle_round_sandwich ⟨ha, le_rfl⟩ ⟨le_rfl, hb⟩ ⟨hc, le_rfl⟩ ⟨le_rfl, hd⟩
      (Subset.rfl : Ioo au bl ×ˢ Ioo cu dl ⊆ _) (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).2
  rw [← measureReal_diff hsub (measurableSet_Ioo.prod measurableSet_Ioo)]
  let A := Icc al au ×ˢ (univ : Set ℝ)
  let B := Icc bl bu ×ˢ (univ : Set ℝ)
  let D := (univ : Set ℝ) ×ˢ Icc cl cu
  let E := (univ : Set ℝ) ×ˢ Icc dl du
  calc
    _ ≤ P.real ((A ∪ B) ∪ (D ∪ E)) := measureReal_mono rectangle_round_strips
    _ ≤ P.real (A ∪ B) + P.real (D ∪ E) := measureReal_union_le _ _
    _ ≤ (P.real A + P.real B) + (P.real D + P.real E) :=
      add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
    _ ≤ _ := by
      have hA := (hx al au ha).trans (mul_le_mul_of_nonneg_left ha' hC)
      have hB := (hx bl bu hb).trans (mul_le_mul_of_nonneg_left hb' hC)
      have hD := (hy cl cu hc).trans (mul_le_mul_of_nonneg_left hc' hC)
      have hE := (hy dl du hd).trans (mul_le_mul_of_nonneg_left hd' hC)
      change P.real A ≤ _ at hA
      change P.real B ≤ _ at hB
      change P.real D ≤ _ at hD
      change P.real E ≤ _ at hE
      linarith only [hA, hB, hD, hE]

end GW.LEANEMP
