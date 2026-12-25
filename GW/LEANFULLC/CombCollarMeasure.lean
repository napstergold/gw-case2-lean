import GW.LEANFULLC.CombLinkIntegrals
import GW.LEANFULLC.CombGeometry

/-! The finite interval collars in S10.2 have a length bound even
when the enlarged intervals overlap. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

/-- Enlarging each closed interval by `ε` costs at most `2*ε`
per interval in Lebesgue measure. The subtraction is from the full
union, so an overlap between two enlarged intervals costs nothing extra. -/
theorem comb_interval_collar_measure {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    volume ((⋃ j ∈ s, Icc (a j-ε) (b j+ε)) \ (⋃ j ∈ s, Icc (a j) (b j))) ≤
      ENNReal.ofReal (2*ε*s.card) := by
  let I := fun j => Icc (a j-ε) (a j) ∪ Icc (b j) (b j+ε)
  have hsub : ((⋃ j ∈ s, Icc (a j-ε) (b j+ε)) \ (⋃ j ∈ s, Icc (a j) (b j))) ⊆
      ⋃ j ∈ s, I j := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx.1
    apply mem_iUnion₂.mpr
    refine ⟨j,hj,?_⟩
    have hn : x ∉ Icc (a j) (b j) := fun h => hx.2 (mem_iUnion₂.mpr ⟨j,hj,h⟩)
    rcases lt_or_ge x (a j) with h | h
    · exact Or.inl ⟨hxj.1,h.le⟩
    · exact Or.inr ⟨le_of_not_ge (fun hh => hn ⟨h,hh⟩), hxj.2⟩
  have hlen (j : ι) : volume (I j) ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := by
    refine (measure_union_le _ _).trans_eq ?_
    rw [Real.volume_Icc,Real.volume_Icc,
      show a j-(a j-ε) = ε by ring, show b j+ε-b j = ε by ring]
  calc
    _ ≤ volume (⋃ j ∈ s, I j) := measure_mono hsub
    _ ≤ ∑ j ∈ s, volume (I j) := measure_biUnion_finset_le s I
    _ ≤ ∑ _j ∈ s, (ENNReal.ofReal ε + ENNReal.ofReal ε) := Finset.sum_le_sum fun j _ => hlen j
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_add hε hε,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

#print axioms comb_interval_collar_measure

/-- Under the resolution cutoff in S10.2, the old stages have
`O(n^.002)` cells and each old strip has width at least a fixed
multiple of `n^(-.002)`. -/
theorem comb_old_stage_cells_and_widths {D : CombDesign} (h : D.allowed)
    (s : Finset ℕ) {N : ℝ} (hN : 0 < N)
    (hold : ∀ j ∈ s, (D.n j : ℝ) ≤ N^(6/1000 : ℝ)) :
    let A := (4*D.lambda)^(2/3 : ℝ)
    let B := N^(1/500 : ℝ)
    (∑ j ∈ s, (D.cells j : ℝ)) ≤ B/(8*A) ∧
      ∀ j ∈ s, D.theta*A/(16*B) ≤ D.stripWidth j := by
  intro A B
  have hlam : 0 < D.lambda := by linarith only [h.1]
  have hθ : 0 ≤ D.theta := h.2.2.1.le
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hsize (j : ℕ) (hj : j ∈ s) : (D.n j : ℝ)^(1/3 : ℝ) ≤ B := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) (hold j hj) (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq
    rw [← Real.rpow_mul hN.le, show (6/1000:ℝ)*(1/3) = 1/500 by norm_num]
  have hcount (j : ℕ) (hj : j ∈ s) : (D.cells j : ℝ) ≤ D.a j * B / A :=
    (comb_cells_rounded h j).2.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hsize j hj) (comb_stage_positive h j).1.le) hA.le)
  constructor
  · have ⟨hsa,ha⟩ := comb_mass_summable h
    have hsum : (∑ j ∈ s, D.a j) ≤ (1/8:ℝ) :=
      (hsa.sum_le_tsum s (fun j _ => (comb_stage_positive h j).1.le)).trans ha
    calc
      _ ≤ ∑ j ∈ s, D.a j * B / A := Finset.sum_le_sum hcount
      _ = (B/A) * ∑ j ∈ s, D.a j := by rw [Finset.mul_sum]; congr 1; funext j; ring
      _ ≤ (B/A)*(1/8) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B/(8*A) := by ring
  · intro j hj
    have hK : 0 < (D.cells j : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : (0:ℕ) < 4) (comb_cells_rounded h j).1
    have hprod : A*(D.cells j : ℝ) ≤ D.a j*B := by
      simpa only [mul_comm A] using (le_div_iff₀ hA).1 (hcount j hj)
    have hratio : A/B ≤ D.a j/(D.cells j : ℝ) := (div_le_div_iff₀ hB hK).2 hprod
    calc
      _ = (D.theta/16)*(A/B) := by ring
      _ ≤ (D.theta/16)*(D.a j/(D.cells j : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by unfold CombDesign.stripWidth CombDesign.spacing CombDesign.length; ring

#print axioms comb_old_stage_cells_and_widths

end GW.LEANFULLC
