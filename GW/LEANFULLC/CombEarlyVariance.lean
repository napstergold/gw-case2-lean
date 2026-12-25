import Mathlib.Probability.Variance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.ModEq

/-! A variance bound for truncated cell sums. Partitioning the cells
into classes of pairwise independent sums allows overlap across classes. -/

open MeasureTheory ProbabilityTheory Finset

namespace GW.LEANFULLC

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem variance_sum_bound (J : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ J, MemLp (X i) 2 μ) :
    variance (∑ i ∈ J, X i) μ ≤ (J.card : ℝ)*∑ i ∈ J, variance (X i) μ := by
  let Y (i : ι) (w : Ω) := X i w - ∫ x, X i x ∂μ
  have hY i (hi : i ∈ J) : MemLp (Y i) 2 μ := (hX i hi).sub (memLp_const _)
  have hsum := memLp_finset_sum' J hX
  have hYsum := memLp_finset_sum' J hY
  have hm (w : Ω) : (∑ i ∈ J, X i) w - (∫ x, (∑ i ∈ J, X i) x ∂μ) =
      ∑ i ∈ J, Y i w := by
    simp only [sum_apply, Y, sum_sub_distrib]
    rw [integral_finset_sum _ (fun i hi => (hX i hi).integrable one_le_two)]
  rw [variance_eq_integral hsum.aestronglyMeasurable.aemeasurable]
  simp only [hm]
  have hInt : Integrable (fun w => (∑ i ∈ J, Y i w)^2) μ := by
    simpa only [sum_apply] using hYsum.integrable_sq
  have hSq i (hi : i ∈ J) : Integrable (fun w => (Y i w)^2) μ := (hY i hi).integrable_sq
  have hBig : Integrable (fun w => (J.card:ℝ)*∑ i ∈ J, (Y i w)^2) μ :=
    (integrable_finset_sum J hSq).const_mul _
  calc
    _ ≤ ∫ w, (J.card:ℝ)*∑ i ∈ J, (Y i w)^2 ∂μ :=
      integral_mono hInt hBig fun w => sq_sum_le_card_mul_sum_sq
    _ = _ := by
      rw [integral_const_mul, integral_finset_sum J hSq]
      congr 1
      apply sum_congr rfl
      intro i hi
      exact (variance_eq_integral (hX i hi).aestronglyMeasurable.aemeasurable).symm

/-- Independence inside each class suffices. The number of classes
multiplies the sum of the individual variances. -/
theorem comb_early_variance_by_classes (J : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ J, MemLp (X i) 2 μ) {B : ℕ} (color : ι → Fin B)
    (hind : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → color i = color j → IndepFun (X i) (X j) μ) :
    variance (∑ i ∈ J, X i) μ ≤ (B:ℝ)*∑ i ∈ J, variance (X i) μ := by
  classical
  let cell (b : Fin B) := J.filter (fun i => color i = b)
  let S b := ∑ i ∈ cell b, X i
  have hS b : MemLp (S b) 2 μ := memLp_finset_sum' _ fun i hi => hX i (mem_filter.1 hi).1
  have hV b : variance (S b) μ = ∑ i ∈ cell b, variance (X i) μ := by
    apply IndepFun.variance_sum (fun i hi => hX i (mem_filter.1 hi).1)
    intro i hi j hj hij
    obtain ⟨hi',hic⟩ := mem_filter.1 hi
    obtain ⟨hj',hjc⟩ := mem_filter.1 hj
    exact hind i hi' j hj' hij (hic.trans hjc.symm)
  have heq : (∑ b : Fin B, S b) = ∑ i ∈ J, X i :=
    sum_fiberwise_of_maps_to (fun i _ => mem_univ (color i)) X
  have hvar : (∑ b : Fin B, ∑ i ∈ cell b, variance (X i) μ) = ∑ i ∈ J, variance (X i) μ :=
    sum_fiberwise_of_maps_to (fun i _ => mem_univ (color i)) (fun i => variance (X i) μ)
  rw [← heq]
  have hh := variance_sum_bound (univ : Finset (Fin B)) S (fun b _ => hS b)
  simpa only [card_univ,Fintype.card_fin,hV,hvar] using hh

/-- If variables at least `B` places apart are independent, sort
them into residue classes modulo `B`. -/
theorem comb_early_variance_by_distance (J : Finset ℕ) (X : ℕ → Ω → ℝ)
    (hX : ∀ i ∈ J, MemLp (X i) 2 μ) {B : ℕ} (hB : 0 < B)
    (hind : ∀ i ∈ J, ∀ j ∈ J, i+B ≤ j → IndepFun (X i) (X j) μ) :
    variance (∑ i ∈ J, X i) μ ≤ (B:ℝ)*∑ i ∈ J, variance (X i) μ := by
  apply comb_early_variance_by_classes J X hX (fun i => ⟨i % B,Nat.mod_lt _ hB⟩)
  intro i hi j hj hne hcolor
  have hmod : i ≡ j [MOD B] := congrArg Fin.val hcolor
  rcases lt_or_gt_of_ne hne with hij | hij
  · have hd := (Nat.modEq_iff_dvd' hij.le).1 hmod
    exact hind i hi j hj (by have := Nat.le_of_dvd (by omega : 0 < j-i) hd; omega)
  · have hd := (Nat.modEq_iff_dvd' hij.le).1 hmod.symm
    exact (hind j hj i hi (by have := Nat.le_of_dvd (by omega : 0 < i-j) hd; omega)).symm

#print axioms comb_early_variance_by_classes
#print axioms comb_early_variance_by_distance

end GW.LEANFULLC
