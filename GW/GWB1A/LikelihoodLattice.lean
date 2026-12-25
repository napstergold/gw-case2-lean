import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GW.GWB1A

/-- Sorting both endpoints increases the product of their gaps by the two
possible strict-crossing penalties. -/
theorem sorted_gap_product (a₀ a₁ b₀ b₁ : ℝ) :
    (max a₁ b₁ - max a₀ b₀) * (min a₁ b₁ - min a₀ b₀) =
      (a₁ - a₀) * (b₁ - b₀) +
        max (a₀ - b₀) 0 * max (b₁ - a₁) 0 +
        max (b₀ - a₀) 0 * max (a₁ - b₁) 0 := by
  rcases le_total a₀ b₀ with h₀ | h₀ <;> rcases le_total a₁ b₁ with h₁ | h₁ <;>
    simp [max_eq_right, max_eq_left, min_eq_right, min_eq_left, h₀, h₁,
      sub_nonpos.mpr, sub_nonneg.mpr] <;> ring

/-- Each realized mark contributes the increment between the two ends of
its censoring cell, using fixed sentinel levels for unbounded cells. -/
noncomputable def likelihood {ι κ : Type*} (s : Finset κ) (l u : κ → ι) (f : ι → ℝ) : ℝ :=
  ∏ i ∈ s, (f (u i) - f (l i))

/-- Monotone vectors agreeing with a prescribed exterior on `fixed`. -/
def feasible {ι : Type*} [Preorder ι] (fixed : Set ι) (b f : ι → ℝ) : Prop :=
  Monotone f ∧ Set.EqOn f b fixed

def maximizes {ι κ : Type*} [Preorder ι] (s : Finset κ) (l u : κ → ι)
    (fixed : Set ι) (b f : ι → ℝ) : Prop :=
  feasible fixed b f ∧ ∀ x, feasible fixed b x → likelihood s l u x ≤ likelihood s l u f

private theorem maximizes_of_paired_gain {ι κ : Type*} [Preorder ι]
    {s : Finset κ} {l u : κ → ι} {fixed : Set ι} {a b f g f' g' : ι → ℝ}
    (hf : maximizes s l u fixed a f) (hg : maximizes s l u fixed b g)
    (hf' : feasible fixed a f') (hg' : feasible fixed b g')
    (horder : ∀ i ∈ s, l i ≤ u i)
    (hpf : ∀ i ∈ s, 0 < f (u i) - f (l i))
    (hpg : ∀ i ∈ s, 0 < g (u i) - g (l i))
    (hprod : likelihood s l u f * likelihood s l u g ≤
      likelihood s l u f' * likelihood s l u g') :
    maximizes s l u fixed a f' ∧ maximizes s l u fixed b g' := by
  have hfl : 0 < likelihood s l u f := Finset.prod_pos hpf
  have hgl : 0 < likelihood s l u g := Finset.prod_pos hpg
  have hf'l : 0 ≤ likelihood s l u f' :=
    Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hf'.1 (horder i hi))
  have hg'l : 0 ≤ likelihood s l u g' :=
    Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hg'.1 (horder i hi))
  have hfle : likelihood s l u f ≤ likelihood s l u f' :=
    le_of_mul_le_mul_right (hprod.trans (mul_le_mul_of_nonneg_left (hg.2 g' hg') hf'l)) hgl
  have hgle : likelihood s l u g ≤ likelihood s l u g' :=
    le_of_mul_le_mul_left (hprod.trans (mul_le_mul_of_nonneg_right (hf.2 f' hf') hg'l)) hfl
  exact ⟨⟨hf', fun x hx => (hf.2 x hx).trans hfle⟩, ⟨hg', fun x hx => (hg.2 x hx).trans hgle⟩⟩

/-- Shifted sorting preserves each conditional maximizing fibre. At equality,
an observed edge cannot strictly cross the comparison level. -/
theorem paired_maximizers {ι κ : Type*} [Preorder ι]
    {s : Finset κ} {l u : κ → ι} {fixed : Set ι} {a b f g : ι → ℝ} {d : ℝ}
    (hf : maximizes s l u fixed a f) (hg : maximizes s l u fixed b g)
    (hbound : ∀ i ∈ fixed, b i - d ≤ a i)
    (horder : ∀ i ∈ s, l i ≤ u i)
    (hpf : ∀ i ∈ s, 0 < f (u i) - f (l i))
    (hpg : ∀ i ∈ s, 0 < g (u i) - g (l i)) :
    let f' := fun i => max (f i) (g i - d)
    let g' := fun i => min (f i + d) (g i)
    maximizes s l u fixed a f' ∧ maximizes s l u fixed b g' ∧
      ∀ i ∈ s, (g (l i) - d - f (l i)) * (g (u i) - d - f (u i)) ≥ 0 := by
  dsimp only
  let f' := fun i => max (f i) (g i - d)
  let g' := fun i => min (f i + d) (g i)
  have hf' : feasible fixed a f' := by
    refine ⟨fun _ _ hij => max_le_max (hf.1.1 hij) (sub_le_sub_right (hg.1.1 hij) d), ?_⟩
    intro i hi
    exact max_eq_left (by rw [hf.1.2 hi, hg.1.2 hi]; exact hbound i hi) |>.trans (hf.1.2 hi)
  have hg' : feasible fixed b g' := by
    refine ⟨fun _ _ hij => min_le_min (add_le_add_right (hf.1.1 hij) d) (hg.1.1 hij), ?_⟩
    intro i hi
    exact min_eq_right (by rw [hf.1.2 hi, hg.1.2 hi]; exact sub_le_iff_le_add.mp (hbound i hi))
      |>.trans (hg.1.2 hi)
  let p := fun (x : ι → ℝ) i => x (u i) - x (l i)
  have hedge (i : κ) :
      p f' i * p g' i = p f i * p g i +
        max (f (l i) - (g (l i) - d)) 0 * max (g (u i) - d - f (u i)) 0 +
        max (g (l i) - d - f (l i)) 0 * max (f (u i) - (g (u i) - d)) 0 := by
    have hshift (j : ι) : g' j = min (f j) (g j - d) + d := by
      dsimp [g']
      rw [← min_add_add_right, sub_add_cancel]
    dsimp [p]
    rw [hshift, hshift, add_sub_add_right_eq_sub]
    simpa only [f', sub_sub_sub_cancel_right] using
      sorted_gap_product (f (l i)) (f (u i)) (g (l i) - d) (g (u i) - d)
  have hgain (i : κ) : p f i * p g i ≤ p f' i * p g' i := by
    rw [hedge]
    linarith only [mul_nonneg (le_max_right (f (l i) - (g (l i) - d)) 0)
        (le_max_right (g (u i) - d - f (u i)) 0),
      mul_nonneg (le_max_right (g (l i) - d - f (l i)) 0)
        (le_max_right (f (u i) - (g (u i) - d)) 0)]
  have hpos (i : κ) (hi : i ∈ s) : 0 < p f i * p g i := mul_pos (hpf i hi) (hpg i hi)
  have hprod : likelihood s l u f * likelihood s l u g ≤
      likelihood s l u f' * likelihood s l u g' := by
    unfold likelihood
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i hi => (hpos i hi).le) (fun i _ => hgain i)
  obtain ⟨hfmax, hgmax⟩ := maximizes_of_paired_gain hf hg hf' hg' horder hpf hpg hprod
  have hfeq := le_antisymm (hf.2 f' hf') (hfmax.2 f hf.1)
  have hgeq := le_antisymm (hg.2 g' hg') (hgmax.2 g hg.1)
  refine ⟨hfmax, hgmax, ?_⟩
  intro i hi
  by_contra! hcross
  have hlt : p f i * p g i < p f' i * p g' i := by
    rw [hedge]
    rcases (mul_neg_iff.mp hcross) with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · have h := mul_pos (lt_of_lt_of_le hl (le_max_left _ 0))
        (lt_of_lt_of_le (show 0 < f (u i) - (g (u i) - d) by linarith) (le_max_left _ 0))
      linarith only [h, mul_nonneg (le_max_right (f (l i) - (g (l i) - d)) 0)
        (le_max_right (g (u i) - d - f (u i)) 0)]
    · have h := mul_pos
        (lt_of_lt_of_le (show 0 < f (l i) - (g (l i) - d) by linarith) (le_max_left _ 0))
        (lt_of_lt_of_le hu (le_max_left _ 0))
      linarith only [h, mul_nonneg (le_max_right (g (l i) - d - f (l i)) 0)
        (le_max_right (f (u i) - (g (u i) - d)) 0)]
  have hstrict := Finset.prod_lt_prod hpos (fun j _ => hgain j) ⟨i, hi, hlt⟩
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hstrict
  change likelihood s l u f * likelihood s l u g <
    likelihood s l u f' * likelihood s l u g' at hstrict
  rw [hfeq, hgeq] at hstrict
  exact (lt_irrefl _) hstrict

/-- The extremal fits for one exterior bound every maximizer for a second
exterior within the given uniform discrepancy. -/
theorem extremal_sandwich {ι κ : Type*} [Preorder ι]
    {s : Finset κ} {l u : κ → ι} {fixed : Set ι} {a b least greatest g : ι → ℝ}
    {d : ℝ} (hlo : maximizes s l u fixed a least) (hhi : maximizes s l u fixed a greatest)
    (hg : maximizes s l u fixed b g)
    (hleast : ∀ x, maximizes s l u fixed a x → ∀ i, least i ≤ x i)
    (hgreatest : ∀ x, maximizes s l u fixed a x → ∀ i, x i ≤ greatest i)
    (hbelow : ∀ i ∈ fixed, a i - d ≤ b i) (habove : ∀ i ∈ fixed, b i - d ≤ a i)
    (horder : ∀ i ∈ s, l i ≤ u i)
    (hplo : ∀ i ∈ s, 0 < least (u i) - least (l i))
    (hphi : ∀ i ∈ s, 0 < greatest (u i) - greatest (l i))
    (hpg : ∀ i ∈ s, 0 < g (u i) - g (l i)) (i : ι) :
    least i - d ≤ g i ∧ g i ≤ greatest i + d := by
  have hupper := (paired_maximizers hhi hg habove horder hphi hpg).1
  have hlower := (paired_maximizers hg hlo hbelow horder hpg hplo).2.1
  exact ⟨sub_le_iff_le_add.mpr
      ((hleast _ hlower i).trans (min_le_left _ _)),
    sub_le_iff_le_add.mp
      ((le_max_right _ _).trans (hgreatest _ hupper i))⟩

/-- A set closed under overlapping excursions and observed edges can be
exchanged without changing either maximizing likelihood, provided it misses
the frozen coordinates. A connected component of the excursion graph is
such a set. -/
theorem local_exchange_maximizers {ι κ : Type*} [Preorder ι]
    {s : Finset κ} {l u : κ → ι} {fixed C : Set ι} {a b f g : ι → ℝ} {d : ℝ}
    (hf : maximizes s l u fixed a f) (hg : maximizes s l u fixed b g)
    (hmiss : ∀ i ∈ fixed, i ∉ C) (hC : ∀ i ∈ C, f i < g i - d)
    (hoverlap : ∀ ⦃i j⦄, i ≤ j → f j < g i - d → (i ∈ C ↔ j ∈ C))
    (hedges : ∀ i ∈ s, f (l i) < g (l i) - d → f (u i) < g (u i) - d →
      (l i ∈ C ↔ u i ∈ C))
    (horder : ∀ i ∈ s, l i ≤ u i)
    (hpf : ∀ i ∈ s, 0 < f (u i) - f (l i))
    (hpg : ∀ i ∈ s, 0 < g (u i) - g (l i)) :
    ∃ f' g', maximizes s l u fixed a f' ∧ maximizes s l u fixed b g' ∧
      ∀ i ∈ C, f' i = g i - d ∧ g' i = f i + d := by
  classical
  let f' := fun i => if i ∈ C then g i - d else f i
  let g' := fun i => if i ∈ C then f i + d else g i
  have hf' : feasible fixed a f' := by
    constructor
    · intro i j hij
      by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> simp only [f', hi, hj, if_true, if_false]
      · exact sub_le_sub_right (hg.1.1 hij) d
      · exact le_of_not_gt fun h => hj ((hoverlap hij h).mp hi)
      · exact (hf.1.1 hij).trans (hC j hj).le
      · exact hf.1.1 hij
    · intro i hi
      simp [f', hmiss i hi, hf.1.2 hi]
  have hg' : feasible fixed b g' := by
    constructor
    · intro i j hij
      by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> simp only [g', hi, hj, if_true, if_false]
      · exact add_le_add_right (hf.1.1 hij) d
      · exact (lt_sub_iff_add_lt.mp (hC i hi)).le.trans (hg.1.1 hij)
      · apply sub_le_iff_le_add.mp
        exact le_of_not_gt fun h => hi ((hoverlap hij h).mpr hj)
      · exact hg.1.1 hij
    · intro i hi
      simp [g', hmiss i hi, hg.1.2 hi]
  have hprod : likelihood s l u f * likelihood s l u g ≤
      likelihood s l u f' * likelihood s l u g' := by
    unfold likelihood
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun i hi => mul_nonneg (hpf i hi).le (hpg i hi).le)
    intro i hi
    by_cases hl : l i ∈ C <;> by_cases hu : u i ∈ C <;>
      simp only [f', g', hl, hu, if_true, if_false]
    · simp [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, mul_comm]
    · have hstay : g (u i) - d ≤ f (u i) :=
        le_of_not_gt fun h => hu ((hedges i hi (hC _ hl) h).mp hl)
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hC _ hl).le) (sub_nonneg.mpr hstay)]
    · have hstay : g (l i) - d ≤ f (l i) :=
        le_of_not_gt fun h => hl ((hedges i hi h (hC _ hu)).mpr hu)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hstay) (sub_nonneg.mpr (hC _ hu).le)]
    · exact le_rfl
  obtain ⟨hfmax, hgmax⟩ := maximizes_of_paired_gain hf hg hf' hg' horder hpf hpg hprod
  exact ⟨f', g', hfmax, hgmax, fun i hi => by simp [f', g', hi]⟩

#print axioms sorted_gap_product
#print axioms paired_maximizers
#print axioms extremal_sandwich
#print axioms local_exchange_maximizers

end GW.GWB1A
