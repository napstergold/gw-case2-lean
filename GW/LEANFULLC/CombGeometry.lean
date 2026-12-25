import GW.LEANFULLC.Statement
import Mathlib.Analysis.SpecificLimits.Basic

/-! Cell and strip geometry of the fixed design in S10.1. -/

open Set
open scoped BigOperators

namespace GW.LEANFULLC

theorem comb_stage_positive {D : CombDesign} (h : D.allowed) (j : ℕ) :
    0 < D.a j ∧ 0 < D.n j := by
  obtain ⟨hlam,_,_,_,_,_,_,_,_,_,_,hseq,_⟩ := h
  obtain ⟨ha,_,_,_,_,hsize⟩ := hseq j
  have ha₀ := (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (D.n j)) _).trans ha
  have hlam₀ : 0 < D.lambda := by linarith
  have hlampow : 0 < (4*D.lambda)^(2/3:ℝ) := by positivity
  have hprod := (le_div_iff₀ hlampow).mp hsize
  have hpos : 0 < D.a j*(D.n j:ℝ)^(1/3:ℝ) := by linarith
  refine ⟨pos_of_mul_pos_left hpos (Real.rpow_nonneg (Nat.cast_nonneg _) _), ?_⟩
  by_contra hn
  have hn₀ : D.n j = 0 := Nat.eq_zero_of_not_pos hn
  rw [hn₀, Nat.cast_zero, Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0), mul_zero] at hpos
  exact (lt_irrefl 0) hpos

private theorem comb_cells_formula {D : CombDesign} (h : D.allowed) (j : ℕ) :
    D.cells j = ⌊D.a j*(D.n j : ℝ)^(1/3:ℝ)/(4*D.lambda)^(2/3:ℝ)⌋₊ := by
  have ⟨ha,hn⟩ := comb_stage_positive h j
  have hlam : 0 ≤ D.lambda := by linarith [h.1]
  unfold CombDesign.cells CombDesign.length
  congr 1
  rw [div_div, Real.div_rpow ha.le (mul_nonneg (by norm_num) hlam),
    Real.mul_rpow (Nat.cast_nonneg _) ha.le, div_mul_eq_mul_div]
  have hp : (D.a j)^(2/3:ℝ)*(D.a j)^(1/3:ℝ) = D.a j := by
    rw [← Real.rpow_add ha,show (2/3:ℝ)+1/3 = 1 by norm_num,Real.rpow_one]
  rw [show D.a j^(2/3:ℝ)*((D.n j : ℝ)^(1/3:ℝ)*D.a j^(1/3:ℝ)) =
    (D.a j^(2/3:ℝ)*D.a j^(1/3:ℝ))*(D.n j : ℝ)^(1/3:ℝ) by ring,hp]

/-- The rounding preserves positive cells and at least three quarters
of the unfloored count. -/
theorem comb_cells_rounded {D : CombDesign} (h : D.allowed) (j : ℕ) :
    let q := D.a j*(D.n j : ℝ)^(1/3:ℝ)/(4*D.lambda)^(2/3:ℝ)
    4 ≤ D.cells j ∧ 3*q/4 ≤ (D.cells j : ℝ) ∧ (D.cells j : ℝ) ≤ q := by
  intro q
  have hh := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hseq,_⟩ := hh
  have hq : 4 ≤ q := (hseq j).2.2.2.2.2
  have heq : D.cells j = ⌊q⌋₊ := comb_cells_formula h j
  rw [heq]
  exact ⟨(Nat.le_floor_iff' (by decide : (4:ℕ) ≠ 0)).2 (by exact_mod_cast hq),
    by linarith only [Nat.lt_floor_add_one q,hq],Nat.floor_le (by linarith)⟩

/-- The masses are summable with the announced cap. -/
theorem comb_mass_summable {D : CombDesign} (h : D.allowed) :
    Summable D.a ∧ ∑' j, D.a j ≤ (1/8:ℝ) := by
  have hh := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hseq,_⟩ := hh
  let g (j : ℕ) := (1/16 : ℝ)*(1/2)^j
  have hsum : HasSum g (1/8 : ℝ) := by
    have hh := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left (1/16:ℝ)
    convert hh using 1
    norm_num
  have hle (j : ℕ) : D.a j ≤ g j := by
    refine (hseq j).2.1.trans_eq ?_
    rw [show -(j : ℝ)-4 = -(j : ℝ)+(-4 : ℝ) by ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast, ← inv_pow]
    norm_num [g, div_pow]
    ring
  have ha := Summable.of_nonneg_of_le (fun j => (comb_stage_positive h j).1.le) hle hsum.summable
  exact ⟨ha,(ha.tsum_le_tsum hle hsum.summable).trans_eq hsum.tsum_eq⟩

/-- Stages stay in the advertised return interval and are separated
even after taking the closure of each stage. -/
theorem comb_stage_locations {D : CombDesign} (h : D.allowed) :
    ∀ j, (4/5:ℝ) ≤ D.start j ∧
      D.start j + D.length j < D.start (j+1) ∧
      D.start (j+1) ≤ (69/80:ℝ) := by
  have ⟨ha,hcap⟩ := comb_mass_summable h
  intro j
  have hf (i : ℕ) : 0 ≤ D.a i := (comb_stage_positive h i).1.le
  have hj : 0 < D.length j := by
    unfold CombDesign.length
    exact div_pos (comb_stage_positive h j).1 (by norm_num)
  have hstep : D.start (j+1) = D.start j+2*D.length j := by
    simp only [CombDesign.start, Finset.sum_range_succ]
    ring
  refine ⟨?_,by linarith only [hstep,hj],?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (by norm_num) (div_nonneg (hf i) (by norm_num)))
  · have hsum := (ha.sum_le_tsum (Finset.range (j+1)) (fun i _ => hf i)).trans hcap
    unfold CombDesign.start CombDesign.length
    have heq :
        (∑ i ∈ Finset.range (j+1), 2*(D.a i/4)) =
          (1/2)*(∑ i ∈ Finset.range (j+1), D.a i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [heq]
    linarith only [hsum]

/-- Both strips lie strictly inside their own cell. Its two cuts at
distance one strip width from the center leave a nonempty gap. -/
theorem comb_strip_inside_cell {D : CombDesign} (h : D.allowed) (j : ℕ)
    (i : Fin (D.cells j)) :
    let s := D.spacing j
    let w := D.stripWidth j
    let x := D.center j i
    0 < w ∧ 2*w ≤ s/16 ∧
      Icc (x-2*w) (x-w) ∪ Icc (x+w) (x+2*w) ⊆
        Ioo (D.start j+(i:ℕ)*s) (D.start j+((i:ℕ)+1)*s) := by
  intro s w x
  have hh := h
  obtain ⟨_,_,hθ,hθmax,_⟩ := hh
  have hcell : 0 < (D.cells j : ℝ) := by
    exact_mod_cast (by have := (comb_cells_rounded h j).1; omega : 0 < D.cells j)
  have hs : 0 < s := by
    dsimp [s,CombDesign.spacing,CombDesign.length]
    exact div_pos (div_pos (comb_stage_positive h j).1 (by norm_num)) hcell
  have hw : 0 < w := by
    change 0 < D.theta*s/4
    positivity
  have hw' : 2*w ≤ s/16 := by
    change 2*(D.theta*s/4) ≤ s/16
    nlinarith only [mul_le_mul_of_nonneg_right hθmax hs.le]
  refine ⟨hw,hw',?_⟩
  intro u hu
  have hux : x-2*w ≤ u ∧ u ≤ x+2*w := by
    rcases hu with hu | hu
    · exact ⟨hu.1,by linarith only [hu.2,hw]⟩
    · exact ⟨by linarith only [hu.1,hw],hu.2⟩
  change D.start j+((i:ℕ):ℝ)*s < u ∧ u < D.start j+((i:ℕ)+1)*s
  change D.start j+(((i:ℕ):ℝ)+1/2)*s-2*w ≤ u ∧
    u ≤ D.start j+(((i:ℕ):ℝ)+1/2)*s+2*w at hux
  constructor <;> linarith only [hux.1,hux.2,hw',hs]

#print axioms comb_stage_positive
#print axioms comb_cells_rounded
#print axioms comb_mass_summable
#print axioms comb_stage_locations
#print axioms comb_strip_inside_cell

end GW.LEANFULLC
