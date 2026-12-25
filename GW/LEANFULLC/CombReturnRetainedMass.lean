import GW.LEANFULLC.CombResolvedRegions
import GW.LEANFULLC.CombLinkIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The retained interval has length at most one stage mass.
Thus even counting filler throughout it costs only order (a_j). -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

theorem comb_return_retained_length {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    combReturnEnd D - D.start j ≤ D.a j := by
  have ha := (comb_mass_summable hD).1
  have hsplit' := ha.sum_add_tsum_nat_add (j+1)
  rw [Finset.sum_range_succ] at hsplit'
  have htail := comb_later_stage_mass hD j
  simp_rw [show ∀ k : ℕ, k+(j+1) = j+k+1 from fun k => by omega] at hsplit'
  have hN : (1:ℝ) ≤ D.n j := by exact_mod_cast (comb_stage_positive hD j).2
  have ha₀ := (hD.2.2.2.2.2.2.2.2.2.2.2.1 j).1
  have hpow : (D.n j:ℝ)^(-(2:ℤ)) ≤ D.a j := by
    rw [← Real.rpow_intCast]
    exact (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)).trans ha₀
  unfold combReturnEnd CombDesign.start
  have heq k : 2*D.length k = (1/2:ℝ)*D.a k := by unfold CombDesign.length; ring
  simp_rw [heq, tsum_mul_left, ← Finset.mul_sum]
  linarith only [hsplit', htail, hpow]

theorem comb_return_retained_mass {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    let C := max D.filler (8/D.theta)
    let V := Icc (D.start j) (combReturnEnd D)
    ∀ i : Fin 3, D.profileLink i V ≤ ENNReal.ofReal (C*D.a j) := by
  intro C V i
  have hC : 0 ≤ C := (hD.2.2.2.2.2.2.2.2.1).le.trans (le_max_left _ _)
  have hheight : D.profileHeight i ≤ C := by
    unfold CombDesign.profileHeight
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hV : MeasurableSet V := measurableSet_Icc
  have hL := comb_return_retained_length hD j
  rw [CombDesign.profileLink, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hV,
    ENNReal.ofReal_mul hC]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal hheight) ?_
  exact (measure_mono inter_subset_left).trans (by
    rw [show volume V = ENNReal.ofReal (combReturnEnd D-D.start j) from Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal hL)

#print axioms comb_return_retained_length
#print axioms comb_return_retained_mass

end GW.LEANFULLC
