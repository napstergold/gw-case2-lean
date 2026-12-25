import GW.LEANFULLC.CombEarlyVisitLaw
import GW.LEANFULLC.CombResolvedRegions

/-! The retained early profile has the current contribution and a
future contribution whose mass is of inverse-square order. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open private strip_order from GW.LEANFULLC.CombResolvedRegions
open private measurableSet_combCurrentEarly from GW.LEANFULLC.CombEarlyRectangles

noncomputable section

def combEarlyRetainedLaw (D : CombDesign) (j : ℕ) : Measure ℝ :=
  (D.profileLink 1).restrict (Icc (D.start j) (combReturnEnd D))

def combEarlyFutureLaw (D : CombDesign) (j : ℕ) : Measure ℝ :=
  (combEarlyRetainedLaw D j).restrict (combCurrentEarly D j)ᶜ

theorem comb_current_early_subset_retained {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    combCurrentEarly D j ⊆ Icc (D.start j) (combReturnEnd D) := by
  intro u hu
  have hm := comb_current_early_subset_stage hD j hu
  exact ⟨hm.1.le, hm.2.le.trans ((comb_stage_locations hD j).2.1.le.trans
    ((comb_return_end_bounds hD).1 (j+1)))⟩

theorem comb_early_retained_law_split {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    combEarlyRetainedLaw D j = combEarlyStripLaw D j + combEarlyFutureLaw D j := by
  have h : (combEarlyRetainedLaw D j).restrict (combCurrentEarly D j) = combEarlyStripLaw D j := by
    rw [combEarlyRetainedLaw,Measure.restrict_restrict (measurableSet_combCurrentEarly D j),
      inter_eq_left.2 (comb_current_early_subset_retained hD j)]
    rfl
  calc
    _ = (combEarlyRetainedLaw D j).restrict (combCurrentEarly D j)+combEarlyFutureLaw D j :=
      (Measure.restrict_add_restrict_compl (μ := combEarlyRetainedLaw D j)
        (measurableSet_combCurrentEarly D j)).symm
    _ = _ := congrArg (·+combEarlyFutureLaw D j) h

theorem comb_early_retained_range_ae {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    ∀ᵐ u ∂combEarlyRetainedLaw D j, u ∈ Icc (4/5 : ℝ) (69/80) := by
  exact (ae_restrict_mem measurableSet_Icc).mono fun _ hu =>
    ⟨(comb_stage_locations hD j).1.trans hu.1,hu.2.trans (comb_return_end_bounds hD).2⟩

theorem comb_early_future_mass {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    combEarlyFutureLaw D j univ ≤ ENNReal.ofReal ((D.n j:ℝ)^(-(2:ℤ))/2) := by
  let S := combCurrentEarly D j
  let V := Icc (D.start j) (combReturnEnd D)
  have hm := measurableSet_combCurrentEarly D j
  have hV : MeasurableSet V := measurableSet_Icc
  have hsub : (Sᶜ ∩ V) ∩ D.profileRegion 1 ⊆
      ⋃ k : ℕ, combCurrentEarly D (j+k+1) := by
    intro u hu
    have hp : u ∈ D.earlyReturns := hu.2
    obtain ⟨k,i,hi⟩ := mem_iUnion₂.1 hp
    have hkj : j ≤ k := le_of_not_gt fun h =>
      (not_lt_of_ge hu.1.2.1 ((strip_order hD false j k i hi).1.2 h))
    have hk : j ≠ k := by
      intro h
      subst k
      exact hu.1.1 (mem_iUnion.2 ⟨i,hi⟩)
    have he : j+(k-j-1)+1 = k := by omega
    exact mem_iUnion.2 ⟨k-j-1,he.symm ▸ mem_iUnion.2 ⟨i,hi⟩⟩
  have h₀ : 0 ≤ 8/D.theta := by have := hD.2.2.1; positivity
  unfold combEarlyFutureLaw combEarlyRetainedLaw
  change ((D.profileLink 1).restrict V |>.restrict Sᶜ) univ ≤ _
  rw [Measure.restrict_apply_univ, Measure.restrict_apply hm.compl, CombDesign.profileLink,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hm.compl.inter hV),
    CombDesign.profileHeight, if_neg (show (1:Fin 3) ≠ 0 by decide)]
  refine (mul_le_mul_left' ((measure_mono hsub).trans (measure_iUnion_le _)) _).trans ?_
  have hsum := (comb_mass_summable hD).1
  have htail : Summable (fun k : ℕ => D.a (j+k+1)) :=
    (hsum.comp_injective (fun x y h => by omega))
  have hvol (k : ℕ) : volume (combCurrentEarly D (j+k+1)) =
      ENNReal.ofReal (D.theta*D.a (j+k+1)/16) := comb_stage_return_length hD false _
  simp_rw [hvol]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k =>
    by have := (comb_stage_positive hD (j+k+1)).1; have := hD.2.2.1; positivity)
    ((htail.mul_left D.theta).div_const 16),tsum_div_const,tsum_mul_left,
    ← ENNReal.ofReal_mul h₀]
  have ht := hD.2.2.1
  apply ENNReal.ofReal_le_ofReal
  rw [show 8/D.theta*(D.theta*(∑' k : ℕ,D.a (j+k+1))/16) =
    (∑' k : ℕ,D.a (j+k+1))/2 by field_simp; ring]
  exact div_le_div_of_nonneg_right (comb_later_stage_mass hD j) (by norm_num)

#print axioms comb_early_retained_law_split
#print axioms comb_early_future_mass

end

end GW.LEANFULLC
