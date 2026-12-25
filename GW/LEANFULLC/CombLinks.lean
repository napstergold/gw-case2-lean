import GW.LEANFULLC.CombStrip
import Mathlib.MeasureTheory.Integral.Prod

/-! The return lengths give the actual ordered-density masses. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

open LEANG1

set_option maxHeartbeats 700000 in
theorem comb_peak_link_integral {D : CombDesign} (h : D.allowed)
    {S : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Icc (3/4 : ℝ) (87/100))
    (i : Fin 3) (q : ℝ) :
    (∫ p in orderedTriangle 0 1, S.indicator (fun _ => q*D.peakAt i p.1) p.2) =
      q*volume.real S := by
  classical
  obtain ⟨_,_,_,_,_,_,hν,_,_,_,_,_,_,_,_,_,_,hsupp,_,hpeak⟩ := h
  let T := orderedTriangle 0 1
  have hT : MeasurableSet T := by
    exact (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  let g (p : ℝ × ℝ) := S.indicator (fun _ => q*D.peakAt i p.1) p.2
  have hsupport : Function.support g ⊆ T := by
    intro p hp
    change g p ≠ 0 at hp
    have hp₂ : p.2 ∈ S := by
      by_contra hh
      exact hp (indicator_of_not_mem hh _)
    have hp₁ : p.1-coreStart i ∈ tsupport D.peak := by
      apply subset_closure
      apply Function.mem_support.mpr
      intro hz
      exact hp (by simp only [g,indicator_of_mem hp₂,CombDesign.peakAt,hz,mul_zero])
    have hi : ((i:ℕ):ℝ) ≤ 2 := by
      have := i.isLt
      exact_mod_cast (by omega : (i:ℕ) ≤ 2)
    have hi₀ : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    have hlo := (hsupp hp₁).1
    have hhi := (hsupp hp₁).2
    unfold coreStart at hlo hhi
    have hu := hsub hp₂
    exact ⟨⟨by linarith only [hlo,hν,hi₀],by linarith only [hhi,hν,hi]⟩,
      ⟨by linarith only [hu.1],by linarith only [hu.2]⟩,
      by linarith only [hhi,hν,hi,hu.1]⟩
  have hg : T.indicator g = g := indicator_eq_self.2 hsupport
  have hprod : g = fun p => (q*D.peakAt i p.1)*S.indicator (fun _ => (1:ℝ)) p.2 := by
    funext p
    by_cases hp : p.2 ∈ S <;> simp [g,indicator_apply,hp]
  have hpeak' : ∫ x, D.peakAt i x = 1 := by
    rw [show (fun x => D.peakAt i x) = (fun x => D.peak (x-coreStart i)) from rfl,
      integral_sub_right_eq_self, hpeak]
  change (∫ p in T, g p) = _
  rw [← integral_indicator hT,hg,hprod,Measure.volume_eq_prod]
  rw [integral_prod_mul (fun x : ℝ => q*D.peakAt i x) (S.indicator (fun _ => (1:ℝ))),
    integral_const_mul,hpeak',mul_one,integral_indicator hS,integral_const,smul_eq_mul,mul_one]
  simp only [measureReal_def,Measure.restrict_apply_univ]

/-- Each return group integrates to half the total stage mass on the
ordered triangle. These are the strip terms in the density normalization. -/
theorem comb_return_group_mass {D : CombDesign} (h : D.allowed) :
    (∫ p in orderedTriangle 0 1,
      D.earlyReturns.indicator (fun _ => (8/D.theta)*D.peakAt 1 p.1) p.2) =
      (∑' j, D.a j)/2 ∧
    (∫ p in orderedTriangle 0 1,
      D.lateReturns.indicator (fun _ => (8/D.theta)*D.peakAt 2 p.1) p.2) =
      (∑' j, D.a j)/2 := by
  obtain ⟨hE,hL,hsub⟩ := comb_return_sets h
  obtain ⟨hvolE,hvolL⟩ := comb_total_return_length h
  have hθ : 0 < D.theta := h.2.2.1
  have hmass : 0 ≤ ∑' j, D.a j := tsum_nonneg fun j => (comb_stage_positive h j).1.le
  have hcalc {S : Set ℝ} (hvol : volume S = ENNReal.ofReal (D.theta*(∑' j, D.a j)/16)) :
      (8/D.theta)*volume.real S = (∑' j, D.a j)/2 := by
    rw [measureReal_def,hvol,ENNReal.toReal_ofReal (by positivity)]
    field_simp [hθ.ne']
    ring
  have hsub' := hsub.trans (Icc_subset_Icc (by norm_num : (3/4:ℝ) ≤ 4/5)
    (by norm_num : (69/80:ℝ) ≤ 87/100))
  exact ⟨(comb_peak_link_integral h hE (subset_union_left.trans hsub') 1 _).trans (hcalc hvolE),
    (comb_peak_link_integral h hL (subset_union_right.trans hsub') 2 _).trans (hcalc hvolL)⟩

#print axioms comb_peak_link_integral
#print axioms comb_return_group_mass

end GW.LEANFULLC
