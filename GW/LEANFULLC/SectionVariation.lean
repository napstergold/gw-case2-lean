import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A variation bound for the part of a shifted row that stays in one
outer section. It applies after a monotone change of clock. -/

open Function MeasureTheory Set

namespace GW.LEANFULLC

/-- On starts for which both points belong to the same section, a shift
by `t` costs at most `t` times the variation of the section. -/
theorem section_shift_le_variation {s : Set ℝ} {f Q : ℝ → ℝ}
    (hmono : Monotone Q)
    (hV : BoundedVariationOn f s) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {U : Set ℝ} (hU : MeasurableSet U) (hsub : U ⊆ Icc 0 (1 - t))
    (hleft : MapsTo Q U s) (hright : MapsTo (fun x => Q (x+t)) U s)
    (hmeas : AEStronglyMeasurable (fun x => |f (Q (x+t)) - f (Q x)|) (volume.restrict U)) :
    (∫ x in U, |f (Q (x+t)) - f (Q x)|) ≤ t * (eVariationOn f s).toReal := by
  let A := (eVariationOn f s).toReal
  let S := Q ⁻¹' s
  let F := f ∘ Q
  let V (x : ℝ) := (eVariationOn F (S ∩ Icc 0 x)).toReal
  have hVS : eVariationOn F S ≤ eVariationOn f s :=
    eVariationOn.comp_le_of_monotoneOn f Q (hmono.monotoneOn S) (fun _ hx => hx)
  have hfin {T : Set ℝ} (hT : T ⊆ S) : eVariationOn F T ≠ ⊤ :=
    ne_top_of_le_ne_top hV ((eVariationOn.mono F hT).trans hVS)
  have hcap (x : ℝ) : V x ≤ A :=
    ENNReal.toReal_mono hV ((eVariationOn.mono F inter_subset_left).trans hVS)
  have hnonneg (x : ℝ) : 0 ≤ V x := ENNReal.toReal_nonneg
  have hinc : Monotone V := fun _ _ hxy =>
    ENNReal.toReal_mono (hfin inter_subset_left)
      (eVariationOn.mono F (inter_subset_inter_right _ (Icc_subset_Icc_right hxy)))
  have hdiff (x : ℝ) (hx : x ∈ U) :
      |f (Q (x+t)) - f (Q x)| ≤ V (x+t) - V x := by
    have hx0 := (hsub hx).1
    have hxt : x ≤ x + t := le_add_of_nonneg_right ht
    have hxS : x ∈ S := hleft hx
    have hxtS : x + t ∈ S := hright hx
    have hadd := eVariationOn.Icc_add_Icc F hx0 hxt hxS
    have hseg : BoundedVariationOn F (S ∩ Icc x (x+t)) := hfin inter_subset_left
    have h := hseg.dist_le (show x+t ∈ S ∩ Icc x (x+t) from ⟨hxtS, hxt, le_rfl⟩)
      (show x ∈ S ∩ Icc x (x+t) from ⟨hxS, le_rfl, hxt⟩)
    rw [Real.dist_eq] at h
    change |F (x+t) - F x| ≤ _
    have hvadd : V x + (eVariationOn F (S ∩ Icc x (x+t))).toReal = V (x+t) := by
      dsimp only [V]
      rw [← ENNReal.toReal_add (hfin inter_subset_left) hseg, hadd]
    linarith
  let G (x : ℝ) := V (x+t) - V x
  have hVi : ∀ a b, IntervalIntegrable V volume a b := fun _ _ => hinc.intervalIntegrable
  have hViShift : IntervalIntegrable (fun x => V (x+t)) volume 0 (1 - t) :=
    (hinc.comp (monotone_id.add_const t)).intervalIntegrable
  have h01 : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  have hGi : IntervalIntegrable G volume 0 (1 - t) := hViShift.sub (hVi _ _)
  have hG : IntegrableOn G (Icc 0 (1 - t)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h01).mp hGi
  have hGpos (x : ℝ) : 0 ≤ G x := sub_nonneg.mpr (hinc (le_add_of_nonneg_right ht))
  have hGOn : IntegrableOn G U := hG.mono_set hsub
  have hfi : IntegrableOn (fun x => |f (Q (x+t)) - f (Q x)|) U := by
    exact hGOn.mono' hmeas ((ae_restrict_mem hU).mono fun x hx => by
      simpa only [Real.norm_eq_abs, abs_abs] using hdiff x hx)
  have hshift : (∫ x in (0 : ℝ)..(1 - t), V (x+t)) = ∫ x in t..1, V x := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
  have hadd₁ := intervalIntegral.integral_add_adjacent_intervals (hVi 0 t) (hVi t 1)
  have hadd₂ := intervalIntegral.integral_add_adjacent_intervals (hVi 0 (1-t)) (hVi (1-t) 1)
  have hstart := intervalIntegral.integral_nonneg_of_forall (μ := volume) ht hnonneg
  have hend : (∫ x in (1-t)..1, V x) ≤ t * A := by
    calc
      _ ≤ ∫ _ in (1-t)..1, A :=
        intervalIntegral.integral_mono_on (by linarith) (hVi _ _) intervalIntegrable_const
          (fun x _ => hcap x)
      _ = t * A := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc
    _ ≤ ∫ x in U, G x := setIntegral_mono_on hfi hGOn hU hdiff
    _ ≤ ∫ x in Icc 0 (1-t), G x :=
      setIntegral_mono_set hG (Filter.Eventually.of_forall hGpos) hsub.eventuallyLE
    _ = (∫ x in t..1, V x) - ∫ x in (0 : ℝ)..(1-t), V x := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h01]
      change (∫ x in (0 : ℝ)..(1-t), V (x+t) - V x) = _
      rw [intervalIntegral.integral_sub hViShift (hVi _ _), hshift]
    _ ≤ t * A := by linarith

/-- Each strip edge contributes a set of starting quantiles of length
at most the shift, even when the clock makes the edge location depend on
the partner. -/
theorem clock_boundary_crossing_le (Q : ℝ ≃o ℝ) (edge : ℝ) {t : ℝ} :
    volume {x | Q x ≤ edge ∧ edge ≤ Q (x+t)} ≤ ENNReal.ofReal t := by
  have hsub : {x | Q x ≤ edge ∧ edge ≤ Q (x+t)} ⊆ Icc (Q.symm edge - t) (Q.symm edge) := by
    intro x hx
    have hl := Q.symm.monotone hx.2
    have hr := Q.symm.monotone hx.1
    rw [Q.symm_apply_apply] at hl hr
    exact ⟨by linarith, hr⟩
  calc
    _ ≤ volume (Icc (Q.symm edge - t) (Q.symm edge)) := measure_mono hsub
    _ = ENNReal.ofReal t := by rw [Real.volume_Icc, sub_sub_cancel]

#print axioms clock_boundary_crossing_le
#print axioms section_shift_le_variation

end GW.LEANFULLC
