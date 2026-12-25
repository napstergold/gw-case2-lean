import GW.LEANFULLC.ReflectedSmoothing
import GW.LEANFULLC.StripRowShift
import GW.LEANANC.Anchor

/-! A translation estimate on the overlap of two design intervals also
controls a reflected shift. The end interval has length equal to the shift. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

private abbrev I := LEANANC.unitInterval
open private continuous_reflectUnit from GW.LEANFULLC.ReflectedSmoothing
open private integral_le_of_volume_le from GW.LEANFULLC.StripRowShift

theorem reflectUnit_of_mem {x : ℝ} (hx : x ∈ I) : reflectUnit x = x := by
  have h₀ : 0 ≤ x := hx.1
  have h₁ : x ≤ 1 := hx.2
  rw [reflectUnit, abs_of_nonneg h₀, min_eq_left (by linarith : x ≤ 2-x),
    max_eq_right h₀, min_eq_right h₁]

set_option maxHeartbeats 500000 in
theorem reflected_shift_integral {D : ℝ × ℝ → ℝ} (hD : Measurable D)
    {B A γ : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hγ : γ ≤ 1)
    (hcap : ∀ p ∈ I ×ˢ I, D p ∈ Icc 0 B) (hdiag : ∀ x ∈ I, D (x,x) = 0)
    (hsym : ∀ x ∈ I, ∀ y ∈ I, D (x,y) = D (y,x))
    (hshift : ∀ t : ℝ, 0 < t → t < 1 →
      (∫ x in Icc 0 (1-t), D (x+t,x)) ≤ A * t ^ γ)
    {z : ℝ} (hz : |z| < 1) :
    (∫ x in I, D (reflectUnit (x-z), x)) ≤ (A+B) * |z| ^ γ := by
  let g (x : ℝ) := D (reflectUnit (x-z),x)
  have hm : Measurable g :=
    hD.comp ((continuous_reflectUnit.measurable.comp (measurable_id.sub_const z)).prodMk measurable_id)
  have hb (x : ℝ) (hx : x ∈ I) : g x ∈ Icc 0 B :=
    hcap _ ⟨reflectUnit_mem _, hx⟩
  have hi : IntegrableOn g I := by
    have hconst : Integrable (fun _ : ℝ => B) LEANANC.rowMeasure := integrable_const B
    change Integrable g LEANANC.rowMeasure
    refine hconst.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (hb x hx).1]
    exact (hb x hx).2
  have hsize {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I) :
      (∫ x in Icc a b, g x) ≤ B * (b-a) := by
    apply integral_le_of_volume_le measurableSet_Icc (hi.mono_set hsub) hB
      (sub_nonneg.mpr hab) (fun x hx => (hb x (hsub hx)).2)
    exact le_of_eq Real.volume_Icc
  have hcut {t : ℝ} (ht : t ∈ I) :
      (∫ x in I, g x) = (∫ x in Icc 0 t, g x) + ∫ x in Icc t 1, g x := by
    have h₁ : IntervalIntegrable g volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hi.mono_set (Icc_subset_Icc_right ht.2))
    have h₂ : IntervalIntegrable g volume t 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hi.mono_set (Icc_subset_Icc_left ht.1))
    simpa only [intervalIntegral.integral_of_le, ht.1, ht.2, zero_le_one,
      ← integral_Icc_eq_integral_Ioc] using (intervalIntegral.integral_add_adjacent_intervals h₁ h₂).symm
  have hpower {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) : t ≤ t ^ γ := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge ht ht₁.le hγ : t ^ (1 : ℝ) ≤ t ^ γ)
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg] at hz ⊢
    let t := -z
    have ht : 0 < t := neg_pos.mpr hneg
    have ht₁ : t < 1 := hz
    have hst : 1-t ∈ I := ⟨by linarith, by linarith⟩
    have hbulk : (∫ x in Icc 0 (1-t), g x) ≤ A * t ^ γ := by
      refine le_trans (le_of_eq ?_) (hshift t ht ht₁)
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x ≤ 1-t := hx.2
      have hxt : x+t ∈ I := ⟨by linarith, by linarith⟩
      change D (reflectUnit (x-z),x) = D (x+t,x)
      rw [show x-z = x+t from sub_eq_add_neg x z, reflectUnit_of_mem hxt]
    rw [hcut hst]
    calc
      _ ≤ A * t ^ γ + B * (1-(1-t)) :=
        add_le_add hbulk (hsize hst.2 (Icc_subset_Icc_left hst.1))
      _ ≤ (A+B) * t ^ γ := by
        rw [add_mul, show 1-(1-t) = t by ring]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (hpower ht ht₁) hB) _
  · have hzero : (∫ x in I, g x) = 0 := by
      calc
        _ = ∫ _ in I, (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro x hx
          simp only [g, sub_zero, reflectUnit_of_mem hx, hdiag x hx]
        _ = 0 := integral_zero ℝ ℝ
    rw [hzero, abs_zero]
    exact mul_nonneg (add_nonneg hA hB) (Real.rpow_nonneg le_rfl _)
  · rw [abs_of_pos hpos] at hz ⊢
    have hzt : z ∈ I := ⟨hpos.le,hz.le⟩
    have hbulk : (∫ x in Icc z 1, g x) ≤ A * z ^ γ := by
      refine le_trans (le_of_eq ?_) (hshift z hpos hz)
      let k (x : ℝ) := D (x+z,x)
      calc
        _ = ∫ x in Icc z 1, k (x-z) := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro x hx
          have hx0 : z ≤ x := hx.1
          have hx1 : x ≤ 1 := hx.2
          have hxI : x ∈ I := ⟨hpos.le.trans hx0,hx1⟩
          have hxt : x-z ∈ I := ⟨by linarith, by linarith⟩
          simp only [g, k, sub_add_cancel, reflectUnit_of_mem hxt, hsym _ hxt _ hxI]
        _ = ∫ x in Icc 0 (1-z), k x := by
          simpa only [intervalIntegral.integral_of_le, hz.le, sub_self, sub_nonneg.mpr hz.le,
            ← integral_Icc_eq_integral_Ioc] using (intervalIntegral.integral_comp_sub_right
              (a := z) (b := 1) k z)
    rw [hcut hzt]
    calc
      _ ≤ B * (z-0) + A * z ^ γ :=
        add_le_add (hsize hzt.1 (Icc_subset_Icc_right hzt.2)) hbulk
      _ ≤ (A+B) * z ^ γ := by
        rw [sub_zero, add_mul, add_comm (A * z ^ γ)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hpower hpos hz) hB) _

#print axioms reflectUnit_of_mem
#print axioms reflected_shift_integral

end GW.LEANFULLC
