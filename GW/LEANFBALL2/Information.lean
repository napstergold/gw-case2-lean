import GW.LEANJ1.Drift

/-! Finite-scale bounds for the preliminary reciprocal information.
The centre and the cutoff may both vary with the halving step. -/

open MeasureTheory Set
open scoped Topology

namespace GW.LEANFBALL2

open LEANG1 LEANJ1

noncomputable section

open private information_split outer_bound weight_bound partner_integrable pairWeight
  from GW.LEANJ1.Drift

private theorem reciprocal_integrable {b B : ℝ} (hb : 0 < b) (hB : b ≤ B) :
    IntervalIntegrable (fun d : ℝ => d⁻¹) volume b B := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_inv₀.mono
  rw [uIcc_of_le hB]
  exact fun d hd => (hb.trans_le hd.1).ne'

/-- A single right annulus gives the logarithmic lower bound. Both sides
and the tails give a matching upper bound. -/
theorem preliminary_information {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M κ q y b D w t : ℝ}
    (hJmax : ∀ p, |J p| ≤ M)
    (hκ : 0 ≤ κ) (hq : 0 < q) (hy₀ : q ≤ y) (hy₁ : q ≤ 1-y)
    (hb : 0 < b) (hbq : b ≤ q) (hD : b ≤ D) (hD₁ : D ≤ 1-y)
    (hw : |w-y| ≤ b/2) (ht : |t-y| ≤ b/2)
    (hpositive : ∀ d ∈ Icc b D, κ ≤ J (t,y+d)) :
    (2*κ/3) * Real.log (D/b) ≤ information J y b w t ∧
      information J y b w t ≤ 4*M/q + 4*M*Real.log (1/b) := by
  have hM (p : ℝ × ℝ) (_ : p ∈ orderedTriangle 0 1) := hJmax p
  let k (p : ℝ × ℝ) : ℝ := Real.toNNReal (J p)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hJmax (t,y))
  have hk : Measurable k := hJ.real_toNNReal.coe_nnreal_real
  have hk₀ (p : ℝ × ℝ) : 0 ≤ k p := NNReal.coe_nonneg _
  have hkb (p : ℝ × ℝ) : |k p| ≤ M := by
    rw [abs_of_nonneg (hk₀ p), show k p = max (J p) 0 from Real.coe_toNNReal' _]
    exact max_le ((le_abs_self _).trans (hJmax p)) hM₀
  have hby : b ≤ y := hbq.trans hy₀
  have hby' : b ≤ 1-y := hbq.trans hy₁
  have hwy : |y-w| ≤ b/2 := by rwa [abs_sub_comm]
  rw [information_split hJ hM hb hby hby' hw ht]
  change _ ≤ _ + (∫ d in b..1-y, k (t,y+d)/(d+(y-w))) +
      (∫ d in b..y, k (y-d,t)/(d+(w-y))) ∧ _ ≤ _
  have hwq : q/2 ≤ w := by linarith [(abs_le.mp hw).1]
  have hwq' : q/2 ≤ 1-w := by linarith [(abs_le.mp hw).2]
  have hweight (orient : Bool) :
      let f (v : ℝ) := pairWeight J (if orient then (v,t) else (t,v))
      0 ≤ (∫ v in Ioo (0 : ℝ) 1, f v) ∧ |∫ v in Ioo (0 : ℝ) 1, f v| ≤ M := by
    intro f
    exact ⟨integral_nonneg fun v => by
      change 0 ≤ pairWeight J (if orient then (v,t) else (t,v))
      classical
      rw [pairWeight, indicator_apply]
      split_ifs <;> first | exact NNReal.coe_nonneg _ | exact le_rfl,
      outer_bound (fun v => weight_bound hM _)⟩
  have htail {z m : ℝ} (hz : q/2 ≤ z) (hm : 0 ≤ m) (hmb : |m| ≤ M) :
      0 ≤ 1/z*m ∧ 1/z*m ≤ 2*M/q := by
    have hz' : 0 < z := (half_pos hq).trans_le hz
    refine ⟨by positivity, ?_⟩
    have hrec := div_le_div_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num) (half_pos hq) hz
    calc
      _ ≤ (1/(q/2))*M := mul_le_mul hrec ((le_abs_self _).trans hmb) hm (by positivity)
      _ = _ := by ring
  have htail₀ := htail hwq (hweight false).1 (hweight false).2
  have htail₁ := htail hwq' (hweight true).1 (hweight true).2
  have hannulus {a B : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
      (hf₀ : ∀ d, 0 ≤ f d) (hfM : ∀ d, |f d| ≤ M)
      (ha : |a| ≤ b/2) (hB : b ≤ B) (hB₁ : B ≤ 1) :
      0 ≤ (∫ d in b..B, f d/(d+a)) ∧
        (∫ d in b..B, f d/(d+a)) ≤ 2*M*Real.log (1/b) := by
    refine ⟨intervalIntegral.integral_nonneg hB (fun d hd => ?_), ?_⟩
    · exact div_nonneg (hf₀ d) (by linarith [hd.1,(abs_le.mp ha).1])
    have H := intervalIntegral.integral_mono_on hB
      (partner_integrable hf hfM hb hB ha) ((reciprocal_integrable hb hB).const_mul (2*M))
      (fun d hd => show _ ≤ (2*M)*d⁻¹ from by
        have hd₀ := hb.trans_le hd.1
        have hhalf : d/2 ≤ d+a := by linarith [hd.1,(abs_le.mp ha).1]
        calc
          _ ≤ M/(d+a) := div_le_div_of_nonneg_right
            ((le_abs_self _).trans (hfM d)) ((half_pos hd₀).le.trans hhalf)
          _ ≤ M/(d/2) := div_le_div_of_nonneg_left hM₀ (half_pos hd₀) hhalf
          _ = _ := by ring)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb (hb.trans_le hB)] at H
    exact H.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos (hb.trans_le hB) hb) (div_le_div_of_nonneg_right hB₁ hb.le))
      (by positivity))
  have hr (B : ℝ) (hB : b ≤ B) (hB₁ : B ≤ 1) :=
    hannulus (hk.comp (measurable_const.prodMk (measurable_const.add measurable_id)))
      (fun d => hk₀ (t,y+d)) (fun d => hkb (t,y+d)) hwy hB hB₁
  have hl := hannulus (hk.comp ((measurable_const.sub measurable_id).prodMk measurable_const))
    (fun d => hk₀ (y-d,t)) (fun d => hkb (y-d,t)) hw hby (by linarith)
  have hr' := hr (1-y) hby' (by linarith)
  have hlocal := intervalIntegral.integral_mono_on hD
    ((reciprocal_integrable hb hD).const_mul (2*κ/3))
    (partner_integrable (hk.comp (measurable_const.prodMk (measurable_const.add measurable_id)))
      (fun d => hkb (t,y+d)) hb hD hwy)
    (fun d hd => show (2*κ/3)*d⁻¹ ≤ k (t,y+d)/(d+(y-w)) from by
      have hd₀ := hb.trans_le hd.1
      have hd' : 0 < d+(y-w) := by linarith [hd.1,(abs_le.mp hwy).1]
      have hden : d+(y-w) ≤ 3*d/2 := by linarith [hd.1,(abs_le.mp hwy).2]
      have hkl : κ ≤ k (t,y+d) := by
        rw [show k (t,y+d) = max (J (t,y+d)) 0 from Real.coe_toNNReal' _]
        exact (hpositive d hd).trans (le_max_left _ _)
      calc
        _ = κ/(3*d/2) := by ring
        _ ≤ κ/(d+(y-w)) := div_le_div_of_nonneg_left hκ hd' hden
        _ ≤ _ := div_le_div_of_nonneg_right hkl hd'.le)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb (hb.trans_le hD)] at hlocal
  have hDtail : 0 ≤ (∫ d in D..1-y, k (t,y+d)/(d+(y-w))) :=
    intervalIntegral.integral_nonneg hD₁ fun d hd =>
      div_nonneg (hk₀ _) (by linarith [hd.1,(abs_le.mp hwy).1])
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (partner_integrable (hk.comp (measurable_const.prodMk (measurable_const.add measurable_id)))
      (fun d => hkb (t,y+d)) hb hD hwy)
    (partner_integrable (hk.comp (measurable_const.prodMk (measurable_const.add measurable_id)))
      (fun d => hkb (t,y+d)) (hb.trans_le hD) hD₁
      (hwy.trans (div_le_div_of_nonneg_right hD (by norm_num))))
  simp only [Function.comp_apply, id_eq] at hlocal hsplit hl hr'
  simp only [Bool.false_eq_true, if_false, if_true] at htail₀ htail₁
  constructor
  · linarith only [hlocal, hsplit, hDtail, hl.1, htail₀.1, htail₁.1]
  · linarith only [hr'.2, hl.2, htail₀.2, htail₁.2,
      show 4*M/q = 2*M/q+2*M/q by ring]

#print axioms preliminary_information

end
end GW.LEANFBALL2
