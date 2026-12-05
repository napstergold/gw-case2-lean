import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set MeasureTheory
open scoped Interval

namespace GW.LEANL6

private theorem interval_abs_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, |f x| ≤ M) :
    (∫ x in a..b, f x) ≤ (b-a)*M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := f)
    (a := a) (b := b) (C := M)
    (by
      intro x hx
      rw [uIoc_of_le hab] at hx
      simpa [Real.norm_eq_abs] using hf x (Ioc_subset_Icc_self hx))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact (le_abs_self _).trans (by simpa [mul_comm] using h)

/-- The variation multiplier in (5) on the product of the fitted ranges.
Use d = s for the near divided difference, a remote gap scale d for
the intermediate bands, and d = 1 for far or tail weights. -/
theorem fitted_range_multiplier {a b c e s d A B K : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hab : a ≤ b) (hce : c ≤ e) (hx : b-a ≤ A*s) (hy : e-c ≤ B*d)
    {w wx wy wxy : ℝ → ℝ → ℝ}
    (h₀ : |w a c| ≤ K/d)
    (h₁ : ∀ x ∈ Icc a b, |wx x c| ≤ K/(s*d))
    (h₂ : ∀ y ∈ Icc c e, |wy a y| ≤ K/d^2)
    (h₁₂ : ∀ x ∈ Icc a b, ∀ y ∈ Icc c e, |wxy x y| ≤ K/(s*d^2)) :
    |w a c| + (∫ x in a..b, |wx x c|) + (∫ y in c..e, |wy a y|) +
      (∫ x in a..b, ∫ y in c..e, |wxy x y|) ≤ (1+A+B+A*B)*K/d := by
  have h₁' := interval_abs_bound (f := fun x => |wx x c|) hab
    (fun x hx => (abs_abs _).trans_le (h₁ x hx))
  have h₂' := interval_abs_bound (f := fun y => |wy a y|) hce
    (fun y hy => (abs_abs _).trans_le (h₂ y hy))
  have h₁₂' : (∫ x in a..b, ∫ y in c..e, |wxy x y|) ≤
      (b-a)*((e-c)*(K/(s*d^2))) := by
    have hbound : ∀ x ∈ Icc a b,
        |(∫ y in c..e, |wxy x y|)| ≤ (e-c)*(K/(s*d^2)) := by
      intro x hx'
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hce (fun _ _ => abs_nonneg _))]
      exact interval_abs_bound hce (fun y hy => (abs_abs _).trans_le (h₁₂ x hx' y hy))
    exact interval_abs_bound hab hbound
  have hlin := mul_le_mul_of_nonneg_right hx (show 0 ≤ K/(s*d) by positivity)
  have hremote := mul_le_mul_of_nonneg_right hy (show 0 ≤ K/d^2 by positivity)
  have hwidthY : 0 ≤ e-c := sub_nonneg.mpr hce
  have hxy := mul_le_mul hx (mul_le_mul_of_nonneg_right hy
    (show 0 ≤ K/(s*d^2) by positivity)) (by positivity) (by positivity)
  calc
    _ ≤ K/d + (A*s)*(K/(s*d)) + (B*d)*(K/d^2) +
        (A*s)*((B*d)*(K/(s*d^2))) := by linarith
    _ = _ := by field_simp; ring

/-- The gap lower bound holds on the entire product of fitted ranges
once each range lies in its respective true range plus the stated error. -/
theorem remote_fitted_gap {s d y t v T V : ℝ}
    (hsd : 8*s ≤ d) (ht : |t-y| ≤ 3*s) (hv : d ≤ |v-y|)
    (hT : |T-t| ≤ s) (hV : |V-v| ≤ d/8) :
    3*d/8 ≤ |V-T| := by
  have htriangle : |v-y| ≤ |v-V| + |V-T| + |T-t| + |t-y| := by
    calc
      |v-y| = |((v-V)+(V-T)+(T-t))+(t-y)| := by congr 1; ring
      _ ≤ |(v-V)+(V-T)+(T-t)| + |t-y| := abs_add_le _ _
      _ ≤ (|(v-V)+(V-T)| + |T-t|) + |t-y| :=
        add_le_add_right (abs_add_le _ _) _
      _ ≤ _ := by linarith [abs_add_le (v-V) (V-T)]
  rw [abs_sub_comm v V] at htriangle
  linarith

/-- Pointwise bounds for the remote weight and its two first partials
and mixed partial. Here g is the positive fitted gap, u is the local
bump value, and v its derivative. -/
theorem remote_weight_envelope {s d g K u v : ℝ}
    (hs : 0 < s) (hsd : s ≤ d) (hdg : d ≤ g) (hK : 0 ≤ K)
    (hu : |u| ≤ K) (hv : |v| ≤ K/s) :
    |u/g| ≤ 3*K/d ∧ |v/g + u/g^2| ≤ 3*K/(s*d) ∧
      |-u/g^2| ≤ 3*K/d^2 ∧ |-v/g^2 - 2*u/g^3| ≤ 3*K/(s*d^2) := by
  have hd := hs.trans_le hsd
  have hg := hd.trans_le hdg
  have hg2 : d^2 ≤ g^2 := pow_le_pow_left₀ hd.le hdg _
  have hg3 : s*d^2 ≤ g^3 := calc
    _ ≤ g*(g^2) := mul_le_mul (hsd.trans hdg) hg2 (sq_nonneg _) hg.le
    _ = _ := by ring
  have hsdg : s*d ≤ g^2 := calc
    _ ≤ d*d := mul_le_mul_of_nonneg_right hsd hd.le
    _ ≤ _ := by rw [← sq]; exact hg2
  have hu1 : |u/g| ≤ K/d := by
    rw [abs_div, abs_of_pos hg]
    exact (div_le_div_of_nonneg_right hu hg.le).trans
      (div_le_div_of_nonneg_left hK hd hdg)
  have hu2 : |u/g^2| ≤ K/d^2 := by
    rw [abs_div, abs_of_pos (pow_pos hg _)]
    exact (div_le_div_of_nonneg_right hu (by positivity)).trans
      (div_le_div_of_nonneg_left hK (by positivity) hg2)
  have hu2' : |u/g^2| ≤ K/(s*d) := by
    rw [abs_div, abs_of_pos (pow_pos hg _)]
    exact (div_le_div_of_nonneg_right hu (by positivity)).trans
      (div_le_div_of_nonneg_left hK (by positivity) hsdg)
  have hv1 : |v/g| ≤ K/(s*d) := by
    calc
      _ ≤ (K/s)/d := by
        rw [abs_div, abs_of_pos hg]
        exact (div_le_div_of_nonneg_right hv hg.le).trans
          (div_le_div_of_nonneg_left (by positivity) hd hdg)
      _ = _ := by rw [div_div]
  have hv2 : |v/g^2| ≤ K/(s*d^2) := by
    calc
      _ ≤ (K/s)/d^2 := by
        rw [abs_div, abs_of_pos (pow_pos hg _)]
        exact (div_le_div_of_nonneg_right hv (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hg2)
      _ = _ := by rw [div_div]
  have hu3 : |2*u/g^3| ≤ (2*K)/(s*d^2) := by
    rw [abs_div, abs_of_pos (pow_pos hg _), abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num))
      (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hg3)
  refine ⟨hu1.trans (div_le_div_of_nonneg_right (by linarith) hd.le), ?_, ?_, ?_⟩
  · calc
      _ ≤ |v/g| + |u/g^2| := abs_add_le _ _
      _ ≤ K/(s*d) + K/(s*d) := add_le_add hv1 hu2'
      _ = (2*K)/(s*d) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  · simpa only [neg_div, abs_neg] using
      hu2.trans (div_le_div_of_nonneg_right (by linarith : K ≤ 3*K) (sq_nonneg d))
  · rw [show -v/g^2 - 2*u/g^3 = -(v/g^2 + 2*u/g^3) by ring, abs_neg]
    calc
      _ ≤ |v/g^2| + |2*u/g^3| := abs_add_le _ _
      _ ≤ K/(s*d^2) + (2*K)/(s*d^2) := add_le_add hv2 hu3
      _ = _ := by ring

/-- Integrating first along the edges and then over the mixed derivative
gives the four terms of the rectangular corner expansion. -/
theorem fitted_corner_expansion {w wx wy wxy : ℝ → ℝ → ℝ} {a c x y : ℝ}
    (hx : a ≤ x) (hy : c ≤ y)
    (h₁ : ∀ u ∈ Icc a x, HasDerivAt (fun z => w z c) (wx u c) u)
    (h₂ : ∀ v ∈ Icc c y, HasDerivAt (w a) (wy a v) v)
    (hx' : ∀ u ∈ Icc a x, HasDerivAt (fun z => w z y) (wx u y) u)
    (h₁₂ : ∀ u ∈ Icc a x, ∀ v ∈ Icc c y, HasDerivAt (wx u) (wxy u v) v)
    (hi₁ : IntervalIntegrable (fun u => wx u c) volume a x)
    (hi₂ : IntervalIntegrable (wy a) volume c y)
    (hix : IntervalIntegrable (fun u => wx u y) volume a x)
    (hi₁₂ : ∀ u ∈ Icc a x, IntervalIntegrable (wxy u) volume c y) :
    w x y = w a c + (∫ u in a..x, wx u c) + (∫ v in c..y, wy a v) +
      (∫ u in a..x, ∫ v in c..y, wxy u v) := by
  have ha₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rwa [uIcc_of_le hx]) hi₁
  have ha₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rwa [uIcc_of_le hy]) hi₂
  have hax := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rwa [uIcc_of_le hx]) hix
  have hm : ∀ u ∈ Icc a x, (∫ v in c..y, wxy u v) = wx u y - wx u c := by
    intro u hu
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hy] using h₁₂ u hu) (hi₁₂ u hu)
  have hmix : (∫ u in a..x, ∫ v in c..y, wxy u v) =
      (∫ u in a..x, wx u y) - (∫ u in a..x, wx u c) := by
    rw [← intervalIntegral.integral_sub hix hi₁]
    apply intervalIntegral.integral_congr
    rwa [uIcc_of_le hx]
  rw [hmix, ha₁, ha₂, hax]
  ring

/-- Actual partials of the remote likelihood weight after placing the local
coordinate first and using the signed gap y-x. An overall sign does not
change the variation estimate. -/
theorem remote_weight_partials {b : ℝ → ℝ} {x y v : ℝ}
    (hb : HasDerivAt b v x) (hgap : y - x ≠ 0) :
    HasDerivAt (fun z => b z / (y-z)) (v/(y-x) + b x/(y-x)^2) x ∧
      HasDerivAt (fun z => b x / (z-x)) (-b x/(y-x)^2) y ∧
      HasDerivAt (fun z => v/(z-x) + b x/(z-x)^2)
        (-v/(y-x)^2 - 2*b x/(y-x)^3) y := by
  have hx := (hasDerivAt_id x).const_sub y
  have hy := (hasDerivAt_id y).sub_const x
  constructor
  · convert hb.div hx hgap using 1
    simp only [id_eq]
    field_simp
    ring
  constructor
  · convert (hasDerivAt_const y (b x)).div hy hgap using 1
    simp
  · have h₁ := (hasDerivAt_const y v).div hy hgap
    have h₂ := (hasDerivAt_const y (b x)).div (hy.pow 2) (pow_ne_zero 2 hgap)
    convert h₁.add h₂ using 1
    simp only [id_eq, Nat.cast_ofNat]
    field_simp
    ring

/-- The remote envelope covers both orientations of the signed gap. -/
theorem signed_remote_weight_envelope {s d g K u v : ℝ}
    (hs : 0 < s) (hsd : s ≤ d) (hdg : d ≤ |g|) (hK : 0 ≤ K)
    (hu : |u| ≤ K) (hv : |v| ≤ K/s) :
    |u/g| ≤ 3*K/d ∧ |v/g + u/g^2| ≤ 3*K/(s*d) ∧
      |-u/g^2| ≤ 3*K/d^2 ∧ |-v/g^2 - 2*u/g^3| ≤ 3*K/(s*d^2) := by
  by_cases hg : 0 ≤ g
  · exact remote_weight_envelope hs hsd (by simpa [abs_of_nonneg hg] using hdg) hK hu hv
  · have hg' : g < 0 := lt_of_not_ge hg
    have hgap : d ≤ -g := by simpa [abs_of_neg hg'] using hdg
    obtain ⟨h₀, h₁, h₂, h₁₂⟩ :=
      remote_weight_envelope hs hsd hgap hK hu (by simpa only [abs_neg] using hv : |-v| ≤ K/s)
    have he : -(-v)/(-g)^2 - 2*u/(-g)^3 = -(-v/g^2 - 2*u/g^3) := by
      field_simp
      ring
    rw [he, abs_neg] at h₁₂
    exact ⟨by simpa [div_neg] using h₀, by simpa [neg_sq] using h₁,
      by simpa [neg_sq] using h₂, h₁₂⟩

#print axioms signed_remote_weight_envelope
#print axioms fitted_corner_expansion
#print axioms remote_weight_partials
#print axioms fitted_range_multiplier
#print axioms remote_fitted_gap
#print axioms remote_weight_envelope

end GW.LEANL6
