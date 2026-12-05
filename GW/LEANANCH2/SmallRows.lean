import GW.LEANANCH2.Rows
import Mathlib.Analysis.Convex.Deriv

open MeasureTheory Set
open GW.LEANANC

namespace GW.LEANANCH2

open LEANQR LEANUNIF

open private ordered_mem from GW.LEANUNIF.Energy

private abbrev I := Icc (0 : ℝ) 1

/-- The lower chord of a semiconcave nonnegative row controls its mass on
the first half of any segment. The factor at most the half-row length
also handles half-rows collapsing against an endpoint. -/
theorem half_row_small_mass {f : ℝ → ℝ} {a b v w K C : ℝ}
    (hi : IntegrableOn f I) (h₀ : ∀ t ∈ I, 0 ≤ f t) (hcap : f v ≤ K)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hsub : Icc a b ⊆ I) (hv : v ∈ Icc a b)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (hw : w ≤ b-a)
    (hcurv : ConcaveOn ℝ (Icc a b) (fun t => f t-C*t^2))
    (hzero : (∫ t in I, f t) = 0 → f v = 0) :
    w*f v ≤ (K+8+2*C) * (∫ t in I, f t)^(2/3:ℝ) := by
  let m := ∫ t in I, f t
  change w*f v ≤ (K+8+2*C)*m^(2/3:ℝ)
  have hm : 0 ≤ m := setIntegral_nonneg measurableSet_Icc h₀
  by_cases hm₀ : m = 0
  · rw [hm₀, hzero hm₀, mul_zero, Real.zero_rpow (by norm_num), mul_zero]
  by_cases hlarge : 1 ≤ m
  · exact (mul_le_of_le_one_left (h₀ _ (hsub hv)) hw₁).trans (hcap.trans
      (le_trans (by linarith) (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hlarge (by norm_num)))))
  have hm' := lt_of_le_of_ne hm (Ne.symm hm₀)
  have hm₁ : m ≤ 1 := le_of_not_ge hlarge
  by_cases hwz : w = 0
  · rw [hwz, zero_mul]
    positivity
  have hwpos : 0 < w := lt_of_le_of_ne hw₀ (Ne.symm hwz)
  let r := m^(1/3:ℝ)
  let s := min r ((b-a)/2)
  have hr : 0 < r := Real.rpow_pos_of_pos hm' _
  have hs : 0 < s := lt_min hr (by linarith)
  have hsr : s ≤ r := min_le_left ..
  have hsl : s ≤ (b-a)/2 := min_le_right ..
  have hchord (z t θ : ℝ) (hz : z ∈ Icc a b) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
      (ht : t = (1-θ)*v+θ*z) (hd : (z-v)^2 = s^2) :
      f v / 2-C*s^2 ≤ f t := by
    obtain ⟨_, hconc⟩ := hcurv
    have hc := @hconc v hv z hz (1-θ) θ (by linarith) hθ (by ring)
    simp only [smul_eq_mul] at hc
    rw [← ht] at hc
    have hV := h₀ _ (hsub hv)
    have hZ := h₀ _ (hsub hz)
    have hvariance : (1-θ)*v^2+θ*z^2-t^2 = θ*(1-θ)*s^2 := by
      rw [ht, ← hd]
      ring
    have hcoef : θ*(1-θ) ≤ 1 := by nlinarith [sq_nonneg θ]
    have hu := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ C*s^2 by positivity)
    have hterm := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-θ by linarith) hV
    calc
      _ ≤ (1-θ)*f v + θ*f z - C*(θ*(1-θ)*s^2) := by
        have hzp : 0 ≤ θ*f z := mul_nonneg hθ hZ
        nlinarith only [hterm,hzp,hu]
      _ ≤ f t := by
        rw [← hvariance]
        linarith only [hc]
  have hsegment (l u : ℝ) (hlu : u-l = s/2)
      (hluI : Icc l u ⊆ I) (hminor : ∀ t ∈ Icc l u, f v/2-C*s^2 ≤ f t) :
      (f v/2-C*s^2)*(s/2) ≤ m := by
    have h := setIntegral_mono_on
      ((integrableOn_const (C := f v/2-C*s^2)).2 (Or.inr measure_Icc_lt_top))
      (hi.mono_set hluI) measurableSet_Icc hminor
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, hlu,
      ENNReal.toReal_ofReal (by positivity), mul_comm] at h
    exact h.trans (setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Icc).mono h₀) hluI.eventuallyLE)
  have hmass : (f v/2-C*s^2)*(s/2) ≤ m := by
    by_cases hright : v+s ≤ b
    · refine hsegment v (v+s/2) (by ring) (fun t ht => hsub ⟨
        by linarith [hv.1,ht.1], by linarith [ht.2]⟩) ?_
      intro t ht
      refine hchord (v+s) t ((t-v)/s) ⟨by linarith [hv.1],hright⟩
        (div_nonneg (sub_nonneg.mpr ht.1) hs.le)
        ((div_le_iff₀ hs).mpr (by linarith [ht.2])) ?_ (by ring)
      field_simp [hs.ne']
      ring
    · have hleft : a ≤ v-s := by linarith
      refine hsegment (v-s/2) v (by ring) (fun t ht => hsub ⟨
        by linarith [ht.1], by linarith [hv.2,ht.2]⟩) ?_
      intro t ht
      refine hchord (v-s) t ((v-t)/s) ⟨hleft,by linarith [hv.2]⟩
        (div_nonneg (sub_nonneg.mpr ht.2) hs.le)
        ((div_le_iff₀ hs).mpr (by linarith [ht.1])) ?_ (by ring)
      field_simp [hs.ne']
      ring
  have hfv : f v ≤ 4*m/s + 2*C*s^2 := by
    have hh : f v - 2*C*s^2 ≤ 4*m/s := by
      apply (le_div_iff₀ hs).mpr
      nlinarith only [hmass]
    linarith
  have hr2 : r^2 = m^(2/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
    norm_num
  have hr3 : r^3 = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
    norm_num
  have hmr : m ≤ r^2 := by
    rw [← hr3]
    have hr₁ : r ≤ 1 := by
      dsimp [r]
      simpa using Real.rpow_le_rpow hm hm₁ (by norm_num : 0 ≤ (1/3:ℝ))
    nlinarith only [mul_le_mul_of_nonneg_left hr₁ (sq_nonneg r)]
  have hfirst : w*(4*m/s) ≤ 8*r^2 := by
    rcases le_total r ((b-a)/2) with hh | hh
    · have hs' : s = r := min_eq_left hh
      rw [hs', ← hr3, show 4*r^3/r = 4*r^2 by field_simp [hr.ne']; ring]
      nlinarith only [mul_le_mul_of_nonneg_right hw₁ (sq_nonneg r), sq_nonneg r]
    · have hws : w ≤ 2*s := by rw [show s = (b-a)/2 from min_eq_right hh]; linarith
      have h := mul_le_mul_of_nonneg_right hws (show 0 ≤ 4*m/s by positivity)
      rw [show 2*s*(4*m/s) = 8*m by field_simp [hs.ne']; ring] at h
      exact h.trans (by linarith)
  have hsecond : w*(2*C*s^2) ≤ 2*C*r^2 :=
    (mul_le_of_le_one_left (by positivity) hw₁).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsr _) (by positivity))
  rw [← hr2]
  have h := mul_le_mul_of_nonneg_left hfv hw₀
  rw [mul_add] at h
  have hk := mul_nonneg hK (sq_nonneg r)
  linarith only [h,hfirst,hsecond,hk]

/-- Equation (2), second inequality, on both closed half-rows. One-sided
semiconcavity is the upper quadratic-curvature condition on each half. -/
theorem compact_small_row_bound {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hJ₀ : ∀ p, 0 ≤ J p) {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    {x v : ℝ} (hx : x ∈ I) (hv : v ∈ I)
    (hleft : ConcaveOn ℝ (Icc 0 x) (fun t => symmetricRow J x t-C*t^2))
    (hright : ConcaveOn ℝ (Icc x 1) (fun t => symmetricRow J x t-C*t^2)) :
    |symmetricRow J x v * GW.q v| ≤ (K+8+2*C) * (visitWeight J x)^(2/3:ℝ) := by
  let f := symmetricRow J x
  have h₀ (t : ℝ) : 0 ≤ f t := hJ₀ _
  have hcap' (t : ℝ) (ht : t ∈ I) : f t ≤ K := hcap _ (ordered_mem hx ht)
  have hf : Measurable f :=
    hJ.comp ((measurable_const.min measurable_id).prodMk (measurable_const.max measurable_id))
  have hi : IntegrableOn f I := by
    apply ((integrableOn_const (C := K)).2 (Or.inr measure_Icc_lt_top)).mono' hf.aestronglyMeasurable
    exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (h₀ t)] using hcap' t ht
  have hzero (hm : (∫ t in I, f t) = 0) : f v = 0 := by
    have h := compact_row_sqrt_bound hJ hJ₀ hK hcap hLip hx hv
    rw [visit_weight_eq_mass hJ₀] at h
    change f v ≤ Real.sqrt (4*K) * Real.sqrt (∫ t in I, f t) at h
    rw [hm, Real.sqrt_zero, mul_zero] at h
    exact le_antisymm h (h₀ v)
  have hq₀ : 0 ≤ GW.q v := mul_nonneg hv.1 (sub_nonneg.mpr hv.2)
  have hqv : GW.q v ≤ v := mul_le_of_le_one_right hv.1 (by linarith [hv.1])
  have hqv' : GW.q v ≤ 1-v := mul_le_of_le_one_left (sub_nonneg.mpr hv.2) hv.2
  have hq₁ := hqv.trans hv.2
  rw [visit_weight_eq_mass hJ₀, abs_of_nonneg (mul_nonneg (h₀ v) hq₀), mul_comm]
  change GW.q v * f v ≤ (K+8+2*C)*(∫ t in I, f t)^(2/3:ℝ)
  rcases le_total v x with h | h
  · exact half_row_small_mass hi (fun t _ => h₀ t) (hcap' v hv) hK.le hC
      (fun t ht => ⟨ht.1, ht.2.trans hx.2⟩) ⟨hv.1,h⟩ hq₀ hq₁
      (by simpa using hqv.trans h) hleft hzero
  · exact half_row_small_mass hi (fun t _ => h₀ t) (hcap' v hv) hK.le hC
      (fun t ht => ⟨hx.1.trans ht.1,ht.2⟩) ⟨h,hv.2⟩ hq₀ hq₁
      (hqv'.trans (sub_le_sub_left h 1)) hright hzero

#print axioms half_row_small_mass
#print axioms compact_small_row_bound

end GW.LEANANCH2
