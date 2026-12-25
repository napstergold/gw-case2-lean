import GW.LEANANCH2.Cutoffs
import GW.LEANANCH.Scales
import GW.LEANANC.Identities
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Smooth inverse tests with the pin removed on the anchor scale. -/

open Filter MeasureTheory Set
open scoped Topology

namespace GW.LEANFULLA

open LEANANCH (anchorScale anchorScale_pow fitScale)

/-- One smooth cutoff supplies the profile notch at every center and scale. -/
theorem exists_profile_notch_cutoff :
    ∃ χ : ℝ → ℝ, ∃ B ≥ (0 : ℝ), ContDiff ℝ 3 χ ∧ χ 0 = 1 ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∀ x, 1 ≤ |x| → χ x = 0) ∧
      ∀ j ≤ 3, ∀ x, |iteratedDeriv j χ x| ≤ B := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  have hz (x : ℝ) (hx : 1 ≤ |x|) : b x = 0 :=
    b.zero_of_le_dist (by simpa [b, Real.dist_eq] using hx)
  have hc : ContDiff ℝ 3 b := b.contDiff
  have hbounded (j : Fin 4) : ∃ C ≥ (0 : ℝ), ∀ x, |iteratedDeriv j b x| ≤ C := by
    have hj : (j : ℕ) ≤ 3 := by omega
    have hi := (hc.continuous_iteratedDeriv j (by exact_mod_cast hj)).abs
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).bddAbove_image hi.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : |x| ≤ 1
    · exact (hC (mem_image_of_mem _ (by simpa only [mem_Icc, abs_le] using hx))).trans
        (le_max_left _ _)
    · have he : (fun u : ℝ => b u) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt
          (lt_of_not_ge hx)] with u hu
        exact hz u hu.le
      rw [he.iteratedDeriv_eq (j : ℕ)]
      have hzero (k : ℕ) : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) = 0 := by
        induction k with
        | zero => rfl
        | succ k ih => rw [iteratedDeriv_succ, ih]; exact deriv_const' (0 : ℝ)
      rw [hzero, Pi.zero_apply, abs_zero]
      exact le_max_right _ _
  choose C hC hCb using hbounded
  refine ⟨b, ∑ j : Fin 4, C j, Finset.sum_nonneg (fun j _ => hC j), hc,
    b.one_of_mem_closedBall (by simp [b]), fun x => ⟨b.nonneg' x, b.le_one⟩, hz, ?_⟩
  intro j hj x
  let i : Fin 4 := ⟨j, by omega⟩
  exact (hCb i x).trans (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ i))

/-- The derivative of order `j` costs a factor of the inverse width
to power `j`. -/
private theorem scaled_notch_deriv {χ : ℝ → ℝ} (hc : ContDiff ℝ 3 χ)
    {j : ℕ} (hj : j ≤ 3) {w : ℝ} (y x : ℝ) :
    iteratedDeriv j (fun t => χ ((t-y)/w)) x =
      w⁻¹ ^ j * iteratedDeriv j χ ((x-y)/w) := by
  let f (t : ℝ) := χ (w⁻¹ * t)
  have he : (fun t => χ ((t-y)/w)) = fun t => f (t + -y) := by
    funext t
    congr 1
    dsimp only [f]
    rw [div_eq_mul_inv]
    ring
  rw [he, iteratedDeriv_comp_add_const]
  simp only [f, iteratedDeriv_comp_const_mul (hc.of_le (by exact_mod_cast hj))]
  congr 2
  rw [div_eq_mul_inv]
  ring

/-- Removing a bump of width `s^4` fixes the pin. A product of the
inverse-test bound and the scaled cutoff costs at most `s^(-193)`. -/
theorem pinned_notch {φ χ : ℝ → ℝ} {A B s y : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hφ : ContDiff ℝ 3 φ) (hχ : ContDiff ℝ 3 χ) (hχ₀ : χ 0 = 1)
    (hχsupp : ∀ x, 1 ≤ |x| → χ x = 0)
    (hderφ : ∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv j φ x| ≤ A / s^181)
    (hderχ : ∀ j ≤ 3, ∀ x, |iteratedDeriv j χ x| ≤ B) :
    let χs (x : ℝ) := χ ((x-y)/s^4)
    let ψ (x : ℝ) := φ x * (1-χs x)
    ContDiff ℝ 3 ψ ∧ ψ y = 0 ∧ (∀ x, s^4 ≤ |x-y| → ψ x = φ x) ∧
      ∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv j ψ x| ≤ 8*A*(1+B)/s^193 := by
  dsimp only
  let p (x : ℝ) := 1 - χ ((x-y)/s^4)
  have hw : 0 < s^4 := pow_pos hs _
  have hscaled : ContDiff ℝ 3 (fun x => χ ((x-y)/s^4)) :=
    hχ.comp ((contDiff_id.sub contDiff_const).div contDiff_const (fun _ => hw.ne'))
  have hc : ContDiff ℝ 3 p := contDiff_const.sub hscaled
  have hb (j : ℕ) (hj : j ≤ 3) (x : ℝ) :
      |iteratedDeriv j p x| ≤ (1+B)/s^12 := by
    have hs₁₂ : s^12 ≤ 1 := pow_le_one₀ hs.le hs₁
    have hsc : |iteratedDeriv j (fun t => χ ((t-y)/s^4)) x| ≤ B/s^12 := by
      rw [scaled_notch_deriv hχ hj, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s^4)⁻¹ ^ j)]
      refine (mul_le_mul_of_nonneg_left (hderχ j hj _) (by positivity)).trans ?_
      rw [inv_pow (s ^ 4) j, ← pow_mul, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs₁ (by omega : 4*j ≤ 12))) hB
    have hone : 1 ≤ (1 : ℝ)/s^12 := (le_div_iff₀ (pow_pos hs _)).mpr (by simpa using hs₁₂)
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · simpa only [p, iteratedDeriv_zero, abs_one, add_div] using
        (abs_sub (1 : ℝ) (χ ((x-y)/s^4))).trans (add_le_add (by simpa only [abs_one] using hone) hsc)
    · rw [show iteratedDeriv j p x = -(iteratedDeriv j (fun t => χ ((t-y)/s^4)) x) by
        rw [show p = (fun t => 1 - χ ((t-y)/s^4)) by rfl,
          iteratedDeriv_const_sub hj₀ 1, ← iteratedDeriv_neg j (fun t => χ ((t-y)/s^4)) x,
          Pi.neg_def]]
      rw [abs_neg, add_div]
      exact hsc.trans (le_add_of_nonneg_left (by positivity))
  refine ⟨hφ.mul hc, ?_, ?_, ?_⟩
  · simp [hχ₀]
  · intro x hx
    have harg : 1 ≤ |(x-y)/s^4| := by
      rw [abs_div, abs_of_pos hw, le_div_iff₀ hw, one_mul]
      exact hx
    simp [hχsupp _ harg]
  · intro j hj x hx
    have hle := norm_iteratedFDeriv_mul_le hφ hc x (by exact_mod_cast hj)
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hle
    refine hle.trans (le_trans (b := ∑ i ∈ Finset.range (j+1),
      (j.choose i : ℝ) * (A/s^181) * ((1+B)/s^12)) ?_ ?_)
    · apply Finset.sum_le_sum
      intro i hi
      simp only [Finset.mem_range] at hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hderφ i (by omega) x hx) (by positivity))
        (hb (j-i) (by omega) x) (abs_nonneg _) (by positivity)
    · rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num only [Nat.cast_ofNat]
      have hpow : (2 : ℝ)^j ≤ 8 := by interval_cases j <;> norm_num
      calc
        2^j * (A/s^181) * ((1+B)/s^12) ≤ 8*(A/s^181)*((1+B)/s^12) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
        _ = 8*A*(1+B)/s^193 := by
          rw [show s^193 = s^181*s^12 by ring]
          ring

/-- The rectangle error still vanishes at the fitting scale after
paying for the three derivatives of the notch. -/
theorem pinned_notch_weak_limit (A B C : ℝ) :
    Tendsto (fun n =>
      (A / anchorScale n ^ 193) *
        (B * (fitScale n * (Real.log n) ^ (1 / 6 : ℝ)) ^ 2 +
         C * n ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) /
      fitScale n) atTop (𝓝 0) := by
  have h₁ := (LeanHalv.power_log_vanishes (p := -207 / 1200) (by norm_num) (1 / 3)).const_mul (A * B)
  have h₂ := (LeanHalv.power_log_vanishes (p := -7 / 1200) (by norm_num) (1 / 2)).const_mul (A * C)
  refine (by simpa only [mul_zero, add_zero] using h₁.add h₂ :
    Tendsto (fun n : ℝ => (A*B)*(n^(-207/1200 : ℝ)*(Real.log n)^(1/3 : ℝ)) +
      (A*C)*(n^(-7/1200 : ℝ)*(Real.log n)^(1/2 : ℝ))) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
  have hn₀ : 0 < n := zero_lt_one.trans hn
  have hlog : 0 < Real.log n := Real.log_pos hn
  rw [anchorScale_pow hn₀.le, fitScale, mul_pow, ← Real.rpow_natCast (Real.log n ^ _) 2,
    ← Real.rpow_mul hlog.le, ← Real.rpow_natCast (n ^ _) 2, ← Real.rpow_mul hn₀.le]
  simp only [div_eq_mul_inv, ← Real.rpow_neg hn₀.le]
  have h₁ : n ^ (-207 / 1200 : ℝ) =
      n ^ (-((-1 / 1200 : ℝ) * 193)) * n ^ ((-1 / 3 : ℝ) * 2) * n ^ (-(-1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    congr 1
    norm_num
  have h₂ : n ^ (-7 / 1200 : ℝ) =
      n ^ (-((-1 / 1200 : ℝ) * 193)) * n ^ (-1 / 2 : ℝ) * n ^ (-(-1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    congr 1
    norm_num
  have hlogPow : (1 / 6 : ℝ) * (2 : ℕ) = 1 / 3 := by norm_num
  simp only [div_eq_mul_inv] at h₁ h₂ hlogPow
  rw [h₁, h₂, hlogPow]
  ring

#print axioms exists_profile_notch_cutoff
#print axioms pinned_notch
#print axioms pinned_notch_weak_limit

private theorem sqrt_integral_sq_le_of_band {f : ℝ → ℝ} {y w U : ℝ}
    (hw : 0 ≤ w) (hU : 0 ≤ U) (hf : Continuous f)
    (hzero : ∀ x ∉ Icc (y-w) (y+w), f x = 0)
    (hbound : ∀ x ∈ Icc (y-w) (y+w), |f x| ≤ U) :
    Real.sqrt (∫ x, f x ^ 2) ≤ Real.sqrt (2*w) * U := by
  let band := Icc (y-w) (y+w)
  have he : band.indicator (fun x => f x ^ 2) = fun x => f x ^ 2 := by
    funext x
    by_cases hx : x ∈ band
    · rw [indicator_of_mem hx]
    · rw [indicator_of_not_mem hx, hzero x hx, zero_pow (by decide : 2 ≠ 0)]
  have hi : IntegrableOn (fun x => f x ^ 2) band := (hf.pow 2).continuousOn.integrableOn_Icc
  have hb (x : ℝ) (hx : x ∈ band) : f x ^ 2 ≤ U ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound x hx) 2
  have hmass : volume.real band = 2*w := by
    dsimp [band]
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]
    ring
  have h := setIntegral_mono_on hi (integrableOn_const.2 (Or.inr measure_Icc_lt_top))
    (measurableSet_Icc (a := y-w) (b := y+w)) hb
  rw [← he, integral_indicator (measurableSet_Icc (a := y-w) (b := y+w))]
  calc
    _ ≤ Real.sqrt ((2*w)*U^2) := by
      apply Real.sqrt_le_sqrt
      simpa only [setIntegral_const, smul_eq_mul, hmass] using h
    _ = Real.sqrt (2*w)*U := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hU]

/-- The two squared-integral bounds for the part removed from the inverse
test. Its support has width `2*s^4`, so each pointwise bound gains
a factor of `sqrt 2*s^2` in the integral norm. -/
theorem pinned_notch_energy {φ χ : ℝ → ℝ} {A B C s y : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hl : 0 ≤ y-s^4) (hr : y+s^4 ≤ 1)
    (hφ : ContDiff ℝ 3 φ) (hχ : ContDiff ℝ 3 χ)
    (hχbound : ∀ u, χ u ∈ Icc 0 1) (hχsupp : ∀ u, 1 ≤ |u| → χ u = 0)
    (hχder : ∀ u, |deriv χ u| ≤ B)
    (hφbound : ∀ x ∈ Icc (0 : ℝ) 1, |φ x| ≤ C/s)
    (hφder : ∀ x ∈ Icc (0 : ℝ) 1, |deriv φ x| ≤ A/s^181) :
    let g (x : ℝ) := φ x * χ ((x-y)/s^4)
    Real.sqrt (∫ x, g x ^ 2) ≤ Real.sqrt 2 * C * s ∧
      Real.sqrt (∫ x, deriv g x ^ 2) ≤ Real.sqrt 2 * (A+C*B) / s^179 := by
  dsimp only
  let w := s^4
  let band := Icc (y-w) (y+w)
  let g (x : ℝ) := φ x * χ ((x-y)/w)
  have hw : 0 < w := pow_pos hs _
  have hunit : band ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hl hr
  have hχs : ContDiff ℝ 3 (fun x => χ ((x-y)/w)) :=
    hχ.comp ((contDiff_id.sub contDiff_const).div contDiff_const (fun _ => hw.ne'))
  have hg : ContDiff ℝ 3 g := hφ.mul hχs
  have hzero (x : ℝ) (hx : x ∉ band) : g x = 0 := by
    have hwx : w ≤ |x-y| := (lt_of_not_ge (fun hx' => hx
      ⟨by linarith [(abs_le.mp hx').1], by linarith [(abs_le.mp hx').2]⟩)).le
    have hcut : 1 ≤ |(x-y)/w| := by rwa [abs_div, abs_of_pos hw, le_div_iff₀ hw, one_mul]
    simp [g, hχsupp _ hcut]
  have hcs (x : ℝ) : |χ ((x-y)/w)| ≤ 1 :=
    (abs_of_nonneg (hχbound _).1).le.trans (hχbound _).2
  have hb (x : ℝ) (hx : x ∈ band) : |g x| ≤ C/s := by
    rw [show g x = φ x * χ ((x-y)/w) by rfl, abs_mul]
    exact (mul_le_mul (hφbound x (hunit hx)) (hcs x) (abs_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  have hzero' (x : ℝ) (hx : x ∉ band) : deriv g x = 0 := by
    have he : g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with z hz
      exact hzero z hz
    rw [he.deriv_eq, deriv_const]
  have hc' : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hbd₁ (x : ℝ) : |deriv (fun t => χ ((t-y)/w)) x| ≤ B/w := by
    have h := scaled_notch_deriv hχ (by decide : 1 ≤ 3) (w := w) y x
    simp only [iteratedDeriv_succ (n := 0), iteratedDeriv_zero, pow_one] at h
    rw [h, abs_mul, abs_of_nonneg (inv_nonneg.mpr hw.le), div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left (hχder _) (inv_nonneg.mpr hw.le)).trans_eq (mul_comm _ _)
  have hd (x : ℝ) (hx : x ∈ band) : |deriv g x| ≤ (A+C*B)/s^181 := by
    have hprod := ((hφ.differentiable (by norm_num) x).hasDerivAt.mul
      (hχs.differentiable (by norm_num) x).hasDerivAt).deriv
    change deriv g x = _ at hprod
    rw [hprod]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul (hφder x (hunit hx)) (hcs x) (abs_nonneg _) (by positivity : 0 ≤ A/s^181)
    have h₂ := mul_le_mul (hφbound x (hunit hx)) (hbd₁ x) (abs_nonneg _) (by positivity : 0 ≤ C/s)
    calc
      _ ≤ (A/s^181)*1 + (C/s)*(B/w) := add_le_add h₁ h₂
      _ = A/s^181 + (C*B)/s^5 := by
        dsimp [w]
        rw [show s^5 = s*s^4 by ring]
        ring
      _ ≤ _ := by
        rw [add_div]
        exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) (pow_pos hs 181)
          (pow_le_pow_of_le_one hs.le hs₁ (by decide : 5 ≤ 181))) _
  have hsqrt : Real.sqrt (2*w) = Real.sqrt 2 * s^2 := by
    dsimp [w]
    rw [show s^4 = (s^2)^2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  change Real.sqrt (∫ x, g x ^ 2) ≤ _ ∧ Real.sqrt (∫ x, deriv g x ^ 2) ≤ _
  constructor
  · refine (sqrt_integral_sq_le_of_band hw.le (by positivity) hg.continuous hzero hb).trans_eq ?_
    rw [hsqrt]
    field_simp [hs.ne']
    ring
  · refine (sqrt_integral_sq_le_of_band hw.le (by positivity) hc' hzero' hd).trans_eq ?_
    rw [hsqrt, show s^181 = s^2*s^179 by ring]
    field_simp [hs.ne']
    ring

#print axioms pinned_notch_energy

/-- Outside a fixed neighborhood of the pin, the row bound alone
controls the removed part of the inverse test. -/
theorem pinned_notch_far_row {J : ℝ → ℝ → ℝ} {s₀ s₁ u m : ℝ → ℝ} {s y x D C H : ℝ}
    (hs : 0 < s) (hD : 0 < D) (hsD : 2*s^4 ≤ D) (hx : D ≤ |x-y|)
    (hl : 0 ≤ y-s^4) (hr : y+s^4 ≤ 1) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hzero : ∀ v ∉ Icc (y-s^4) (y+s^4), u v = 0)
    (hbound : ∀ v ∈ Icc (y-s^4) (y+s^4), |GW.q v*u v| ≤ C/s)
    (hJ : ∀ v ∈ Icc (y-s^4) (y+s^4), |J x v| ≤ H*Real.sqrt (m x)) :
    |LEANANC.infoOnProduct J s₀ s₁ u x| ≤ (4*H*C/D)*Real.sqrt (m x)*s^3 := by
  let band := Icc (y-s^4) (y+s^4)
  let f (v : ℝ) := J x v * (-(GW.q v*u v)/|x-v|)
  have hgap (v : ℝ) (hv : v ∈ band) : D/2 ≤ |x-v| := by
    have hv' : |v-y| ≤ s^4 := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have htri : |x-y| ≤ |x-v| + |v-y| := by
      rw [show x-y = (x-v)+(v-y) by ring]
      exact abs_add_le _ _
    linarith only [hv', htri, hx, hsD]
  have hxout : x ∉ band := by
    intro hx'
    have h := hgap x hx'
    rw [sub_self, abs_zero] at h
    linarith
  have hfzero (v : ℝ) (hv : v ∉ band) : f v = 0 := by simp [f, hzero v hv]
  have he : ∫ v in band, f v = ∫ v in Icc (0 : ℝ) 1, f v := by
    symm
    exact setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Icc
      (Icc_subset_Icc hl hr) (fun v hv => hfzero v hv.2)
  have hinfo : LEANANC.infoOnProduct J s₀ s₁ u x = ∫ v in band, f v := by
    rw [he, LEANANC.infoOnProduct, hzero x hxout]
    simp only [mul_zero, zero_add, zero_sub, f]
  let M := (H*Real.sqrt (m x))*(C/s)/(D/2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hf (v : ℝ) (hv : v ∈ band) : ‖f v‖ ≤ M := by
    have hd := hgap v hv
    have hd' : 0 < |x-v| := (by positivity : 0 < D/2).trans_le hd
    rw [show f v = J x v * (-(GW.q v*u v)/|x-v|) by rfl,
      Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_abs]
    unfold M
    rw [mul_div_assoc]
    exact mul_le_mul (hJ v hv)
      ((div_le_div_of_nonneg_right (hbound v hv) hd'.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hd))
      (by positivity) (by positivity)
  have hnorm := norm_integral_le_of_norm_le
    (integrableOn_const.2 (Or.inr measure_Icc_lt_top) : IntegrableOn (fun _ => M) band)
    ((ae_restrict_mem (measurableSet_Icc (a := y-s^4) (b := y+s^4))).mono hf)
  rw [Real.norm_eq_abs, setIntegral_const, smul_eq_mul] at hnorm
  have hmass : volume.real band = 2*s^4 := by
    dsimp [band]
    rw [Real.volume_real_Icc, max_eq_left (by linarith [pow_nonneg hs.le 4])]
    ring
  rw [hinfo]
  rw [hmass] at hnorm
  refine hnorm.trans_eq ?_
  dsimp [M]
  field_simp [hs.ne', hD.ne']
  ring

/-- The weighted loss times the operator norm of the notch is smaller
than the fitting scale, once the analytic operator bound is available. -/
theorem pinned_notch_pairing_limit (B : ℝ) :
    Tendsto (fun n => B * (fitScale n * (Real.log n)^(1/6 : ℝ)) *
      anchorScale n * (1 + |Real.log (anchorScale n)|) / fitScale n) atTop (𝓝 0) := by
  have h₁ := (LeanHalv.power_log_vanishes (p := -1/1200) (by norm_num) (1/6)).const_mul B
  have h₂ := (LeanHalv.power_log_vanishes (p := -1/1200) (by norm_num) (7/6)).const_mul (B/1200)
  refine (by simpa only [mul_zero, add_zero] using h₁.add h₂ :
    Tendsto (fun n : ℝ => B*(n^(-1/1200 : ℝ)*(Real.log n)^(1/6 : ℝ)) +
      (B/1200)*(n^(-1/1200 : ℝ)*(Real.log n)^(7/6 : ℝ))) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
  have hn₀ : 0 < n := zero_lt_one.trans hn
  have hl := Real.log_pos hn
  have hlogScale : Real.log (anchorScale n) = -(Real.log n / 1200) := by
    rw [anchorScale, Real.log_rpow hn₀]
    ring
  rw [hlogScale, abs_of_nonpos (neg_nonpos.mpr (div_nonneg hl.le (by norm_num))),
    neg_neg, anchorScale, show (-(1/1200) : ℝ) = -1/1200 by ring,
    show (7/6 : ℝ) = 1 + 1/6 by norm_num, Real.rpow_add hl, Real.rpow_one]
  have hh : fitScale n ≠ 0 := (Real.rpow_pos_of_pos hn₀ _).ne'
  field_simp [hh]
  ring

#print axioms pinned_notch_far_row
#print axioms pinned_notch_pairing_limit

end GW.LEANFULLA
