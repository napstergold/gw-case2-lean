import GW.LEANFULLC.CombCollarMeasure
import GW.LEANC3.Smoothing
import GW.LEANFULLC.ReflectedSmoothing

/-! A single smoothing of the enlarged union in S10.2. The bounds
are uniform in the number and overlap of its intervals. -/

open Set MeasureTheory Metric ContinuousLinearMap
open scoped Convolution ContDiff

namespace GW.LEANFULLC

open private finite_lt_smooth compactSupport_iteratedDeriv iteratedDeriv_convolution
  from GW.LEANC3.Smoothing
open private unitBump from GW.LEANFULLC.ReflectedSmoothing

private noncomputable def intervalEnlargement {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (r : ℝ) : Set ℝ :=
  ⋃ j ∈ s, Icc (a j-r) (b j+r)

/-- Smoothing a measurable indicator preserves its value wherever
the indicator is constant throughout the smoothing neighborhood. -/
theorem comb_indicator_cutoff :
    ∃ A ≥ (0:ℝ), ∀ {E : Set ℝ}, MeasurableSet E → ∀ {ε : ℝ}, 0 < ε →
      ∃ χ : ℝ → ℝ, ContDiff ℝ 3 χ ∧
        (∀ x, χ x ∈ Icc 0 1) ∧
        (∀ x c : ℝ, (∀ y, |y-x| ≤ ε/2 → E.indicator (fun _ => 1) y = c) → χ x = c) ∧
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j χ x| ≤ A*(ε⁻¹)^j) := by
  let k : ℝ → ℝ := unitBump.normed volume
  have hkc : ContDiff ℝ ∞ k := unitBump.contDiff_normed
  have hk : HasCompactSupport k := unitBump.hasCompactSupport_normed
  have hk₀ (t : ℝ) : 0 ≤ k t := unitBump.nonneg_normed t
  have hkn : (∫ t, k t) = 1 := unitBump.integral_normed
  have hkz (t : ℝ) (ht : 1 ≤ |t|) : k t = 0 := by
    by_contra h
    have hm : t ∈ Function.support (unitBump.normed volume) := h
    rw [unitBump.support_normed_eq] at hm
    exact (not_lt_of_ge ht) (by simpa [unitBump, mem_ball, Real.dist_eq] using hm)
  let cost (j : ℕ) := ∫ t, |iteratedDeriv j k t|
  let C := ∑ j ∈ Finset.range 4, cost j
  have hc₀ (j : ℕ) : 0 ≤ cost j := integral_nonneg fun _ => abs_nonneg _
  have hc (j : ℕ) (hj : j ≤ 3) : cost j ≤ C :=
    Finset.single_le_sum (fun l _ => hc₀ l) (Finset.mem_range.mpr (by omega))
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hc₀ j)
  refine ⟨8*C, by positivity, ?_⟩
  intro E hE ε hε
  let r := ε/2
  have hr : 0 < r := by positivity
  let g : ℝ → ℝ := ((fun x : ℝ => r*x) ⁻¹' E).indicator (fun _ => 1)
  have hm : Measurable g := measurable_const.indicator (hE.preimage (measurable_const.mul measurable_id))
  have hg₀ (x : ℝ) : g x ∈ Icc 0 1 := by
    by_cases h : r*x ∈ E <;> simp [g,h]
  have hg : LocallyIntegrable g volume := (locallyIntegrable_const (μ := volume) (1:ℝ)).mono
    hm.aestronglyMeasurable (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hg₀ x).1, abs_one] using (hg₀ x).2)
  let w := k ⋆[lsmul ℝ ℝ, volume] g
  let χ (x : ℝ) := w (r⁻¹*x)
  have hw : ContDiff ℝ 3 w :=
    hk.contDiff_convolution_left _ (hkc.of_le (finite_lt_smooth 3).le) hg
  have hχ (x : ℝ) : χ x = ∫ t, k t * g (r⁻¹*x-t) := by
    simp only [χ,w,convolution_lsmul,smul_eq_mul]
  have harg (x t : ℝ) : r*(r⁻¹*x-t) = x-r*t := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hdisp (x t : ℝ) (ht : |t| < 1) : |x-r*t-x| ≤ r := by
    rw [show x-r*t-x = -(r*t) by ring, abs_neg,abs_mul,abs_of_pos hr]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.le hr.le
  have hi : Integrable k := hkc.continuous.integrable_of_hasCompactSupport hk
  have hi' (x : ℝ) : Integrable (fun t => k t * g (r⁻¹*x-t)) :=
    hi.mono' (hkc.continuous.measurable.mul (hm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [norm_mul,Real.norm_of_nonneg (hk₀ t),Real.norm_of_nonneg (hg₀ _).1]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hg₀ (r⁻¹*x-t)).2 (hk₀ t))
  refine ⟨χ, hw.comp (contDiff_const.mul contDiff_id), ?_, ?_, ?_⟩
  · intro x
    rw [hχ]
    exact ⟨integral_nonneg fun t => mul_nonneg (hk₀ t) (hg₀ _).1,
      hkn ▸ integral_mono (hi' x) hi (fun t => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hg₀ (r⁻¹*x-t)).2 (hk₀ t))⟩
  · intro x c hc
    rw [hχ, ← one_mul c, ← hkn, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : |t| < 1
    · have he (z : ℝ) : g z = E.indicator (fun _ => 1) (r*z) := by
        by_cases hh : r*z ∈ E <;> simp [g,hh]
      rw [he, harg, hc _ (hdisp x t ht)]
    · simp [hkz t (le_of_not_gt ht)]
  · intro j hj x
    have hkv : Continuous (iteratedDeriv j k) :=
      hkc.continuous_iteratedDeriv j (finite_lt_smooth j).le
    have hjInt : Integrable (fun t => |iteratedDeriv j k t|) :=
      (hkv.integrable_of_hasCompactSupport (compactSupport_iteratedDeriv hk j)).abs
    have hwB (z : ℝ) : |iteratedDeriv j w z| ≤ cost j := by
      dsimp only [w,cost]
      rw [iteratedDeriv_convolution hk hkc hg,convolution_lsmul,← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le hjInt
      filter_upwards with t
      rw [smul_eq_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hg₀ _).1]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hg₀ (z-t)).2 (abs_nonneg _)
    change |iteratedDeriv j (fun y => w (r⁻¹*y)) x| ≤ _
    rw [iteratedDeriv_comp_const_mul (n := j) (hw.of_le (by exact_mod_cast hj)) r⁻¹]
    change |(r⁻¹)^j * iteratedDeriv j w (r⁻¹*x)| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity),
      show r⁻¹ = 2*ε⁻¹ by dsimp [r]; field_simp, mul_pow]
    calc
      _ ≤ (2^j * (ε⁻¹)^j)*C := mul_le_mul_of_nonneg_left ((hwB _).trans (hc _ hj)) (by positivity)
      _ = (2^j*C)*(ε⁻¹)^j := by ring
      _ ≤ (8*C)*(ε⁻¹)^j := by
        gcongr
        exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans_eq (by norm_num)

/-- Smooth the indicator of the half-width enlargement of the full
union. The cutoff is one on the closed intervals and zero off the
full-width enlargement. One normalized convolution suffices even
if the enlarged intervals overlap. -/
theorem comb_interval_union_cutoff :
    ∃ A ≥ (0:ℝ), ∀ {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {ε : ℝ}, 0 < ε →
      ∃ χ : ℝ → ℝ, ContDiff ℝ 3 χ ∧
        (∀ x, χ x ∈ Icc 0 1) ∧
        (∀ x ∈ ⋃ j ∈ s, Icc (a j) (b j), χ x = 1) ∧
        (∀ x ∉ ⋃ j ∈ s, Icc (a j-ε) (b j+ε), χ x = 0) ∧
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j χ x| ≤ A*(ε⁻¹)^j) := by
  obtain ⟨A,hA,hsm⟩ := comb_indicator_cutoff
  refine ⟨A,hA,?_⟩
  intro ι s a b ε hε
  let E := intervalEnlargement s a b (ε/2)
  have hE : MeasurableSet E := MeasurableSet.biUnion s.finite_toSet.countable
    (fun _ _ => measurableSet_Icc)
  obtain ⟨χ,hχ,hχB,hχloc,hχD⟩ := hsm hE hε
  refine ⟨χ,hχ,hχB,?_,?_,hχD⟩
  · intro x hx
    apply hχloc
    intro y hy
    obtain ⟨j,hjs,hj⟩ := mem_iUnion₂.mp hx
    have hd := abs_le.mp hy
    apply indicator_of_mem
    exact mem_iUnion₂.mpr ⟨j,hjs,by
      exact ⟨by linarith only [hj.1,hd.1],by linarith only [hj.2,hd.2]⟩⟩
  · intro x hx
    apply hχloc
    intro y hy
    apply indicator_of_not_mem
    intro hm
    obtain ⟨j,hjs,hj⟩ := mem_iUnion₂.mp hm
    have hd := abs_le.mp hy
    exact hx (mem_iUnion₂.mpr ⟨j,hjs,by
      exact ⟨by linarith only [hj.1,hd.2],by linarith only [hj.2,hd.1]⟩⟩)

#print axioms comb_indicator_cutoff
#print axioms comb_interval_union_cutoff

end GW.LEANFULLC
