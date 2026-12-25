import GW.LEANFULLC.RoughAnchorEquation
import GW.LEANC3.Smoothing

/-! The second smoothing in S6.3 uses the constant extension of the ridge
solution. The averaged test keeps the original height and slope. -/

open Set MeasureTheory Metric ContinuousLinearMap
open scoped NNReal Convolution ContDiff

namespace GW.LEANFULLC

private abbrev I := LEANANC.unitInterval
open private finite_lt_smooth compactSupport_iteratedDeriv iteratedDeriv_convolution from GW.LEANC3.Smoothing
open private unitBump from GW.LEANFULLC.ReflectedSmoothing

theorem constant_extension_lipschitz {f : C(↑I, ℝ)} {L : ℝ≥0}
    (h : ∀ x ∈ I, ∀ y ∈ I,
      |LEANANC.extend f x - LEANANC.extend f y| ≤ (L : ℝ) * |x-y|) :
    LipschitzWith L (LEANANC.extend f) := by
  let p := projIcc (0 : ℝ) 1 zero_le_one
  have hp : LipschitzWith 1 p := LipschitzWith.projIcc zero_le_one
  have he (x : ℝ) : LEANANC.extend f (p x) = LEANANC.extend f x := by
    unfold LEANANC.extend
    rw [projIcc_of_mem zero_le_one (p x).property]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← he x, ← he y]
  apply (h _ (p x).property _ (p y).property).trans
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] using hp.dist_le_mul x y

theorem bounded_anchor_smoothing_orders :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℝ} {L : ℝ≥0} {F ε : ℝ},
      0 < ε → 0 ≤ F → LipschitzWith L f → (∀ x, f x ∈ Icc 0 F) →
      ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ LipschitzWith L u ∧
        (∀ x, u x ∈ Icc 0 F) ∧ (∀ x, |u x - f x| ≤ (L : ℝ) * ε) ∧
        ∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ A * F * (ε⁻¹)^j := by
  let k : ℝ → ℝ := unitBump.normed volume
  have hkc : ContDiff ℝ ∞ k := unitBump.contDiff_normed
  have hk := unitBump.hasCompactSupport_normed (μ := (volume : Measure ℝ))
  let cost (j : ℕ) := ∫ t, |iteratedDeriv j k t|
  let A := ∑ j ∈ Finset.range 4, cost j
  have hcost₀ (j : ℕ) : 0 ≤ cost j := integral_nonneg fun _ => abs_nonneg _
  have hcost (j : ℕ) (hj : j ≤ 3) : cost j ≤ A :=
    Finset.single_le_sum (fun i _ => hcost₀ i) (Finset.mem_range.mpr (by omega))
  refine ⟨A, Finset.sum_nonneg (fun j _ => hcost₀ j), ?_⟩
  intro f L F ε hε hF hf hfb
  let g (x : ℝ) := f (ε * x)
  let v := k ⋆[lsmul ℝ ℝ, volume] g
  let u (x : ℝ) := v (ε⁻¹ * x)
  have hg : Continuous g := hf.continuous.comp (continuous_const.mul continuous_id)
  have hvc : ContDiff ℝ 3 v :=
    hk.contDiff_convolution_left _ (hkc.of_le (finite_lt_smooth 3).le) hg.locallyIntegrable
  have hki (x : ℝ) : Integrable (fun t => k t * g (x - t)) :=
    (hkc.continuous.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hk.mul_right
  have hk₀ (t : ℝ) : 0 ≤ k t := unitBump.nonneg_normed t
  have hkn : (∫ t, k t) = 1 := unitBump.integral_normed
  have hu (x : ℝ) : u x = ∫ t, k t * g (ε⁻¹ * x - t) := by
    simp only [u, v, convolution_lsmul, smul_eq_mul]
  refine ⟨u, hvc.comp (contDiff_const.mul contDiff_id), LipschitzWith.of_dist_le_mul ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [dist_eq_norm, hu x, hu y, ← integral_sub (hki _) (hki _)]
    calc
      _ ≤ ∫ t, k t * ((L : ℝ) * dist x y) := by
        apply norm_integral_le_of_norm_le
          ((hkc.continuous.integrable_of_hasCompactSupport hk).mul_const _)
        filter_upwards with t
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hk₀ t), ← dist_eq_norm]
        apply mul_le_mul_of_nonneg_left _ (hk₀ t)
        apply (hf.dist_le_mul _ _).trans_eq
        dsimp only [g]
        congr 1
        simp only [Real.dist_eq]
        congr 1
        field_simp
      _ = _ := by rw [integral_mul_const, hkn, one_mul]
  · intro x
    rw [hu]
    refine ⟨integral_nonneg (fun t => mul_nonneg (hk₀ t) (hfb _).1), ?_⟩
    calc
      _ ≤ ∫ t, k t * F := integral_mono (hki _)
        ((hkc.continuous.integrable_of_hasCompactSupport hk).mul_const _)
        (fun t => mul_le_mul_of_nonneg_left (hfb _).2 (hk₀ t))
      _ = F := by rw [integral_mul_const, hkn, one_mul]
  · intro x
    have hx : g (ε⁻¹ * x) = f x := by simp [g, ← mul_assoc, hε.ne']
    rw [← Real.dist_eq, ← hx]
    apply unitBump.dist_normed_convolution_le hg.aestronglyMeasurable
    intro z hz
    apply (hf.dist_le_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    rw [mem_ball, Real.dist_eq] at hz
    simpa only [g, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hε, mul_one] using
      (mul_le_mul_of_nonneg_left hz.le hε.le : _ ≤ ε * 1)
  · intro j hj x
    have hkv : Continuous (iteratedDeriv j k) := hkc.continuous_iteratedDeriv j (finite_lt_smooth j).le
    have hi : Integrable (fun t => |iteratedDeriv j k t| * F) :=
      (hkv.integrable_of_hasCompactSupport (compactSupport_iteratedDeriv hk j)).abs.mul_const _
    have hv (z : ℝ) : |iteratedDeriv j v z| ≤ cost j * F := by
      dsimp only [v, cost]
      rw [iteratedDeriv_convolution hk hkc hg.locallyIntegrable, convolution_lsmul,
        ← Real.norm_eq_abs, ← integral_mul_const]
      apply norm_integral_le_of_norm_le hi
      filter_upwards with t
      rw [smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hfb _).1]
      exact mul_le_mul_of_nonneg_left (hfb _).2 (abs_nonneg _)
    change |iteratedDeriv j (fun y => v (ε⁻¹ * y)) x| ≤ _
    rw [iteratedDeriv_comp_const_mul (n := j) (hvc.of_le (by exact_mod_cast hj)) ε⁻¹]
    change |(ε⁻¹)^j * iteratedDeriv j v (ε⁻¹ * x)| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (ε⁻¹)^j * (cost j * F) := mul_le_mul_of_nonneg_left (hv _) (by positivity)
      _ ≤ (ε⁻¹)^j * (A * F) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcost j hj) hF) (by positivity)
      _ = _ := by ring

theorem bounded_anchor_smoothing :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℝ} {L : ℝ≥0} {F ε : ℝ},
      0 < ε → ε ≤ 1 → 0 ≤ F → LipschitzWith L f → (∀ x, f x ∈ Icc 0 F) →
      ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ LipschitzWith L u ∧
        (∀ x, u x ∈ Icc 0 F) ∧ (∀ x, |u x - f x| ≤ (L : ℝ) * ε) ∧
        ∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ A * F * (ε⁻¹)^3 := by
  obtain ⟨A,hA,hs⟩ := bounded_anchor_smoothing_orders
  refine ⟨A,hA,?_⟩
  intro f L F ε hε hε₁ hF hf hfb
  obtain ⟨u,huc,hul,huB,huclose,huD⟩ := hs hε hF hf hfb
  refine ⟨u,huc,hul,huB,huclose,?_⟩
  intro j hj x
  exact (huD j hj x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ((one_le_inv₀ hε).mpr hε₁) hj) (mul_nonneg hA hF))

#print axioms bounded_anchor_smoothing_orders

/-- The paper's scales give the derivative cost `S ^ (-P)`. -/
theorem rough_smoothing_scales {S γ : ℝ} (hS : 0 < S) (hS₁ : S ≤ 1) (hγ : 0 < γ) :
    let α := γ / (1 + γ)
    let P := 1 + 768 / (α * γ)
    let τ := S ^ (8 / α)
    let δ := τ ^ (8 / γ)
    let ε := δ ^ (4 : ℕ)
    0 < τ ∧ 0 < δ ∧ 0 < ε ∧ ε ≤ 1 ∧
      S⁻¹ * (ε⁻¹)^3 = S ^ (-P) := by
  intro α P τ δ ε
  have hα : 0 < α := by dsimp [α]; positivity
  have hτ : 0 < τ := Real.rpow_pos_of_pos hS _
  have hτ₁ : τ ≤ 1 := Real.rpow_le_one hS.le hS₁ (by positivity)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hτ _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one hτ.le hτ₁ (by positivity)
  refine ⟨hτ, hδ, pow_pos hδ 4, pow_le_one₀ hδ.le hδ₁, ?_⟩
  have hε : ε = S ^ (256 / (α * γ)) := by
    change ((S ^ (8 / α)) ^ (8 / γ)) ^ (4 : ℕ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le, ← Real.rpow_mul hS.le]
    congr 1
    push_cast
    field_simp
    ring
  rw [hε, ← Real.rpow_neg hS.le, ← Real.rpow_natCast, ← Real.rpow_mul hS.le,
    ← Real.rpow_neg_one, ← Real.rpow_add hS]
  congr 1
  dsimp [P]
  ring

theorem rough_anchor_test :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : C(↑I, ℝ)} {L : ℝ≥0} {C S γ : ℝ},
      0 < S → S ≤ 1 → 0 < γ → 0 ≤ C →
      (∀ x : ↑I, f x ∈ Icc 0 (C/S)) →
      (∀ x ∈ I, ∀ y ∈ I,
        |LEANANC.extend f x - LEANANC.extend f y| ≤ (L : ℝ) * |x-y|) →
      let α := γ / (1 + γ)
      let P := 1 + 768 / (α * γ)
      let τ := S ^ (8 / α)
      let δ := τ ^ (8 / γ)
      let ε := δ ^ (4 : ℕ)
      ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ LipschitzWith L u ∧
        (∀ x, u x ∈ Icc 0 (C/S)) ∧ (∀ x, |u x - LEANANC.extend f x| ≤ (L : ℝ) * ε) ∧
        ContDiff ℝ 3 (fun x => q x * u x) ∧ q 0 * u 0 = 0 ∧ q 1 * u 1 = 0 ∧
        ∀ j ≤ 3, ∀ x ∈ I,
          |iteratedDeriv j (fun x => q x * u x) x| ≤ A * C * S ^ (-P) := by
  obtain ⟨B, hB, hs⟩ := bounded_anchor_smoothing
  obtain ⟨Q, hQ, hproduct⟩ := LEANC3.quantitative_endpoint_product
  refine ⟨Q * B, by positivity, ?_⟩
  intro f L C S γ hS hS₁ hγ hC hf hL α P τ δ ε
  obtain ⟨_, _, hε, hε₁, hscale⟩ := rough_smoothing_scales hS hS₁ hγ
  obtain ⟨u, huc, huL, huF, huε, huD⟩ :=
    hs hε hε₁ (div_nonneg hC hS.le) (constant_extension_lipschitz hL)
      (fun x => hf (projIcc (0 : ℝ) 1 zero_le_one x))
  have hq : ContDiff ℝ 3 q := contDiff_id.mul (contDiff_const.sub contDiff_id)
  refine ⟨u, huc, huL, huF, huε, hq.mul huc, by simp [q], by simp [q], ?_⟩
  intro j hj x hx
  calc
    _ ≤ Q * (B * (C/S) * (ε⁻¹)^3) :=
      hproduct (by positivity) huc (fun i hi z _ => huD i hi z) j hj x hx
    _ = (Q * B) * C * (S⁻¹ * (ε⁻¹)^3) := by rw [div_eq_mul_inv]; ring
    _ = _ := by rw [hscale]

#print axioms constant_extension_lipschitz
#print axioms bounded_anchor_smoothing
#print axioms rough_smoothing_scales
#print axioms rough_anchor_test

end GW.LEANFULLC
