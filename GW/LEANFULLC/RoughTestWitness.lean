import GW.LEANFULLC.AnchorTest

/-! Construct the (R3) test from the solution of the actual (R6) equation. -/

open Set MeasureTheory
open scoped NNReal ContDiff

namespace GW.LEANFULLC

open LEANANC (rowMeasure)
open LEANANCH (cutoffForcing)
private abbrev I := LEANANC.unitInterval

set_option maxHeartbeats 500000 in
theorem rough_ridge_test_witness :
    ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧
    ∀ {J : ℝ × ℝ → ℝ}, Measurable J →
    ∀ {M t y D c S γ : ℝ}, 0 ≤ M →
      (∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) →
      0 < D → 0 < c → 0 ≤ t-4*D → t+4*D ≤ 1 →
      (∀ x v, |x-t| ≤ 4*D → |v-t| ≤ 4*D → c ≤ J (x,v)) →
      |y-t| ≤ D → 0 < S → S ≤ 1 → 0 < γ →
    ∀ {χ η : ℝ → ℝ}, Measurable χ → Measurable η →
      (∀ d, χ d ∈ I) → (∀ d, η d ∈ I) →
      (∀ d ∈ I, χ d = 0) → (∀ d, 2*D < d → η d = 0) →
    let α := γ / (1 + γ)
    let P := 1 + 768 / (α * γ)
    let τ := S ^ (8 / α)
    let δ := τ ^ (8 / γ)
    let ε := δ ^ (4 : ℕ)
    let C := M/(c*(D/2)^2)
    let H := Real.log (2/ε)
    let L := B*(M/S+M*(C/S)+4*M*(C/S)*H)/(τ*δ)
    let β := reflectedSmooth δ (roughBeta J)
    let g := reflectedSmooth δ (cutoffForcing (fun x v => J (x,v)) χ η y S)
    let w := roughSmoothedJump δ τ J
    ∃ (f : C(↑I, ℝ)) (u : ℝ → ℝ) (D_f : ℝ≥0), (D_f : ℝ) = L ∧
      (∀ x : ↑I, f x ∈ Icc 0 (C/S)) ∧
      (∀ x ∈ I, g x = (τ + β x) * LEANANC.extend f x +
        ∫ v, w x v * ((LEANANC.extend f x - LEANANC.extend f v)/(|x-v|+ε)) ∂rowMeasure) ∧
      LipschitzWith D_f (LEANANC.extend f) ∧
      ContDiff ℝ 3 u ∧ LipschitzWith D_f u ∧
      (∀ x, u x ∈ Icc 0 (C/S)) ∧
      (∀ x, |u x - LEANANC.extend f x| ≤ (D_f : ℝ) * ε) ∧
      ContDiff ℝ 3 (fun x => q x * u x) ∧ q 0 * u 0 = 0 ∧ q 1 * u 1 = 0 ∧
      ∀ j ≤ 3, ∀ x ∈ I, |iteratedDeriv j (fun x => q x * u x) x| ≤ A * C * S ^ (-P) := by
  obtain ⟨B,hB,hsolve⟩ := reflected_rough_ridge_solution
  obtain ⟨A,hA,htest⟩ := rough_anchor_test
  refine ⟨B,A,hB,hA,?_⟩
  intro J hJ M t y D c S γ hM hcap hD hc hlo hhi hfloor hy hS hS₁ hγ
    χ η hmχ hmη hχ hη hχ₀ hη₀ α P τ δ ε C H L β g w
  have hscales : 0 < τ ∧ 0 < δ ∧ 0 < ε ∧ ε ≤ 1 ∧ S⁻¹ * (ε⁻¹)^3 = S ^ (-P) :=
    rough_smoothing_scales hS hS₁ hγ
  obtain ⟨hτ,hδ,hε,hε₁,_⟩ := hscales
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hH : 0 ≤ H := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  have hL : 0 ≤ L :=
    div_nonneg (mul_nonneg hB (add_nonneg (add_nonneg (div_nonneg hM hS.le)
      (mul_nonneg hM (div_nonneg hC hS.le)))
      (mul_nonneg (by positivity) hH))) (mul_nonneg hτ.le hδ.le)
  let D_f : ℝ≥0 := ⟨L,hL⟩
  have hheight : (M/S)/(c*(D/2)^2) = C/S := by
    dsimp only [C]
    rw [div_div, div_div, mul_comm S]
  obtain ⟨f,hf,heq,hLip⟩ := hsolve hJ (δ := δ) (τ := τ) (ε := ε)
    hM hcap hD hc hlo hhi hfloor hy hS hδ hτ hε hε₁
    hmχ hmη hχ hη hχ₀ hη₀
  simp only [hheight] at hf hLip
  have hLip' (x : ℝ) (hx : x ∈ I) (z : ℝ) (hz : z ∈ I) :
      |LEANANC.extend f x - LEANANC.extend f z| ≤ (D_f : ℝ) * |x-z| := by
    exact hLip z hz x hx
  obtain ⟨u,huc,huL,huF,huε,hq,hq0,hq1,huD⟩ :=
    htest (L := D_f) (C := C) hS hS₁ hγ hC hf hLip'
  exact ⟨f,u,D_f,rfl,hf,heq,constant_extension_lipschitz hLip',huc,huL,huF,huε,hq,hq0,hq1,huD⟩

#print axioms rough_ridge_test_witness

end GW.LEANFULLC
