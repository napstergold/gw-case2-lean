import GW.LEANFULLC.RoughCoefficients
import GW.LEANFULLC.SmoothedRidgeSlope

/-! The solution and its slope for the specific coefficients of (R6). -/

open Set MeasureTheory

namespace GW.LEANFULLC

open LEANANC (rowMeasure extend)
open LEANANCH (cutoffForcing)
private abbrev I := LEANANC.unitInterval
open private extend_coe from GW.LEANANC.Anchor

set_option maxHeartbeats 650000 in
theorem reflected_rough_ridge_solution :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J : ℝ × ℝ → ℝ}, Measurable J →
    ∀ {M t y D c S δ τ ε : ℝ}, 0 ≤ M →
      (∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) →
      0 < D → 0 < c → 0 ≤ t-4*D → t+4*D ≤ 1 →
      (∀ x v, |x-t| ≤ 4*D → |v-t| ≤ 4*D → c ≤ J (x,v)) →
      |y-t| ≤ D → 0 < S → 0 < δ → 0 < τ → 0 < ε → ε ≤ 1 →
    ∀ {χ ω : ℝ → ℝ}, Measurable χ → Measurable ω →
      (∀ d, χ d ∈ I) → (∀ d, ω d ∈ I) →
      (∀ d ∈ I, χ d = 0) → (∀ d, 2*D < d → ω d = 0) →
    let F := (M/S)/(c*(D/2)^2)
    let β := reflectedSmooth δ (roughBeta J)
    let g := reflectedSmooth δ (cutoffForcing (fun x v => J (x,v)) χ ω y S)
    let w := roughSmoothedJump δ τ J
    ∃ f : C(↑I, ℝ), (∀ x : ↑I, f x ∈ Icc 0 F) ∧
      (∀ x ∈ I, g x = (τ + β x) * extend f x +
        ∫ v, w x v * ((extend f x-extend f v)/(|x-v|+ε)) ∂rowMeasure) ∧
      ∀ x ∈ I, ∀ z ∈ I, |extend f z - extend f x| ≤
        (C*(M/S+M*F+4*M*F*Real.log (2/ε))/(τ*δ)) * |z-x| := by
  obtain ⟨C,hC,hslope⟩ := reflected_ridge_slope
  refine ⟨C,hC,?_⟩
  intro J hJ M t y D c S δ τ ε hM hcap hD hc hlo hhi hfloor hy hS hδ hτ hε hε₁
    χ ω hmχ hmω hχ hω hχ₀ hω₀ F β g w
  obtain ⟨f,hf,heq⟩ := reflected_rough_ridge_height hJ hM hcap hD hc hlo hhi hfloor
    hy hS hδ hτ hε hmχ hmω hχ hω hχ₀ hω₀
  let K (p : ℝ × ℝ) := trimmedVisits J τ p * GW.q p.2
  have hK : Measurable K := (trimmedVisits_measurable hJ τ).mul
    ((continuous_id.mul (continuous_const.sub continuous_id)).measurable.comp measurable_snd)
  have hKb (p) (hp : p ∈ I ×ˢ I) : K p ∈ Icc 0 M := by
    have hj := hcap p hp
    have h := trimmedVisits_bounds τ hj.1
    have hq₀ : 0 ≤ GW.q p.2 := mul_nonneg hp.2.1 (sub_nonneg.mpr hp.2.2)
    have hq₁ : GW.q p.2 ≤ 1 :=
      (mul_le_of_le_one_right hp.2.1 (by linarith [hp.2.1] : 1-p.2 ≤ 1)).trans hp.2.2
    exact ⟨mul_nonneg h.1 hq₀, ((mul_le_of_le_one_right h.1 hq₁).trans h.2).trans hj.2⟩
  have hKw (x v : ℝ) : reflectedSmooth δ (fun z => K (z,v)) x = w x v := by
    change reflectedSmooth δ (fun z => trimmedVisits J τ (z,v) * GW.q v) x =
      reflectedSmooth δ (fun z => trimmedVisits J τ (z,v)) x * GW.q v
    simp_rw [mul_comm _ (GW.q v), reflectedSmooth_mul]
  have hy' : y ∈ I := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hy
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hgm,hgb⟩ := rough_cutoff_data hJ hM hcap hy' hS hmχ hmω hχ hω hχ₀
  have hf' : ContinuousOn (extend f) I :=
    (f.continuous.comp continuous_projIcc).continuousOn
  have hfb (x) (hx : x ∈ I) : |extend f x| ≤ F := by
    have hh := hf ⟨x,hx⟩
    change |extend f (⟨x,hx⟩ : ↑I)| ≤ F
    rw [extend_coe, abs_of_nonneg hh.1]
    exact hh.2
  refine ⟨f,hf,heq,?_⟩
  apply hslope hδ hτ hε hε₁ (show 0 ≤ F by positivity) hM hM (by positivity)
    hK (roughBeta_measurable hJ) hgm hKb (fun _ hx => roughBeta_bounds hJ hcap hx)
    (fun x hx => by rw [abs_of_nonneg (hgb x hx).1]; exact (hgb x hx).2) hf' hfb
  intro x hx
  simpa only [hKw] using heq x hx

#print axioms reflected_rough_ridge_solution

end GW.LEANFULLC
