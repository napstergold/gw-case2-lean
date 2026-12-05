import GW.LEANANCH2.Event
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Set Filter Metric
open scoped Topology

namespace GW.LEANANCH2

private abbrev I := Icc (0 : ℝ) 1

/-- A single smooth step supplies both radial cutoffs. Its derivative
vanishes outside a compact interval and is globally bounded. -/
theorem exists_anchor_cutoffs {D : ℝ} (hD : 0 < D) :
    ∃ χ ω χ' ω' : ℝ → ℝ, ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
      (∀ d, χ d ∈ I) ∧ (∀ d, ω d ∈ I) ∧
      (∀ d ∈ I, χ d = 0) ∧ (∀ d, 2 ≤ d → χ d = 1) ∧
      (∀ d, 2*D ≤ d → ω d = 0) ∧ (∀ d, d ≤ D → ω d = 1) ∧
      (∀ d, HasDerivAt χ (χ' d) d) ∧ (∀ d, HasDerivAt ω (ω' d) d) ∧
      Continuous χ' ∧ Continuous ω' ∧ (∀ d, |χ' d| ≤ U) ∧ (∀ d, |ω' d| ≤ V) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let χ (x : ℝ) := if 0 < x then 1-b x else 0
  let ω (x : ℝ) := 1-χ (x/D)
  have hz (x : ℝ) (hx : x ≤ 1) : χ x = 0 := by
    by_cases hp : 0 < x
    · have hb : b x = 1 :=
        b.one_of_mem_closedBall (by simpa [b, Real.dist_eq, abs_of_pos hp] using hx)
      simp [χ, hp, hb]
    · simp [χ, hp]
  have ho (x : ℝ) (hx : 2 ≤ x) : χ x = 1 := by
    have hp : 0 < x := by linarith
    have hb : b x = 0 := b.zero_of_le_dist (by simpa [b, Real.dist_eq, abs_of_pos hp] using hx)
    simp [χ, hp, hb]
  have hχ : ContDiff ℝ 1 χ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : 0 < x
    · apply (contDiff_const.sub b.contDiff).contDiffAt.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with t ht
      exact if_pos ht
    · apply (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (show x < 1 by linarith [le_of_not_gt h])] with t ht
      exact hz t (mem_Iio.mp ht).le
  have hχr (t : ℝ) : χ t ∈ I := by
    by_cases ht : 0 < t
    · rw [show χ t = 1-b t from if_pos ht]
      exact ⟨sub_nonneg.mpr b.le_one, by linarith [b.nonneg' t]⟩
    · simp [χ, ht]
  have hχ' : Continuous (deriv χ) := hχ.continuous_deriv (by norm_num)
  obtain ⟨U, hU⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 2)).bddAbove_image
    (f := fun x => |deriv χ x|) hχ'.abs.continuousOn
  have hU₀ : 0 ≤ U := (abs_nonneg (deriv χ 0)).trans
    (hU (mem_image_of_mem _ (by simp : (0:ℝ) ∈ Icc (0:ℝ) 2)))
  have hbχ (x : ℝ) : |deriv χ x| ≤ U := by
    by_cases hx : x ∈ Icc (0 : ℝ) 2
    · exact hU (mem_image_of_mem _ hx)
    · have he : deriv χ x = 0 := by
        rcases lt_or_ge x 0 with h | h
        · have hf : χ =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds h] with y hy
            exact hz y (by linarith [mem_Iio.mp hy])
          rw [hf.deriv_eq, deriv_const]
        · have h₂ : 2 < x := lt_of_not_ge (fun h₂ => hx ⟨h,h₂⟩)
          have hf : χ =ᶠ[𝓝 x] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds h₂] with y hy
            exact ho y (mem_Ioi.mp hy).le
          rw [hf.deriv_eq, deriv_const]
      rwa [he, abs_zero]
  let ω' (x : ℝ) := -(deriv χ (x/D) / D)
  have hχd (x : ℝ) : HasDerivAt χ (deriv χ x) x :=
    (hχ.differentiable (by norm_num) x).hasDerivAt
  refine ⟨χ, ω, deriv χ, ω', U, U/D, hU₀, div_nonneg hU₀ hD.le, hχr, ?_,
    fun x hx => hz x hx.2, ho, ?_, ?_, hχd, ?_, hχ', ?_, hbχ, ?_⟩
  · intro t
    obtain ⟨h₀,h₁⟩ := hχr (t/D)
    exact ⟨sub_nonneg.mpr h₁,by dsimp [ω]; linarith⟩
  · intro t ht
    simp [ω, ho _ ((le_div_iff₀ hD).mpr ht)]
  · intro t ht
    have hh : t / D ≤ 1 := (div_le_iff₀ hD).mpr (by simpa only [one_mul] using ht)
    simp [ω, hz _ hh]
  · intro t
    have ht := (hχd (t/D)).comp t ((hasDerivAt_id t).div_const D)
    simpa [Function.comp_def, div_eq_mul_inv, ω, ω'] using ht.const_sub (1:ℝ)
  · exact ((hχ'.comp (continuous_id.div_const D)).div_const D).neg
  · intro t
    dsimp [ω']
    rw [abs_neg, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right (hbχ _) hD.le

#print axioms exists_anchor_cutoffs

end GW.LEANANCH2
