import GW.LEANINT9.Bump

/-! The same smooth test supplies every annular score equation. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace GW.LEANFULLA

/-- The normalized radial bump has scaled tests with uniform bounds through
the third derivative. -/
theorem mixed_scaled_annular_bump :
    ∃ φ : ℝ → ℝ, LEANANN.RadialBump φ ∧ ∃ K ≥ (0 : ℝ),
      ∀ (y : ℝ) {s : ℝ}, 0 < s →
        ∃ ψ ψ₁ ψ₂ : ℝ → ℝ,
          let f := fun t : ℝ => φ (|t-y|/s)
          (∀ t, 2*s < |t-y| → f t = 0) ∧
          (∀ t, 2*s < |t-y| → ψ t = 0) ∧
          (∀ t, HasDerivAt f (ψ t) t) ∧ (∀ t, HasDerivAt ψ (ψ₁ t) t) ∧
          (∀ t, HasDerivAt ψ₁ (ψ₂ t) t) ∧ Continuous ψ₂ ∧
          (∀ t, |f t| ≤ K) ∧ (∀ t, |ψ t| ≤ K/s) ∧
          (∀ t, |ψ₁ t| ≤ K/(s*s)) ∧ (∀ t, |ψ₂ t| ≤ K/(s*s^2)) ∧
          (∀ t, 0 ≤ f t) ∧ ∫ t in Icc (y-3*s) (y+3*s), f t = s := by
  obtain ⟨φ, hφ, hg, hmass⟩ := LEANINT9.smooth_radial_bump
  let g (x : ℝ) := φ |x|
  change ContDiff ℝ ∞ g at hg
  have hgs (x : ℝ) (hx : 2 < |x|) : g x = 0 := hφ.zero_off_band _ (Or.inr hx.le)
  have hg₀ : HasCompactSupport g := by
    change IsCompact (closure (Function.support g))
    refine (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ isClosed_Icc
    intro x hx
    exact abs_le.mp (le_of_not_gt fun h => hx (hgs x h))
  have hc₁ := (contDiff_infty_iff_deriv.mp hg).2
  have hc₂ := (contDiff_infty_iff_deriv.mp hc₁).2
  have hc₃ := (contDiff_infty_iff_deriv.mp hc₂).2
  obtain ⟨M₀, hM₀⟩ := hg.continuous.bounded_above_of_compact_support hg₀
  obtain ⟨M₁, hM₁⟩ := hc₁.continuous.bounded_above_of_compact_support hg₀.deriv
  obtain ⟨M₂, hM₂⟩ := hc₂.continuous.bounded_above_of_compact_support hg₀.deriv.deriv
  obtain ⟨M₃, hM₃⟩ := hc₃.continuous.bounded_above_of_compact_support hg₀.deriv.deriv.deriv
  let K := max (max 0 M₀) (max M₁ (max M₂ M₃))
  have hK : 0 ≤ K := (le_max_left 0 M₀).trans (le_max_left _ _)
  have hm₀ (x) : |g x| ≤ K :=
    (by simpa only [Real.norm_eq_abs] using hM₀ x : |g x| ≤ M₀).trans
      ((le_max_right 0 M₀).trans (le_max_left _ _))
  have hm₁ (x) : |deriv g x| ≤ K :=
    (by simpa only [Real.norm_eq_abs] using hM₁ x : |deriv g x| ≤ M₁).trans
      ((le_max_left M₁ _).trans (le_max_right _ _))
  have hm₂ (x) : |deriv (deriv g) x| ≤ K :=
    (by simpa only [Real.norm_eq_abs] using hM₂ x : |deriv (deriv g) x| ≤ M₂).trans
      ((le_max_left M₂ M₃).trans ((le_max_right M₁ _).trans (le_max_right _ _)))
  have hm₃ (x) : |deriv (deriv (deriv g)) x| ≤ K :=
    (by simpa only [Real.norm_eq_abs] using hM₃ x : |deriv (deriv (deriv g)) x| ≤ M₃).trans
      ((le_max_right M₂ M₃).trans ((le_max_right M₁ _).trans (le_max_right _ _)))
  refine ⟨φ, hφ, K, hK, ?_⟩
  intro y s hs
  let z (t : ℝ) := (t-y)/s
  let f (t : ℝ) := g (z t)
  let ψ (t : ℝ) := deriv g (z t)/s
  let ψ₁ (t : ℝ) := deriv (deriv g) (z t)/(s*s)
  let ψ₂ (t : ℝ) := deriv (deriv (deriv g)) (z t)/(s*s^2)
  have heq : f = fun t => φ (|t-y|/s) := by
    funext t
    dsimp [f, g, z]
    rw [abs_div, abs_of_pos hs]
  obtain ⟨hd₀, hd₁, hd₂, hb₁, hb₂, hb₃⟩ := LEANANN3.scaled_bump_derivatives (y := y) hs
    (fun t => ((contDiff_infty_iff_deriv.mp hg).1 t).hasDerivAt)
    (fun t => ((contDiff_infty_iff_deriv.mp hc₁).1 t).hasDerivAt)
    (fun t => ((contDiff_infty_iff_deriv.mp hc₂).1 t).hasDerivAt) hm₁ hm₂ hm₃
  have hfz (t : ℝ) (ht : 2*s < |t-y|) : f t = 0 := by
    apply hgs
    dsimp [z]
    rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs]
    exact ht
  have hψz (t : ℝ) (ht : 2*s < |t-y|) : ψ t = 0 := by
    have hc : ContinuousAt (fun v : ℝ => |v-y|) t := by fun_prop
    have hz : (fun _ => (0 : ℝ)) =ᶠ[𝓝 t] f := by
      filter_upwards [hc.eventually_const_lt ht] with v hv
      exact (hfz v hv).symm
    exact ((hd₀ t).congr_of_eventuallyEq hz).unique (hasDerivAt_const t (0 : ℝ))
  have hpos (t : ℝ) : 0 ≤ g t := hφ.nonneg _
  obtain ⟨_, _, hnorm, _⟩ := LEANANN3.scaled_bump_normalization (y := y) hs hg.continuous
    hpos hgs hmass (e := fun _ => 0) measurable_const (Δ := 0) (fun _ _ => by simp)
  refine ⟨ψ, ψ₁, ψ₂, ?_⟩
  rw [← heq]
  refine ⟨hfz, hψz, hd₀, hd₁, hd₂, ?_, fun t => hm₀ (z t), hb₁, hb₂, hb₃,
    fun t => hpos (z t), hnorm⟩
  exact (hc₃.continuous.comp (show Continuous z by dsimp [z]; fun_prop)).div_const _

#print axioms mixed_scaled_annular_bump

end GW.LEANFULLA
