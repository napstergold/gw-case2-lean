import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Smooth interior translations for the least-maximizer jump argument in S15.4. -/

open Function Metric Set
open scoped ContDiff

namespace GW.LEANFULLB

/-- A compactly supported smooth translation near the target. The gap estimate
is relative to the original gap, so it also holds for arbitrarily short rows. -/
theorem fixed_truth_translation_exists {y r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hleft : 0 < y - R) (hright : y + R < 1) :
    ∃ B > 0, ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      ∀ σ : ℝ, |σ| * B ≤ 1 / 2 →
      ∃ ψ : ℝ ≃o ℝ, (∀ x, ψ x = x + σ * χ x) ∧
        ContDiff ℝ ∞ (ψ : ℝ → ℝ) ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
        (∀ x, dist x y ≤ r → ψ x = x + σ) ∧
        (∀ x, R ≤ dist x y → ψ x = x) ∧
        (∀ x, |ψ x - x| ≤ |σ|) ∧
        (∀ x, |deriv ψ x - 1| ≤ B * |σ|) ∧
        (∀ t u, |(ψ u - ψ t) - (u - t)| ≤ B * |σ| * |u - t|) := by
  let bump : ContDiffBump y := ⟨r, R, hr, hrR⟩
  have hb : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff
  have hs : HasCompactSupport (bump : ℝ → ℝ) := bump.hasCompactSupport
  obtain ⟨A, hA⟩ := hs.deriv.exists_bound_of_continuous (hb.continuous_deriv (by simp))
  let B := max 1 A
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hd x : |deriv bump x| ≤ B := by
    simpa only [Real.norm_eq_abs] using (hA x).trans (le_max_right 1 A)
  refine ⟨B, hB, bump, hb, fun x => ⟨bump.nonneg' x, bump.le_one⟩, ?_⟩
  intro σ hσ
  let g (x : ℝ) := x + σ * bump x
  have hg : ContDiff ℝ ∞ g := contDiff_id.add (contDiff_const.mul hb)
  have hgd x : HasDerivAt g (1 + σ * deriv bump x) x :=
    (hasDerivAt_id x).add (((hb.differentiable (by simp)) x).hasDerivAt.const_mul σ)
  have hδ x : |σ * deriv bump x| ≤ |σ| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd x) (abs_nonneg σ)
  have hmono : StrictMono g := strictMono_of_deriv_pos fun x => by
    rw [(hgd x).deriv]
    have h := (abs_le.mp ((hδ x).trans hσ)).1
    linarith
  have hout {x : ℝ} (hx : R ≤ dist x y) : g x = x := by
    simp [g, bump.zero_of_le_dist hx]
  have hsurj : Surjective g := by
    intro z
    let l := min z (y - R)
    let u := max z (y + R)
    have hl : l ≤ z := min_le_left ..
    have hu : z ≤ u := le_max_left ..
    have hl' : g l = l := by
      apply hout
      rw [Real.dist_eq]
      exact (by linarith [min_le_right z (y - R)] : R ≤ -(l - y)).trans (neg_le_abs _)
    have hu' : g u = u := by
      apply hout
      rw [Real.dist_eq]
      exact (by linarith [le_max_right z (y + R)] : R ≤ u - y).trans (le_abs_self _)
    have hz : z ∈ Icc (g l) (g u) := by rw [hl', hu']; exact ⟨hl, hu⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (hl.trans hu) hg.continuous.continuousOn hz
    exact ⟨x, hx⟩
  let ψ := hmono.orderIsoOfSurjective g hsurj
  have hψ : (ψ : ℝ → ℝ) = g := rfl
  refine ⟨ψ, fun _ => rfl, hψ ▸ hg, ?_, ?_, ?_, fun _ => hout, ?_, ?_, ?_⟩
  · apply hout
    rw [Real.dist_eq]
    exact (by linarith : R ≤ -(0 - y)).trans (neg_le_abs _)
  · apply hout
    rw [Real.dist_eq]
    exact (by linarith : R ≤ 1 - y).trans (le_abs_self _)
  · intro x hx
    change g x = x + σ
    simp [g, bump.one_of_mem_closedBall (mem_closedBall.mpr hx)]
  · intro x
    change |g x - x| ≤ |σ|
    rw [show g x - x = σ * bump x by simp [g], abs_mul, abs_of_nonneg (bump.nonneg' x)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left bump.le_one (abs_nonneg σ)
  · intro x
    rw [hψ, (hgd x).deriv, add_sub_cancel_left, mul_comm B]
    exact hδ x
  · intro t u
    have hgap : |bump u - bump t| ≤ B * |u - t| := by
      simpa only [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_deriv_le
          (fun x _ => (hb.differentiable (by simp)) x)
          (fun x _ => by simpa only [Real.norm_eq_abs] using hd x)
          (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ t) (mem_univ u)
    change |(g u - g t) - (u - t)| ≤ _
    rw [show (g u - g t) - (u - t) = σ * (bump u - bump t) by dsimp [g]; ring, abs_mul]
    calc
      _ ≤ |σ| * (B * |u - t|) := mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
      _ = _ := by ring

/-- For an interior perturbation the two tail factors change by a
relative error bounded by the displacement divided by the boundary margin. -/
theorem fixed_truth_translation_tail_factors {ψ : ℝ → ℝ} {y R ε d : ℝ}
    (hd : 0 < d) (hleft : d ≤ y - R) (hright : y + R ≤ 1 - d) (hε : 0 ≤ ε)
    (hout : ∀ x, R ≤ dist x y → ψ x = x) (hmove : ∀ x, |ψ x - x| ≤ ε)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
      |ψ x - x| ≤ (ε / d) * x ∧
        |(1 - ψ x) - (1 - x)| ≤ (ε / d) * (1 - x) := by
  have he : 0 ≤ ε / d := div_nonneg hε hd.le
  rw [show (1 - ψ x) - (1 - x) = -(ψ x - x) by ring, abs_neg]
  by_cases h : R ≤ dist x y
  · rw [hout x h, sub_self, abs_zero]
    exact ⟨mul_nonneg he hx.1, mul_nonneg he (sub_nonneg.mpr hx.2)⟩
  · have hh := abs_lt.mp (by simpa only [Real.dist_eq] using lt_of_not_ge h)
    have hl : d ≤ x := by linarith [hh.1]
    have hu : d ≤ 1 - x := by linarith [hh.2]
    have hmul : (ε / d) * d = ε := div_mul_cancel₀ ε hd.ne'
    refine ⟨(hmove x).trans ?_, (hmove x).trans ?_⟩
    · calc ε = (ε / d) * d := hmul.symm
           _ ≤ (ε / d) * x := mul_le_mul_of_nonneg_left hl he
    · calc ε = (ε / d) * d := hmul.symm
           _ ≤ (ε / d) * (1 - x) := mul_le_mul_of_nonneg_left hu he

#print axioms fixed_truth_translation_exists
#print axioms fixed_truth_translation_tail_factors

end GW.LEANFULLB
