import GW.LEANFULLB.Statement

/-! A positive diagonal density supplies the lower rectangle for the
retained-window drift. The density is only used inside its domain. -/

open Filter Set
open scoped Topology

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)

/-- If the adjacent-pair density is positive at an interior diagonal
point, it has a common positive lower bound on sufficiently short
positive gaps whose first endpoint is close to that point. -/
theorem mixed_positive_window_rectangle {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1) (hdiag : 0 < J (y,y)) :
    ∃ d > (0 : ℝ), ∃ c > (0 : ℝ), ∀ p : ℝ × ℝ,
      p.1 ∈ Icc (y-d) (y+d) → p.2-p.1 ∈ Ioc 0 d →
        p ∈ orderedTriangle 0 1 ∧ c ≤ J p := by
  let S := closedTriangle (0 : ℝ) 1
  have hyS : (y,y) ∈ S := ⟨Ioo_subset_Icc_self hy, Ioo_subset_Icc_self hy, le_rfl⟩
  have hc : 0 < J (y,y)/2 := half_pos hdiag
  have hnear : ∀ᶠ p in 𝓝[S] (y,y), J (y,y)/2 < J p :=
    (hμ.2.2.2.2.2.1.continuousOn _ hyS).eventually (lt_mem_nhds (half_lt_self hdiag))
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let d := min (δ/4) (min (y/4) ((1-y)/4))
  have hd : 0 < d := lt_min (by positivity)
    (lt_min (div_pos hy.1 (by norm_num)) (div_pos (sub_pos.mpr hy.2) (by norm_num)))
  have hdδ : d ≤ δ/4 := min_le_left _ _
  have hdy : d ≤ y/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₁ : d ≤ (1-y)/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d, hd, J (y,y)/2, hc, fun p hp hg => ?_⟩
  have h₁ : p.1 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hp.1, hy.1], by linarith [hp.2, hy.2]⟩
  have h₂ : p.2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hg.1, h₁.1], by linarith [hg.2, hp.2, hy.2]⟩
  have hpair : p ∈ orderedTriangle 0 1 := ⟨h₁, h₂, sub_pos.mp hg.1⟩
  have hpS : p ∈ S := ⟨Ioo_subset_Icc_self h₁, Ioo_subset_Icc_self h₂, hpair.2.2.le⟩
  have hdist : dist p (y,y) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩,
      ⟨by linarith [hp.1, hg.1], by linarith [hp.2, hg.2]⟩⟩
  exact ⟨hpair, (hball hdist hpS).le⟩

#print axioms mixed_positive_window_rectangle

end GW.LEANFULLB
