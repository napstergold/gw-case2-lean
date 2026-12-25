import GW.LEANFULLA.LocalFitting
import GW.LEANFULLB.CompactLower
import GW.LEANFULLB.FixedTruthMixedBridge
import GW.LEANFULLB.MixedUpperTransport

/-! Both bounds in Theorem 5 for the ordinary likelihood. -/

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX (Design)
open LEANFULLA (cellSampleLaw eventual_mixed_local_fitting_balls mixed_maximizingCDFs_eq
  mixed_samples_eq)

/-- The mixed fitting ball gives a local bound for every maximizing CDF
under the reduced sample law. -/
theorem mixed_quantile_supnorm_local {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1) (hdiag : 0 < J (y,y)) :
    ∃ d > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      mixedSamples μ n {row | ∃ F ∈ maximizingCDFs row, ∃ t ∈ Metric.ball y d,
        C * cubeRate n < |F t - t|} ≤ ENNReal.ofReal ε := by
  let e : ℝ ≃o ℝ := OrderIso.refl ℝ
  let η := fixedTruthScheduleLaw μ e rfl rfl
  letI := fixed_truth_schedule_probability hμ.1 e rfl rfl
  have hmono : StrictMonoOn (id : ℝ → ℝ) (Ioo 0 1) := strictMono_id.strictMonoOn _
  have hmap : MapsTo (id : ℝ → ℝ) (Ioo 0 1) (Ioo 0 1) := fun _ ht => ht
  have he : EqOn e id (Ioo 0 1) := fun _ _ => rfl
  have hdesign := fixed_truth_schedule_smooth hμ e he rfl rfl measurable_id hmono hmap
  have htransform : LEANFULLA.transformDesign η hmono hmap = μ :=
    fixed_truth_schedule_transform μ e he rfl rfl measurable_id hmono hmap
  have hfit := eventual_mixed_local_fitting_balls (η := η) measurable_id hmono hmap hdesign hy hdiag
  dsimp only at hfit
  rw [htransform] at hfit
  obtain ⟨d, hd, hbound⟩ := hfit
  refine ⟨d, hd, fun ε hε => ?_⟩
  obtain ⟨B, _, C, hC, hbound⟩ := hbound ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with n hn
  obtain ⟨bad, _, hgood, hmass⟩ := hn
  rw [← mixed_samples_eq]
  refine (measure_mono (t := bad) ?_).trans hmass
  rintro row ⟨F, hF, t, ht, hlarge⟩
  by_contra houtside
  have hlocal := (hgood row houtside F (mixed_maximizingCDFs_eq row ▸ hF)).2
  rw [Real.ball_eq_Ioo] at ht
  exact (not_le_of_gt hlarge) (hlocal t (Ioo_subset_Icc_self ht))

/-- Both bounds of Theorem 5 in the original-time mixed experiment. -/
theorem mixed_supnorm : SupnormMixed := by
  intro a b l u ν f μ s₀ s₁ J hf hμ hal hlu hub hdiag
  exact ⟨mixed_original_supnorm_lower ν hf hμ hal hlu hub hdiag,
    mixed_original_supnorm_upper_of_local ν hf hμ hal hlu hub hdiag
      (fun y hy hpos => mixed_quantile_supnorm_local hμ hy hpos)⟩

/-- Theorem 5, uniform over every maximizing interpolation in either model. -/
theorem supnorm : supnormStatement :=
  ⟨compact_supnorm, mixed_supnorm⟩

#print axioms mixed_quantile_supnorm_local
#print axioms mixed_supnorm
#print axioms supnorm

end GW.LEANFULLB
