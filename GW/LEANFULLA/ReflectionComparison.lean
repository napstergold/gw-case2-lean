import GW.LEANFULLA.ReflectionInterpolation
import GW.LEANFULLA.PreliminaryMargin
import GW.LEANFULLB.MixedPreliminary

/-! Both signed comparisons on one measurable occupied-cell event. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANJ4A LEANFBALL LEANG3
open LEANG1 (reduce fits)
open LEANH4 (reflectSample)
open LEANJ4C (strict_right_of_margin)
open private reflect_grid from GW.LEANHALV2.Main

/-- The two terms in the one-sided rectangle and lattice exception. -/
def preliminaryComparisonBudget (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (4/((n:ℝ)+1)^11) + ENNReal.ofReal (12/((n:ℝ)+1)^4)

set_option maxHeartbeats 900000 in
/-- The lower and upper comparisons hold on one event for every ordinary
maximizer. The reflected fit is chosen on the exact grid and gets its
weighted bound from the simultaneous reflected fitting event. -/
theorem mixed_preliminary_two_sided {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo 0 1)
    (hdiag : 0 < J (y₀,y₀)) {R : ℝ} (hR : 0 < R) :
    let μ := transformDesign η hH hI
    ∃ r > 0, r ≤ R ∧ ∀ B ≥ (0:ℝ), ∀ B' ≥ (0:ℝ), ∃ K ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop,
      Except (cellSampleLaw μ n) (preliminaryComparisonBudget n + preliminaryComparisonBudget n)
        (fun cells =>
          (∀ i, cells i ∈ legalCells) →
          (∀ G ∈ maximizingFits reducedLikelihood (reflectCell ∘ cells),
            weightedError (reflectMixedDesign μ) G ≤ preliminaryRadius B' n) →
          ∀ F ∈ maximizingFits reducedLikelihood cells, weightedError μ F ≤ preliminaryRadius B n →
          GW.LeanHalv.fitsOn F y₀ R (coarseRadius n) →
          ∀ k : ℕ, fittingFloor K n ≤ coarseRadius n / 2^k →
            ∀ y ∈ halvingGrid n, y ∈ Icc (y₀-r/4) (y₀+r/4) →
              GW.LeanHalv.fitsOn F y (halvingBuffer r n) (coarseRadius n / 2^k) →
                |F y-y| < (coarseRadius n / 2^k)/4) := by
  let μ := transformDesign η hH hI
  have hμ := mixed_smooth_for_halving hm hH hI hd
  obtain ⟨_,hprob⟩ := mixed_cellLaw_instances hm hH hI hd
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  let η' := reflectedScheduleLaw μ
  letI : IsProbabilityMeasure η' := reflectedScheduleLaw_probability hμ.1
  have hy₀' : 1-y₀ ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hy₀.2],by linarith [hy₀.1]⟩
  have hdiag' : 0 < (J ∘ reflectPair) (1-y₀,1-y₀) := by
    simpa [Function.comp_def,reflectPair,reflectVisit] using hdiag
  obtain ⟨D,hD,hDR,_,_,hdir⟩ :=
    mixed_preliminary_lower_comparison hm hH hI hd hy₀ hdiag (half_pos hR)
  obtain ⟨D',hD',hD'R,hlo',hhi',hrev⟩ :=
    mixed_preliminary_lower_comparison (η := η') measurable_id
      (strictMono_id.strictMonoOn (Ioo 0 1)) (fun _ hx => hx)
      (smoothMixedDesign_reflected hμ) hy₀' hdiag' (half_pos hR)
  rw [show η' = reflectedScheduleLaw μ from rfl, transform_reflectedScheduleLaw] at hrev
  let r := min D D'
  have hr : 0 < r := lt_min hD hD'
  have hrD : r ≤ D := min_le_left _ _
  have hrD' : r ≤ D' := min_le_right _ _
  refine ⟨r,hr,by linarith,fun B hB B' hB' => ?_⟩
  obtain ⟨K₁,hK₁,hfirst⟩ := hdir r hr B hB
  obtain ⟨K₂,hK₂,hsecond⟩ := hrev r hr B' hB'
  let K := max K₁ K₂
  have hK : 1 ≤ K := hK₁.trans (le_max_left _ _)
  have hmap (n : ℕ) : Measurable (fun row : CellSample n => reflectCell ∘ row) :=
    measurable_pi_lambda _ fun i => measurable_reflectCell.comp (measurable_pi_apply i)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨K,hK,?_⟩
  filter_upwards [hfirst,hsecond,eventually_gt_atTop (0:ℕ),
    (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 1] with n hfirst hsecond hn hlog
  change 1 ≤ Real.log (n : ℝ) at hlog
  rw [← cellSampleLaw_reflectMixedDesign μ n] at hsecond
  refine (hfirst.union (LEANJ4B.except_map_pullback (hmap n) hsecond)).mono le_rfl ?_
  rintro cells ⟨hfirst,hsecond⟩ hlegal hweighted F hF henergy hcoarse k hk y hygrid hy hlocal
  let Δ := coarseRadius n / 2^k
  let d := halvingBuffer r n
  have hΔ : 0 ≤ Δ := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)
  have hm₀ : 0 ≤ coarseRadius n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hd₀ : 0 ≤ d := div_nonneg hr.le (by linarith)
  have hdD' : d ≤ D' := (div_le_self hr.le (by linarith : 1 ≤ 32*Real.log n)).trans hrD'
  have hk₁ : fittingFloor K₁ n ≤ Δ :=
    (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hk
  have hk₂ : fittingFloor K₂ n ≤ Δ :=
    (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hk
  have hcenter₁ : |y-y₀| ≤ D := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hcenter₂ : |(1-y)-(1-y₀)| ≤ D' := abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have hcoarse₁ : GW.LeanHalv.fitsOn F y D (coarseRadius n) :=
    fun t ht => hcoarse t ⟨by linarith [ht.1,hy.1],by linarith [ht.2,hy.2]⟩
  have hcoarse₂ : GW.LeanHalv.fitsOn F y D' (coarseRadius n) :=
    fun t ht => hcoarse t ⟨by linarith [ht.1,hy.1],by linarith [ht.2,hy.2]⟩
  have hball : Icc (1-y-D') (1-y+D') ⊆ Ioo 0 1 := by
    intro t ht
    exact ⟨by linarith [ht.1,hy.2],by linarith [ht.2,hy.1]⟩
  have hball' : Icc (1-y-d) (1-y+d) ⊆ Ioo 0 1 :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans hball
  obtain ⟨row,hrow,hfits⟩ := LEANFULLB.exists_sample_reduce_eq cells hlegal
  have hF' := hfits F (mixed_maximizingCDFs_eq cells ▸ hF)
  obtain ⟨margin⟩ := hfirst hlegal F hF henergy row hrow y hcenter₁ hygrid
    (fun t ht => hcoarse₁ t (by have hh := abs_le.mp ht; exact ⟨by linarith,by linarith⟩))
    k hk₁ (fun t ht => hlocal t (by have hh := abs_le.mp ht; exact ⟨by linarith,by linarith⟩))
  have hright := strict_right_of_margin hF' margin
  have hrow' : reduce ∘ reflectSample row = reflectCell ∘ cells := by
    rw [reduce_reflectSample, hrow]
  have hlegal' (i : Fin n) : (reflectCell ∘ cells) i ∈ legalCells := by
    rw [← hrow']
    exact occupied_legal (reflectSample row i).1 (reflectSample row i).2
  obtain ⟨G,hG,hGy,hGloc,hGcoarse⟩ := exists_reflected_maximizingCDF hF'
    (hball ⟨by linarith,by linarith⟩) hd₀ hD'.le hΔ hm₀ hball' hball hlocal hcoarse₂
  have hG' : G ∈ maximizingFits reducedLikelihood (reflectCell ∘ cells) := hrow' ▸ hG
  have hGfit : G ∈ fits (reflectSample row) :=
    (LEANFULLB.maximizingCDFs_reduce_iff_fits _ (mixed_isCDF_iff.mp hG.1)).mp
      (mixed_maximizingCDFs_eq _ ▸ hG)
  obtain ⟨other⟩ := hsecond hlegal' G hG' (hweighted G hG') (reflectSample row) hrow'
    (1-y) hcenter₂ (reflect_grid hn hygrid)
    (fun t ht => hGcoarse t (by have hh := abs_le.mp ht; exact ⟨by linarith,by linarith⟩))
    k hk₂ (fun t ht => hGloc t (by have hh := abs_le.mp ht; exact ⟨by linarith,by linarith⟩))
  have hleft := strict_right_of_margin hGfit other
  rw [hGy] at hleft
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

#print axioms mixed_preliminary_two_sided

end GW.LEANFULLA
