import GW.LEANFULLA.RetainedTilt

/-! One occupied-cell event supplies the fitting balls and the signed
population correction at the cutoff used in Sections S5 and S6. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANJ4A
open LEANQR (symmetricRow)
open LEANTILT (foldedRow radialTilt)
open LEANG3 (Except)
open private mixed_density_caps from GW.LEANFULLB.MixedBand
open private ae_mixed_valid from GW.LEANFULLB.MixedFibre

private theorem retained_tilt_rate (B BLoc C : ℝ) :
    Tendsto (fun n : ℕ => C*(B*(Real.log n)^(-1/2 : ℝ) +
      BLoc*(Real.log n)^(-2/3 : ℝ)*(1+Real.log (Real.log n)))) atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)
  have h₂ := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)
  have h₃ : Tendsto (fun l : ℝ => l^(-2/3 : ℝ)*Real.log l) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (LeanHalv.power_log_vanishes (by norm_num : (-2/3:ℝ) < 0) 1)
  have he := ((h₁.const_mul B).add ((h₂.add h₃).const_mul BLoc)).const_mul C
  simp only [mul_zero,add_zero] at he
  refine (he.comp hlog).congr fun n => ?_
  dsimp only [Function.comp_apply]
  ring_nf

/-- The signed tilt and both fitting bounds are simultaneous over all
ordinary maximizing CDFs, on a single measurable event. -/
theorem eventual_mixed_retained_fitting {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hdiag : 0 < J (y,y)) :
    let μ := transformDesign η hH hI
    ∃ D > 0, 0 < y-4*D ∧ y+4*D < 1 ∧
      ∀ ε > 0, ∃ B ≥ (0:ℝ), ∃ BLoc ≥ (1:ℝ), ∃ τ : ℕ → ℝ,
        Tendsto τ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
          Except (cellSampleLaw μ n) (ENNReal.ofReal ε) (fun cells =>
            (∀ i, cells i ∈ legalCells) ∧ RectangleCounts μ cells ∧
            ∀ F ∈ maximizingFits reducedLikelihood cells,
              weightedError μ F ≤ preliminaryRadius B n ∧
              GW.LeanHalv.fitsOn F y D (BLoc*LEANFULLB.cubeRate n) ∧
              |radialTilt (foldedRow (symmetricRow J) F y) D (LEANI1.cutoff (5/12) n) /
                (LEANI1.scale n*Real.log n)| ≤ τ n) := by
  let μ := transformDesign η hH hI
  obtain ⟨ρ,hρ,hfit⟩ := eventual_mixed_local_fitting_balls hm hH hI hd hy hdiag
  obtain ⟨D₀,hD₀,κ,hκ,hlo,hhi,hpos⟩ :=
    mixed_positive_square hd.2.2.1.continuousOn hy hdiag (by norm_num : (0:ℝ) < 4)
  let D := min ρ D₀
  have hD : 0 < D := lt_min hρ hD₀
  have hDρ : D ≤ ρ := min_le_left _ _
  have hDD₀ : D ≤ D₀ := min_le_right _ _
  have hyl : 0 < y-4*D := by linarith
  have hyu : y+4*D < 1 := by linarith
  have hpositive x v (hx : |x-y| ≤ 4*D) (hv : |v-y| ≤ 4*D) :=
    hpos x v (by linarith) (by linarith)
  have hμ := mixed_smooth_for_halving hm hH hI hd
  have hbase := occupied_base_of_mixed_design hm hH hI hd
  obtain ⟨_,hprob⟩ := mixed_cellLaw_instances hm hH hI hd
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  obtain ⟨M,hM,hs₀,hs₁,hJM⟩ := mixed_density_caps hμ
  refine ⟨D,hD,hyl,hyu,?_⟩
  intro ε hε
  obtain ⟨B,hB,C,hC,hballs⟩ := hfit (ε/2) (half_pos hε)
  let BLoc := max 1 C
  have hBLoc : 1 ≤ BLoc := le_max_left _ _
  obtain ⟨K,_,htilt⟩ := mixed_retained_window_tilt (B := B) hm hH hI hd hD hκ hyl hyu hpositive hBLoc
  let τ (n : ℕ) := K*(B*(Real.log n)^(-1/2 : ℝ)+BLoc*(Real.log n)^(-2/3 : ℝ)*
    (1+Real.log (Real.log n)))
  refine ⟨B,hB,BLoc,hBLoc,τ,retained_tilt_rate B BLoc K,?_⟩
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsize := ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp hn).eventually_ge_atTop (8*(3*M))
  have hfail := ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp
    (tendsto_atTop_add_const_right atTop 1 hn)).const_div_atTop (12:ℝ)
  filter_upwards [hballs, hsize, hfail.eventually_le_const (half_pos hε),
    eventually_gt_atTop (0:ℕ), htilt] with n hballs hsize hfail hn htilt
  have hlegal : Except (cellSampleLaw μ n) 0 (fun cells => ∀ i, cells i ∈ legalCells) := by
    apply Except.of_outer
    apply le_of_eq
    apply ae_iff.mp
    rw [mixed_samples_eq]
    filter_upwards [ae_mixed_valid μ n hμ.1] with cells hc i
    have hi := hc i
    generalize cells i = c at hi ⊢
    rcases c with x | p | x <;> exact hi
  have hrect := mixed_rectangle_exception μ hbase hM hs₀ hs₁ hJM hn hsize
  refine ((hlegal.union hrect).union hballs).mono ?_ ?_
  · rw [zero_add]
    exact (add_le_add_right (ENNReal.ofReal_le_ofReal hfail) _).trans_eq
      (by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves])
  rintro cells ⟨⟨hlegal,hrect⟩,hball⟩
  refine ⟨hlegal,hrect,fun F hF => ?_⟩
  obtain ⟨hweight,hloc⟩ := hball F hF
  have hloc' : GW.LeanHalv.fitsOn F y D (BLoc*LEANFULLB.cubeRate n) := by
    intro t ht
    exact (hloc t ⟨by linarith [ht.1],by linarith [ht.2]⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  exact ⟨hweight,hloc',htilt cells hlegal hrect F hF hweight hloc'⟩

#print axioms eventual_mixed_retained_fitting

end GW.LEANFULLA
