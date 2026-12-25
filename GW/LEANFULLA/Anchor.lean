import GW.LEANFULLA.AnchorRows
import GW.LEANFULLA.AnchorScore

/-! The regularized inverse gives the signed outer integral on the actual
mixed fitting ball, uniformly over centres and maximizing CDFs. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANANC (rowMeasure)
open LEANANCH (anchor_equation anchorScale fitScale sharpAnchor cutoffForcing)
open LEANANCH2 (exists_anchor_cutoffs radial_eq_sharp)
open LEANFBALL (weightedError)
open LEANJ4A (preliminaryRadius)
open LEANMIX (ValidCDF cellBase reducedLikelihood)
open LEANQR (symmetricRow)
open LEANTILT (foldedRow radialTilt)

open private cutoff_integrable from GW.LEANANCH2.Event
open private supportedPair supportedPair_row_eq supportedRow_measurable supportedRow_bound symmetricRow_comm
  from GW.LEANFULLA.AnchorGeometry
open private orderedPair_mem from GW.LEANFULLA.VisitDensity

private abbrev I := Icc (0 : ℝ) 1

private theorem mixed_cutoff_integrable {J : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1)) (hF : ValidCDF F)
    {s y D K : ℝ} (hs : 0 < s) (hy : y ∈ I) (hK : 0 ≤ K)
    (hcap : ∀ x ∈ I, |symmetricRow J y x| ≤ K)
    {χ ω : ℝ → ℝ} (hmχ : Measurable χ) (hmω : Measurable ω)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I) (hχ0 : ∀ d ∈ I, χ d = 0) :
    Integrable (({x | |x-y| ∈ Icc s D} : Set ℝ).indicator
      (fun x => (F x-x) * symmetricRow J y x / |x-y|)) rowMeasure ∧
    Integrable (fun x => (F x-x) * cutoffForcing (symmetricRow J) χ ω y s x) rowMeasure := by
  obtain ⟨ha, hb⟩ := cutoff_integrable (D := D) (supportedRow_measurable hJ) hF hs hK
    (supportedRow_bound hy hK hcap) hmχ hmω hχ hω hχ0
  constructor
  · refine ha.congr ?_
    filter_upwards [LEANANC.ae_mem_interval] with x hx
    by_cases hw : x ∈ ({x | |x-y| ∈ Icc s D} : Set ℝ)
    · rw [indicator_of_mem hw, indicator_of_mem hw, supportedPair_row_eq J hy hx]
    · rw [indicator_of_not_mem hw, indicator_of_not_mem hw]
  · exact hb.congr (LEANANC.ae_mem_interval.mono fun x hx => by
      simp only [cutoffForcing, supportedPair_row_eq J hy hx])

/-- The folded radial representation agrees with the sharp anchor even
when the density is only defined measurably on the triangle. -/
theorem mixed_radial_eq_sharp {J : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1)) (hF : ValidCDF F)
    {y s D K : ℝ} (hs : 0 < s) (hsD : s ≤ D) (hlo : 0 < y-D) (hhi : y+D < 1)
    (hK : 0 ≤ K) (hcap : ∀ x ∈ I, |symmetricRow J y x| ≤ K) :
    radialTilt (foldedRow (symmetricRow J) F y) D s =
      sharpAnchor (symmetricRow J) (fun x => F x-x) y s D := by
  let G := symmetricRow (supportedPair J)
  have hy : y ∈ I := ⟨by linarith, by linarith⟩
  calc
    _ = radialTilt (foldedRow G F y) D s := by
      unfold radialTilt
      apply intervalIntegral.integral_congr
      intro d hd
      rw [uIcc_of_le hsD] at hd
      have hplus : y+d ∈ I := ⟨by linarith [hd.1], by linarith [hd.2]⟩
      have hminus : y-d ∈ I := ⟨by linarith [hd.2], by linarith [hd.1]⟩
      simp only [foldedRow, G, supportedPair_row_eq J hy hplus, supportedPair_row_eq J hy hminus]
    _ = sharpAnchor G (fun x => F x-x) y s D :=
      radial_eq_sharp (supportedRow_measurable hJ) hF hs hsD hlo hhi hK (supportedRow_bound hy hK hcap)
    _ = _ := by
      unfold sharpAnchor
      apply integral_congr_ae
      filter_upwards [LEANANC.ae_mem_interval] with x hx
      by_cases hw : x ∈ ({x | |x-y| ∈ Icc s D} : Set ℝ)
      · rw [indicator_of_mem hw, indicator_of_mem hw]
        simp only [G, supportedPair_row_eq J hy hx]
      · rw [indicator_of_not_mem hw, indicator_of_not_mem hw]

/-- The mixed experiment supplies equation (9) on the preliminary fitting
ball. The weak-score event and the remainder are common to all fits. -/
theorem mixed_anchor_of_fitting {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    [IsFiniteMeasure (cellBase (transformDesign η hH hI))]
    [IsProbabilityMeasure (cellLaw (transformDesign η hH hI))]
    {y₀ D κ : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y₀-4*D) (hhi : y₀+4*D < 1)
    (hpositive : ∀ x v, |x-y₀| ≤ 4*D → |v-y₀| ≤ 4*D → κ ≤ symmetricRow J x v) (b₀ : ℝ) :
    let μ := transformDesign η hH hI
    let S := symmetricRow J
    ∃ K > (0 : ℝ), ∃ R : ℝ → ℝ, Tendsto (fun n => R n / fitScale n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ y, |y-y₀| ≤ D → ∀ row : CellSample n,
      (∀ i, row i ∈ legalCells) → RectangleCounts μ row →
      ∀ F ∈ maximizingFits reducedLikelihood row, weightedError μ F ≤ preliminaryRadius b₀ n →
      ∀ Δ ≥ (0 : ℝ), (∀ x ∈ I, |x-y| ≤ 2*anchorScale n → |F x-x| ≤ Δ) →
      |radialTilt (foldedRow S F y) D (anchorScale n)| ≤
        4*K*Δ + (Real.sqrt (4*K)/D)*weightedError μ F + R n := by
  let μ := transformDesign η hH hI
  let S := symmetricRow J
  obtain ⟨dS, β', A, L, B, P, C, W, K, hP, hC, hW, hK, hrows, hweights, hder⟩ :=
    mixed_anchor_rows hm hH hI hd
  obtain ⟨χ, ω, χ', ω', U, V, hU, hV, hχ, hω, hχ0, hχ1, hω0, hω1, hχ', hω',
    hcχ, hcω, hbχ, hbω⟩ := exists_anchor_cutoffs hD
  have hyI {y : ℝ} (hy : |y-y₀| ≤ D) : y ∈ I :=
    ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
  have hcap (y : ℝ) (hy : |y-y₀| ≤ D) (x : ℝ) (hx : x ∈ I) : |S y x| ≤ K :=
    (hweights y (hyI hy) x hx).1
  have hweight (y : ℝ) (hy : |y-y₀| ≤ D) (x : ℝ) (hx : x ∈ I) :
      |S y x| ≤ Real.sqrt (4*K) * Real.sqrt (mixedVisitWeight s₀ s₁ J x) := by
    change |symmetricRow J y x| ≤ _
    rw [symmetricRow_comm J y x]
    exact (hweights x hx y (hyI hy)).2
  have hS₀ (x : ℝ) (hx : x ∈ I) (v : ℝ) (hv : v ∈ I) : 0 ≤ S x v :=
    hd.2.2.2.2.2.1 _ (orderedPair_mem hx hv)
  have hsym (y : ℝ) : symmetricRow J y = fun x => symmetricRow J x y :=
    funext (symmetricRow_comm J y)
  obtain ⟨R, hR, hest⟩ := anchor_equation (B₁ := b₀) (C₇ := 2571)
    (dJ := fun y x => dS x y)
    hrows hP hC hW B.2 hU hV hκ hD hK.le (Real.sqrt_nonneg _) (by norm_num)
    hχ hω hχ0 hχ1 hω0 hω1 hcap hweight hlo.le hhi.le hS₀ hd.2.2.2.1 hd.2.2.2.2.1
    hpositive hχ' hω' hcχ hcω hbχ hbω
    (fun y hy x hx hne => by rw [hsym y]; exact (hder x hx y (hyI hy) hne.symm).1)
    (fun y hy x hx hne => (hder x hx y (hyI hy) hne.symm).2.1)
    (fun y hy x hx hne => (hder x hx y (hyI hy) hne.symm).2.2)
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsSmall := LEANANCH.anchorScale_tendsto_zero.eventually_lt_const hD
  refine ⟨K, hK, R, hR, ?_⟩
  filter_upwards [hnat.eventually hest, hnat.eventually hsSmall, eventually_ge_atTop (2 : ℕ)]
    with n hest hsD hn
  intro y hy row hlegal hrect F hF hball Δ hΔ hnear
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < anchorScale n := Real.rpow_pos_of_pos hn₀ _
  have hJ := hd.2.2.1.continuousOn
  have hF' : ValidCDF F := isCDF_valid hF.1
  obtain ⟨hLp, _, henergy⟩ := anchor_energy_of_mixed_design hm hH hI hd hF'
  obtain ⟨hsharp, hcut⟩ := mixed_cutoff_integrable hJ hF' hs (hyI hy) hK.le (hcap y hy)
    (continuous_iff_continuousAt.mpr fun x => (hχ' x).continuousAt).measurable
    (continuous_iff_continuousAt.mpr fun x => (hω' x).continuousAt).measurable hχ hω hχ0
  have hrate : weightedError μ F ≤ b₀ * (fitScale n * (Real.log n) ^ (1 / 6 : ℝ)) := by
    simpa only [preliminaryRadius, fitScale, neg_div, mul_assoc] using hball
  have hr := hest y hy (fun x => F x-x) Δ (weightedError μ F)
    hΔ (Real.sqrt_nonneg _) hnear hLp henergy.ge hrate hsharp hcut
    (fun u T hφ _ _ hT hdt => mixed_anchor_score hm hH hI hd hn hlegal hrect hF hφ hT hdt)
  have hy' := abs_le.mp hy
  rw [mixed_radial_eq_sharp hJ hF' hs hsD.le
    (by linarith [hy'.1]) (by linarith [hy'.2]) hK.le (hcap y hy)]
  exact hr

#print axioms mixed_radial_eq_sharp
#print axioms mixed_anchor_of_fitting

end GW.LEANFULLA
