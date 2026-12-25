import GW.LEANFULLA.RowRegularity
import GW.LEANFULLA.AnchorGeometry
import GW.LEANANCH2.Smooth

/-! The tail intensities add to the endpoint weight, so the two bounds
for the adjacent jump kernel carry over to the mixed inverse test. -/

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace GW.LEANFULLA

open LEANANC (anchorBeta rowMeasure)
open LEANQR (symmetricRow)
open LEANANCH (AnchorRows)
open LEANANCH2 (compact_row_sqrt_bound compact_small_row_bound visit_weight_eq_mass)
open LEANUNIF (visitWeight)

open private isCompact_closedTriangle from GW.LEANFULLA.Marginals
open private orderedPair_mem symmetricRow_continuousOn from GW.LEANFULLA.VisitDensity
open private supportedPair supportedPair_measurable supportedPair_row_eq from GW.LEANFULLA.AnchorGeometry
open private smooth_row_curvature from GW.LEANANCH2.Smooth

private abbrev I := Icc (0 : ℝ) 1

/-- The smooth extension gives the same curvature constant on both halves
of every symmetrized row, up to and including the diagonal. -/
theorem mixed_halfRow_curvature {J : ℝ × ℝ → ℝ} (hJ : ContDiffOn ℝ 2 J (closedTriangle 0 1)) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ I,
      ConcaveOn ℝ (Icc 0 x) (fun t => symmetricRow J x t - C*t^2) ∧
      ConcaveOn ℝ (Icc x 1) (fun t => symmetricRow J x t - C*t^2) := by
  obtain ⟨G, hG, hGJ⟩ := LEANWHIT.contDiff_extension_triangle zero_lt_one hJ
  obtain ⟨C, hC, hconc⟩ := smooth_row_curvature hG
  refine ⟨C, hC, fun x hx => ?_⟩
  obtain ⟨hleft, hright⟩ := hconc x hx
  refine ⟨hleft.congr ?_, hright.congr ?_⟩
  · intro t ht
    have he := hGJ (orderedPair_mem hx ⟨ht.1, ht.2.trans hx.2⟩)
    simpa only [symmetricRow, min_eq_right ht.2, max_eq_left ht.2] using
      congrArg (fun z : ℝ => z - C*t^2) he
  · intro t ht
    have he := hGJ (orderedPair_mem hx ⟨hx.1.trans ht.1, ht.2⟩)
    simpa only [symmetricRow, min_eq_left ht.1, max_eq_right ht.1] using
      congrArg (fun z : ℝ => z - C*t^2) he

/-- The adjacent height bound and the stronger bound for the jump kernel
both hold with the full endpoint weight, including the two tails. -/
theorem mixed_anchor_row_weights {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hJ : ContDiffOn ℝ 2 J (closedTriangle 0 1))
    (hs₀ : ∀ x ∈ I, 0 ≤ s₀ x) (hs₁ : ∀ x ∈ I, 0 ≤ s₁ x)
    (hJ₀ : ∀ p ∈ closedTriangle 0 1, 0 ≤ J p) :
    ∃ K > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      (∀ p ∈ closedTriangle 0 1, |J p| ≤ K) ∧
      ∀ x ∈ I, ∀ v ∈ I,
        |symmetricRow J x v| ≤ Real.sqrt (4*K) * Real.sqrt (mixedVisitWeight s₀ s₁ J x) ∧
        |symmetricRow J x v * GW.q v| ≤ C * (mixedVisitWeight s₀ s₁ J x) ^ (2/3 : ℝ) := by
  obtain ⟨G, hG, hGJ⟩ := LEANWHIT.contDiff_extension_triangle zero_lt_one hJ
  have hGc := hG.continuous_fderiv (by norm_num)
  have hcompact : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L, hL⟩ := hcompact.exists_bound_of_continuousOn hGc.continuousOn
  have hLip : LipschitzOnWith (Real.toNNReal L) G (I ×ˢ I) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun p _ => hG.differentiable (by norm_num) p)
      (fun p hp => NNReal.coe_le_coe.mp ((hL p hp).trans (Real.le_coe_toNNReal L)))
      ((convex_Icc ..).prod (convex_Icc ..))
  obtain ⟨A, hA⟩ := isCompact_closedTriangle.exists_bound_of_continuousOn hJ.continuousOn
  let K := max 1 (max A (Real.toNNReal L : ℝ))
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hcap (p : ℝ × ℝ) (hp : p ∈ closedTriangle 0 1) : |J p| ≤ K :=
    (by simpa only [Real.norm_eq_abs] using hA p hp : |J p| ≤ A).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  let J' := supportedPair J
  have hJ'm := supportedPair_measurable hJ.continuousOn
  have hJ'₀ : ∀ p, 0 ≤ J' p := indicator_nonneg hJ₀
  have heq {p : ℝ × ℝ} (hp : p ∈ closedTriangle 0 1) : J' p = J p := indicator_of_mem hp _
  have hJ'cap (p : ℝ × ℝ) (hp : p ∈ closedTriangle 0 1) : J' p ≤ K :=
    (heq hp).le.trans ((le_abs_self _).trans (hcap p hp))
  have hJ'Lip (p : ℝ × ℝ) (hp : p ∈ closedTriangle 0 1)
      (q : ℝ × ℝ) (hq : q ∈ closedTriangle 0 1) : |J' p - J' q| ≤ K * dist p q := by
    rw [heq hp, heq hq, ← hGJ hp, ← hGJ hq, ← Real.dist_eq]
    exact (hLip.dist_le_mul p ⟨hp.1, hp.2.1⟩ q ⟨hq.1, hq.2.1⟩).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)
  obtain ⟨C, hC, hcurv⟩ := mixed_halfRow_curvature hJ
  refine ⟨K, hK, K+8+2*C, by positivity, hcap, fun x hx v hv => ?_⟩
  have hm : visitWeight J' x ≤ mixedVisitWeight s₀ s₁ J x := by
    rw [visit_weight_eq_mass hJ'₀]
    have hm' : (∫ t, symmetricRow J' x t ∂rowMeasure) = ∫ t, symmetricRow J x t ∂rowMeasure :=
      integral_congr_ae (LEANANC.ae_mem_interval.mono fun _ ht => supportedPair_row_eq J hx ht)
    rw [hm']
    exact (mixed_anchorBeta_bounds hJ.continuousOn hs₀ hs₁ hJ₀ hx).1.2
  have he := supportedPair_row_eq J hx hv
  have hheight := compact_row_sqrt_bound hJ'm hJ'₀ hK hJ'cap hJ'Lip hx hv
  obtain ⟨hleft, hright⟩ := hcurv x hx
  have hleft' := hleft.congr (g := fun t => symmetricRow J' x t - C*t^2) fun t ht =>
    congrArg (fun z : ℝ => z - C*t^2) (supportedPair_row_eq J hx ⟨ht.1, ht.2.trans hx.2⟩).symm
  have hright' := hright.congr (g := fun t => symmetricRow J' x t - C*t^2) fun t ht =>
    congrArg (fun z : ℝ => z - C*t^2) (supportedPair_row_eq J hx ⟨hx.1.trans ht.1, ht.2⟩).symm
  have hsmall := compact_small_row_bound hJ'm hJ'₀ hK hC hJ'cap hJ'Lip hx hv hleft' hright'
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ symmetricRow J x v := hJ₀ _ (orderedPair_mem hx hv)
    rw [abs_of_nonneg hnonneg, ← he]
    exact hheight.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg _))
  · rw [← he]
    have hnonneg : 0 ≤ visitWeight J' x := by
      rw [visit_weight_eq_mass hJ'₀]
      exact integral_nonneg (fun _ => hJ'₀ _)
    exact hsmall.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hnonneg hm (by norm_num)) (by positivity))

/-- Supply the inverse theorem with both actual tails and the full endpoint
weight. The row height bound also controls the unmultiplied forcing term. -/
theorem mixed_anchor_rows {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) :
    let S := symmetricRow J
    let m := mixedVisitWeight s₀ s₁ J
    ∃ (dS : ℝ → ℝ → ℝ) (β' : ℝ → ℝ) (A L B : ℝ≥0) (P C W K : ℝ),
      0 ≤ P ∧ 0 ≤ C ∧ 0 ≤ W ∧ 0 < K ∧
      AnchorRows S s₀ s₁ m (fun x v => dS x v * GW.q v) β' A L B P C W ∧
      (∀ x ∈ I, ∀ v ∈ I, |S x v| ≤ K ∧ |S x v| ≤ Real.sqrt (4*K) * Real.sqrt (m x)) ∧
      (∀ x ∈ I, ∀ v ∈ I, v ≠ x → HasDerivWithinAt (fun z => S z v) (dS x v) I x ∧
        ContinuousWithinAt (fun z => dS z v) I x ∧ |dS x v| ≤ B) := by
  let S := symmetricRow J
  let m := mixedVisitWeight s₀ s₁ J
  obtain ⟨hf, hl, hp, _, _⟩ := intensities_transform η hm hH hI
  obtain ⟨hc₀, hc₁, hcJ, hn₀, hn₁, hnJ, hs₀, hs₁, hJ, _⟩ := hd
  obtain ⟨hflow, _, _⟩ := mixed_visit_density _ (hf.trans hs₀) (hl.trans hs₁) (hp.trans hJ)
    hc₀.continuousOn hc₁.continuousOn hcJ.continuousOn hn₀ hn₁ hnJ
  obtain ⟨dS, A, L, B, hA, hL, hder, hmeas, hB, hcont⟩ := mixed_row_regular_of_contDiffOn hcJ
  obtain ⟨β', P, hP, hβc, hβd, hβb⟩ :=
    mixed_anchorBeta_derivative hc₀ hc₁ hcJ.continuousOn hA hL hder hmeas hB hcont
  obtain ⟨W, hW, hβw⟩ :=
    mixed_anchorBeta_weighted_bound hc₀.continuousOn hc₁.continuousOn hcJ.continuousOn hn₀ hn₁ hnJ
  obtain ⟨K, hK, C, hC, hcap, hweight⟩ := mixed_anchor_row_weights hcJ hn₀ hn₁ hnJ
  have hβ {x : ℝ} (hx : x ∈ I) : anchorBeta S s₀ s₁ x ∈ Icc 0 (m x) :=
    (mixed_anchorBeta_bounds hcJ.continuousOn hn₀ hn₁ hnJ hx).2
  have hq₀ {v : ℝ} (hv : v ∈ I) : 0 ≤ GW.q v :=
    mul_nonneg hv.1 (sub_nonneg.mpr hv.2)
  have hq₁ {v : ℝ} (hv : v ∈ I) : GW.q v ≤ 1 :=
    (mul_le_of_le_one_right hv.1 (by linarith [hv.1])).trans hv.2
  let C' := max C (Real.sqrt (4*K))
  refine ⟨dS, β', A, L, B, P, C', W, K, hP, hC.trans (le_max_left _ _), hW, hK, ?_,
    fun x hx v hv => ⟨hcap _ (orderedPair_mem hx hv), (hweight x hx v hv).1⟩,
    fun x hx v hv hne => ⟨hder x hx v hv hne, hcont x hx v hv hne, hB x hx v hv hne⟩⟩
  refine ⟨fun _ hx => (hβ hx).1, hβd, hβc, hβb, fun _ hx => (hβ hx).1.trans (hβ hx).2,
    fun _ hx => symmetricRow_continuousOn hcJ.continuousOn hx, hflow,
    fun _ hx => (abs_of_nonneg (hβ hx).1).trans_le (hβ hx).2, hβw,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    exact ⟨mul_nonneg (hnJ _ (orderedPair_mem hx hv)) (hq₀ hv),
      (mul_le_of_le_one_right (hnJ _ (orderedPair_mem hx hv)) (hq₁ hv)).trans
        ((le_abs_self _).trans (hA _ (orderedPair_mem hx hv)))⟩
  · intro v hv
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg (hq₀ hv)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hq₁ hv)).trans
      (by simpa only [Real.dist_eq] using (hL v hv).dist_le_mul x hx z hz)
  · exact fun x hx v hv hne => (hder x hx v hv hne).mul_const _
  · exact fun x hx => (hmeas x hx).mul
      (continuous_id.mul (continuous_const.sub continuous_id)).aestronglyMeasurable
  · intro x hx v hv hne
    rw [abs_mul, abs_of_nonneg (hq₀ hv)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hq₁ hv)).trans (hB x hx v hv hne)
  · exact fun x hx v hv hne => (hcont x hx v hv hne).mul continuousWithinAt_const
  · intro x hx v hv
    rw [abs_mul, abs_of_nonneg (hq₀ hv)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hq₁ hv)).trans
      (((hweight x hx v hv).1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  · exact fun x hx v hv => ((hweight x hx v hv).2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ((hβ hx).1.trans (hβ hx).2) _))

#print axioms mixed_halfRow_curvature
#print axioms mixed_anchor_row_weights
#print axioms mixed_anchor_rows

end GW.LEANFULLA
