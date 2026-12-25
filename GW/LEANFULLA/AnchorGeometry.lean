import GW.LEANFULLA.AnchorCoefficients

/-! Geometry shared by the inverse test and the annular comparison. -/

open Filter MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANQR (symmetricRow)

open private isClosed_closedTriangle from GW.LEANFULLA.Marginals
open private orderedPair_mem symmetricRow_continuousOn from GW.LEANFULLA.VisitDensity

private abbrev I := Icc (0 : ℝ) 1

private theorem symmetricRow_comm (J : ℝ × ℝ → ℝ) (x v : ℝ) :
    symmetricRow J x v = symmetricRow J v x :=
  congrArg J (Prod.ext (min_comm x v) (max_comm x v))

private def supportedPair (J : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (closedTriangle 0 1).indicator J

private theorem supportedPair_measurable {J : ℝ × ℝ → ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1)) : Measurable (supportedPair J) := by
  classical
  rw [supportedPair, ← piecewise_eq_indicator]
  exact hJ.measurable_piecewise continuousOn_const isClosed_closedTriangle.measurableSet

private theorem supportedPair_row_eq (J : ℝ × ℝ → ℝ) {x v : ℝ} (hx : x ∈ I) (hv : v ∈ I) :
    symmetricRow (supportedPair J) x v = symmetricRow J x v :=
  indicator_of_mem (orderedPair_mem hx hv) J

private theorem supportedRow_measurable {J : ℝ × ℝ → ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1)) :
    Measurable (fun p : ℝ × ℝ => symmetricRow (supportedPair J) p.1 p.2) :=
  (supportedPair_measurable hJ).comp ((measurable_fst.min measurable_snd).prodMk
    (measurable_fst.max measurable_snd))

private theorem supportedRow_bound {J : ℝ × ℝ → ℝ} {y K : ℝ}
    (hy : y ∈ I) (hK : 0 ≤ K) (hcap : ∀ x ∈ I, |symmetricRow J y x| ≤ K) (x : ℝ) :
    |symmetricRow (supportedPair J) y x| ≤ K := by
  by_cases h : (min y x, max y x) ∈ closedTriangle 0 1
  · have hx : x ∈ I := ⟨h.1.1.trans (min_le_right _ _), (le_max_right _ _).trans h.2.1.2⟩
    rw [supportedPair_row_eq J hy hx]
    exact hcap x hx
  · simpa only [symmetricRow, supportedPair, indicator_of_not_mem h, abs_zero] using hK

/-- The positive square also bounds the endpoint weight below, so that the
weighted fit controls ordinary energy in the annular window. -/
theorem mixed_visit_weight_lower {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1))
    (hs₀ : ∀ x ∈ I, 0 ≤ s₀ x) (hs₁ : ∀ x ∈ I, 0 ≤ s₁ x)
    (hJ₀ : ∀ p ∈ closedTriangle 0 1, 0 ≤ J p)
    {y D κ : ℝ} (hD : 0 < D) (hlo : 0 ≤ y-D) (hhi : y+2*D ≤ 1)
    (hpos : ∀ x ∈ Icc (y-D) (y+2*D), ∀ v ∈ Icc (y-D) (y+2*D), κ ≤ symmetricRow J x v)
    {x : ℝ} (hx : x ∈ Icc (y-D) (y+D)) :
    κ*D ≤ mixedVisitWeight s₀ s₁ J x := by
  let V := Ioo (y+D) (y+2*D)
  let S := symmetricRow J
  have hxI : x ∈ I := ⟨hlo.trans hx.1, by linarith [hx.2]⟩
  have hV : V ⊆ I := fun _ hv => ⟨by linarith [hv.1], hv.2.le.trans hhi⟩
  have hS : IntegrableOn (S x) I (volume : Measure ℝ) :=
    (symmetricRow_continuousOn hJ hxI).integrableOn_Icc
  have hvol : volume V = ENNReal.ofReal D := by
    change volume (Ioo (y+D) (y+2*D)) = _
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hconst : IntegrableOn (fun _ : ℝ => κ) V (volume : Measure ℝ) :=
    integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
  calc
    κ*D = ∫ _ in V, κ := by
      rw [setIntegral_const, measureReal_def, hvol, ENNReal.toReal_ofReal hD.le, smul_eq_mul, mul_comm]
    _ ≤ ∫ v in V, S x v := by
      refine setIntegral_mono_on hconst (hS.mono_set hV) measurableSet_Ioo fun v hv => ?_
      exact hpos x ⟨hx.1, by linarith [hx.2]⟩ v ⟨by linarith [hv.1], hv.2.le⟩
    _ ≤ ∫ v in I, S x v := setIntegral_mono_set hS
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hv => hJ₀ _ (orderedPair_mem hxI hv))
      (Eventually.of_forall hV)
    _ ≤ mixedVisitWeight s₀ s₁ J x := (mixed_anchorBeta_bounds hJ hs₀ hs₁ hJ₀ hxI).1.2

#print axioms mixed_visit_weight_lower

end GW.LEANFULLA
