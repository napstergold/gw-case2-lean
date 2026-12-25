import GW.LEANFULLC.PrefixComparison
import GW.LEANFULLC.PrefixReflection
import GW.LEANUNIF.Reflection

/-! Both preliminary directions use the same signed annular estimate. -/

open Filter MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

open LEANANCH LEANFBALL LEANFBALL2 LEANG1 LEANH4 LEANHALV2 LEANJ4A LEANJ5B LEANMIX LEANQR
  LEANTERM LEANTILT LEANUNIF

open private valid_reflect from GW.LEANH4.Reflection

set_option maxHeartbeats 850000 in
/-- One signed tilt controls the fitted exteriors in both sample
orientations. The fit, weighted radius and row bound reflect together. -/
theorem eventual_rough_preliminary_exterior_both
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {M C f w D r B ε : ℝ} {A γ : ℝ≥0}
    (hM : 0 ≤ M) (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, J p ∈ Icc 0 M)
    (hreg : HolderOnWith A γ J (diagonalStrip w)) (hγ : 0 < γ) (hf : 0 < f)
    (hD : 0 < D) (hD₁ : D ≤ 1) (hDw : 2*D ≤ w) (hr : 0 < r) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ row : Sample n,
      RectangleCounts (observationLaw μ id) row (20*Real.log ((n:ℝ)+1)) →
      RectangleCounts (observationLaw (μ.map reverseVisits) id) (reflectSample row)
        (20*Real.log ((n:ℝ)+1)) →
      ∀ (y : ℝ), 0 < y-D → y+D < 1 →
        (∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
          x ∈ Icc (y-D) (y+D) → RowIntegralBound J x C) →
        (∀ x ∈ Icc (y-D) (y+D), f ≤ visitWeight J x) →
      ∀ F : ℝ → ℝ, ValidCDF F →
        weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n →
        (∀ v, |v-y| ≤ D → |F v-v| ≤ coarseRadius n) →
      ∀ Δ ∈ Icc (fitScale n) (coarseRadius n),
        (∀ v, |v-y| ≤ halvingBuffer r n → |F v-v| ≤ Δ) →
        let a := Δ*(Real.log n)^(2/5:ℝ)
        let T := (n:ℝ)*Δ^2*Real.log ((n:ℝ)+1)
        |radialTilt (foldedRow (fun x u => J (x,u)) F y) D a| ≤ ε/16*(Δ*Real.log n) →
        (∀ c ∈ Icc y (y+3*Δ), -(ε*T) ≤ fittedExterior row F y Δ a c) ∧
        (∀ c ∈ Icc (1-y) (1-y+3*Δ),
          -(ε*T) ≤ fittedExterior (reflectSample row) (reflectFit F) (1-y) Δ a c) := by
  let R (p : ℝ × ℝ) := (1-p.2,1-p.1)
  let μ' := μ.map reverseVisits
  let J' := J ∘ R
  let I := Icc (0:ℝ) 1
  have hJ' : Measurable J' :=
    hJ.comp ((measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst))
  letI : IsProbabilityMeasure μ' := isProbabilityMeasure_map measurable_reverseVisits.aemeasurable
  have hμ' : μ'.map visitPair = originalDesign 0 1 J' := reflect_compact_design μ hJ hμ
  have hsym' (x u : ℝ) : J' (x,u) = J' (u,x) := hsym (1-u) (1-x)
  have hmem (x) (hx : x ∈ I) : 1-x ∈ I := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hcap' (p) (hp : p ∈ I ×ˢ I) : J' p ∈ Icc 0 M :=
    hcap (R p) ⟨hmem _ hp.2,hmem _ hp.1⟩
  have hstrip (p) (hp : p ∈ diagonalStrip w) : R p ∈ diagonalStrip w := by
    refine ⟨⟨hmem _ hp.1.2,hmem _ hp.1.1⟩, ?_⟩
    change |(1-p.1)-(1-p.2)| ≤ w
    rw [show (1-p.1)-(1-p.2) = p.2-p.1 by ring]
    exact hp.2
  have hRdist (p q : ℝ × ℝ) : dist (R p) (R q) = dist p q := by
    simp only [R, Prod.dist_eq, Real.dist_eq]
    rw [show 1-p.2-(1-q.2) = -(p.2-q.2) by ring, show 1-p.1-(1-q.1) = -(p.1-q.1) by ring,
      abs_neg, abs_neg, max_comm]
  have hreg' : HolderOnWith A γ J' (diagonalStrip w) := by
    intro p hp q hq
    change edist (J (R p)) (J (R q)) ≤ _
    have he : edist (R p) (R q) = edist p q := by simp only [edist_dist, hRdist]
    simpa only [he] using hreg _ (hstrip _ hp) _ (hstrip _ hq)
  have hweight_reflect (x : ℝ) (hx : x ∈ I) : visitWeight J' x = visitWeight J (1-x) := by
    have h₁ := pooledRowMass_eq_two_visitWeight hsym' (fun p hp => (hcap' p hp).1) hx
    have h₂ := pooledRowMass_eq_two_visitWeight hsym (fun p hp => (hcap p hp).1) (hmem x hx)
    have h := pooledRowMass_reflect hsym x
    change pooledRowMass J' x = pooledRowMass J (1-x) at h
    linarith only [h₁,h₂,h]
  have sorted (j : ℝ × ℝ → ℝ) (hj : ∀ x u, j (x,u) = j (u,x)) :
      symmetricRow j = fun x u => j (x,u) := by
    funext x u
    unfold symmetricRow
    rcases le_total x u with hu | hu
    · rw [min_eq_left hu,max_eq_right hu]
    · rw [min_eq_right hu,max_eq_left hu,hj u x]
  filter_upwards [
    eventual_rough_preliminary_exterior μ hJ hμ hsym (C := C) hM hcap hreg hγ hf hD hD₁ hDw hr hB hε,
    eventual_rough_preliminary_exterior μ' hJ' hμ' hsym' (C := C) hM hcap' hreg' hγ hf hD hD₁ hDw hr hB hε]
    with n hright hleft
  intro row hrect hrect' y hy₀ hy₁ hR2 hfloor F hF hball hcoarse Δ hΔ hlocal a T hTilt
  have hR2' := ae_rowIntegralBound_reflect hJ hsym hR2
  have hends₁ : 1-(y+D) = (1-y)-D := by ring
  have hends₂ : 1-(y-D) = (1-y)+D := by ring
  rw [hends₁,hends₂] at hR2'
  have hfloor' (x : ℝ) (hx : x ∈ Icc ((1-y)-D) ((1-y)+D)) : f ≤ visitWeight J' x := by
    rw [hweight_reflect x ⟨by linarith [hx.1],by linarith [hx.2]⟩]
    exact hfloor _ ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have herror (v : ℝ) : |reflectFit F v-v| = |F (1-v)-(1-v)| := by
    unfold reflectFit
    rw [show 1-F (1-v)-v = -(F (1-v)-(1-v)) by ring,abs_neg]
  have hrad (v : ℝ) : |1-v-y| = |v-(1-y)| := by
    rw [show 1-v-y = -(v-(1-y)) by ring,abs_neg]
  have hTilt' := radialTilt_reflect J F y D a
  change radialTilt (foldedRow (symmetricRow J') (reflectFit F) (1-y)) D a = _ at hTilt'
  rw [sorted J' hsym', sorted J hsym] at hTilt'
  refine ⟨hright row hrect y hy₀ hy₁ hR2 ((ae_restrict_mem measurableSet_Icc).mono hfloor)
      F hF hball hcoarse Δ hΔ hlocal hTilt,
    hleft (reflectSample row) hrect' (1-y) (by linarith) (by linarith) hR2'
      ((ae_restrict_mem measurableSet_Icc).mono hfloor') (reflectFit F) (valid_reflect hF) ?_ ?_ Δ hΔ ?_ ?_⟩
  · exact (weightedError_reflect μ hF.1.measurable).trans_le hball
  · intro v hv
    exact (herror v).trans_le (hcoarse _ ((hrad v).trans_le hv))
  · intro v hv
    exact (herror v).trans_le (hlocal _ ((hrad v).trans_le hv))
  · change |radialTilt (foldedRow (fun x u => J' (x,u)) (reflectFit F) (1-y)) D a| ≤ _
    rwa [hTilt',abs_neg]

#print axioms eventual_rough_preliminary_exterior_both

end GW.LEANFULLC
