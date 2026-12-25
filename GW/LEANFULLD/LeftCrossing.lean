import GW.LEANFULLD.SignedCrossingEvent
import GW.LEANFULLC.RoughCrossingBoth

/-! The negative tilt of the original fit helps the left boundary
comparison after reflection. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLD

open LEANFBALL LEANG1 LEANG3 LEANH4 LEANJ4A LEANJ5B LEANMIX LEANQR LEANTILT LEANUNIF
  LEANFULLC LEANI1
open private reflect_involutive from GW.LEANH4.Reflection
open private measurable_reflect_obs from GW.LEANJ5B.Reflection

private abbrev I := Icc (0 : ℝ) 1

noncomputable section

/-- Reflect one event and reverse the sign of the population tilt. -/
theorem nonnegative_tilt_reflect (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hsym : ∀ x u, J (x,u) = J (u,x))
    {y D B Q : ℝ} {n : ℕ} {ε : ℝ≥0∞}
    (h : Except (sampleLaw μ id n) ε (fun row =>
      ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) y D B Q n F ∧
        radialTilt (foldedRow (fun x u => J (x,u)) F y) D (cutoff (5/12) n) /
            (scale n*Real.log n) ≤ 0)) :
    Except (sampleLaw (μ.map reverseVisits) id n) ε (fun row =>
      ∀ F ∈ fits row, inFittingBalls (twoVisitDesign (μ.map reverseVisits)) (1-y) D B Q n F ∧
        0 ≤ radialTilt (foldedRow (fun x u => J (1-u,1-x)) F (1-y)) D (cutoff (5/12) n) /
            (scale n*Real.log n)) := by
  rw [← reflect_sample_law μ n]
  obtain ⟨bad,hbad,hgood,hmeasure⟩ := h
  have hm : Measurable (@reflectSample n) :=
    measurable_pi_lambda _ fun i => measurable_reflect_obs.comp (measurable_pi_apply i)
  have hobs (o : Observation) : reflectObservation (reflectObservation o) = o := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change 1-(1-o.1.val i.rev.rev) = o.1.val i
      rw [Fin.rev_rev,sub_sub_cancel]
    · exact Fin.rev_rev _
  have hsample (s : Sample n) : reflectSample (reflectSample s) = s := by
    funext i
    exact hobs (s i)
  let E := reflectSample ⁻¹' bad
  refine ⟨E,hm hbad,?_ ,?_⟩
  · intro row hrow F hF
    have hF' := reflect_mem_fits hF
    obtain ⟨hballs,htilt⟩ := hgood (reflectSample row) hrow (reflectFit F) hF'
    have hR := weightedError_reflect μ hF'.1.1.measurable
    rw [reflect_involutive] at hR
    refine ⟨⟨hR.le.trans hballs.1,?_⟩,?_⟩
    · intro v hv
      have hv' : 1-v ∈ Icc (y-D) (y+D) := ⟨by linarith [hv.2],by linarith [hv.1]⟩
      have hh := hballs.2 _ hv'
      unfold reflectFit at hh
      rw [sub_sub_cancel, show 1-F v-(1-v) = -(F v-v) by ring, abs_neg] at hh
      exact hh
    · let J' := fun p : ℝ × ℝ => J (1-p.2,1-p.1)
      have hsymmetric (k : ℝ × ℝ → ℝ) (hk : ∀ x u, k (x,u) = k (u,x)) :
          symmetricRow k = fun x u => k (x,u) := by
        funext x u
        unfold symmetricRow
        rcases le_total x u with hxu | hux
        · rw [min_eq_left hxu,max_eq_right hxu]
        · rw [min_eq_right hux,max_eq_left hux,hk u x]
      have hR' := radialTilt_reflect J (reflectFit F) y D (LEANI1.cutoff (5/12) n)
      change radialTilt (foldedRow (symmetricRow J') (reflectFit (reflectFit F)) (1-y)) D _ = _ at hR'
      rw [reflect_involutive,hsymmetric J hsym,hsymmetric J' (fun x u => hsym (1-u) (1-x))] at hR'
      change 0 ≤ radialTilt (foldedRow (fun x u => J' (x,u)) F (1-y)) D (cutoff (5/12) n) /
        (scale n*Real.log n)
      rw [hR',neg_div]
      exact neg_nonneg.mpr htilt
  · rw [Measure.map_apply hm (hm hbad)]
    have hEE : reflectSample ⁻¹' E = bad := by ext s; simp [E,hsample]
    rwa [hEE]

set_option maxHeartbeats 850000 in
/-- The original fit lies strictly below the test at the left boundary. -/
theorem left_crossing_of_nonpositive_tilt
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {K y D width C : ℝ} {A γ : ℝ≥0} (hK : 0 < K) (hD : 0 < D)
    (hDw : D < width) (hγ : 0 < γ) (hj : 0 < J (y,y))
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K)
    (hreg : HolderOnWith A γ J (diagonalStrip width))
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (y-D) (y+D) → RowIntegralBound J x C)
    (hlo : 0 < y-D) (hhi : y+D < 1)
    {f : Filter ℕ} (hf : f ≤ atTop)
    (hfit : ∀ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∃ Q > (0 : ℝ),
      ∀ᶠ n in f, Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) y D B Q n F ∧
          radialTilt (foldedRow (fun x u => J (x,u)) F y) D (cutoff (5/12) n) /
            (scale n*Real.log n) ≤ 0)) :
    ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ᶠ n in f,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits row, F (y-scale n*R) < LEANINT.testLevel y z n) := by
  let R (p : ℝ × ℝ) := (1-p.2,1-p.1)
  let J' := J ∘ R
  let μ' := μ.map reverseVisits
  have hJ' : Measurable J' :=
    hJ.comp ((measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst))
  letI : IsProbabilityMeasure μ' := isProbabilityMeasure_map measurable_reverseVisits.aemeasurable
  have hμ' : μ'.map visitPair = originalDesign 0 1 J' := reflect_compact_design μ hJ hμ
  have hsym' (x u : ℝ) : J' (x,u) = J' (u,x) := hsym (1-u) (1-x)
  have hmem (x) (hx : x ∈ I) : 1-x ∈ I := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hcap' (p) (hp : p ∈ I ×ˢ I) : J' p ∈ Icc 0 K :=
    hcap (R p) ⟨hmem _ hp.2,hmem _ hp.1⟩
  have hstrip (p) (hp : p ∈ diagonalStrip width) : R p ∈ diagonalStrip width := by
    refine ⟨⟨hmem _ hp.1.2,hmem _ hp.1.1⟩,?_⟩
    change |(1-p.1)-(1-p.2)| ≤ width
    rw [show (1-p.1)-(1-p.2) = p.2-p.1 by ring]
    exact hp.2
  have hRdist (p q : ℝ × ℝ) : dist (R p) (R q) = dist p q := by
    simp only [R, Prod.dist_eq, Real.dist_eq]
    rw [show 1-p.2-(1-q.2) = -(p.2-q.2) by ring, show 1-p.1-(1-q.1) = -(p.1-q.1) by ring,
      abs_neg,abs_neg,max_comm]
  have hreg' : HolderOnWith A γ J' (diagonalStrip width) := by
    intro p hp q hq
    change edist (J (R p)) (J (R q)) ≤ _
    simpa only [edist_dist, hRdist] using hreg _ (hstrip _ hp) _ (hstrip _ hq)
  have hj' : 0 < J' (1-y,1-y) := by
    change 0 < J (1-(1-y),1-(1-y))
    rwa [sub_sub_cancel]
  have hR2' := ae_rowIntegralBound_reflect hJ hsym hR2
  rw [show 1-(y+D) = (1-y)-D by ring,show 1-(y-D) = (1-y)+D by ring] at hR2'
  have hfit' (ε : ℝ) (hε : 0 < ε) := hfit ε hε
  have hright := right_crossing_of_nonnegative_tilt μ' hJ' hμ' hsym'
    hK hD hDw hγ hj' hcap' hreg' hR2' (by linarith) (by linarith) hf (by
      intro ε hε
      obtain ⟨B,hB,Q,hQ,hjoint⟩ := hfit' ε hε
      exact ⟨B,hB,Q,hQ,hjoint.mono (fun _ h => nonnegative_tilt_reflect μ hsym h)⟩)
  intro z ε hε
  filter_upwards [hright (-z) ε hε] with R hR
  filter_upwards [hR] with n hn
  have hm : Measurable (@reflectSample n) :=
    measurable_pi_lambda _ fun i => measurable_reflect_obs.comp (measurable_pi_apply i)
  have h : Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
      ∀ F ∈ fits (reflectSample row), LEANINT.testLevel (1-y) (-z) n < F ((1-y)+scale n*R)) :=
    LEANJ4B.except_map_pullback hm ((reflect_sample_law μ n).symm ▸ hn)
  exact h.mono le_rfl fun row hrow F hF => by
    have hb := hrow (reflectFit F) (reflect_mem_fits hF)
    change (1-y)+scale n*(-z) < 1-F (1-((1-y)+scale n*R)) at hb
    rw [show 1-((1-y)+scale n*R) = y-scale n*R by ring] at hb
    change F (y-scale n*R) < y+scale n*z
    linarith only [hb]

#print axioms nonnegative_tilt_reflect
#print axioms left_crossing_of_nonpositive_tilt

end
end GW.LEANFULLD
