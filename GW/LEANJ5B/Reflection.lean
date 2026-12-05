import GW.LEANJ4B.Boundary

/-! The reflected rows are iid under the reflected schedule law.
The probability argument for the strict right boundary can therefore
be applied a second time to obtain the strict left boundary. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANJ5B

open LEANG1 LEANH4 LEANMIX

/-- The schedule component of the existing reflection of marked observations. -/
def reverseVisits (v : Schedule 1) : Schedule 1 := (reflectObservation (v, 0)).1

theorem measurable_reverseVisits : Measurable reverseVisits := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro j
  exact measurable_const.sub (measurable_visit j.rev)

private theorem measurable_reflect_obs : Measurable reflectObservation :=
  (measurable_reverseVisits.comp measurable_fst).prodMk
    ((measurable_of_countable (fun i : Fin 3 => i.rev)).comp measurable_snd)

private theorem reflect_base (μ : Measure (Schedule 1)) :
    (observationBase μ).map reflectObservation = observationBase (μ.map reverseVisits) := by
  unfold observationBase
  rw [← Measure.mapₗ_apply_of_measurable measurable_reflect_obs, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable measurable_reflect_obs]
  let f (i : Fin 3) := (μ.map reverseVisits).map (fun v => (v,i))
  calc
    _ = ∑ i : Fin 3, f i.rev := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [f]
      have hpair (j : Fin 3) : Measurable (fun v : Schedule 1 => (v,j)) :=
        measurable_id.prodMk measurable_const
      rw [Measure.map_map measurable_reflect_obs (hpair i),
        Measure.map_map (hpair i.rev) measurable_reverseVisits]
      rfl
    _ = ∑ i : Fin 3, f i := Equiv.sum_comp Fin.revPerm f

/-- Both the design base and the mark density transform by reflection. -/
theorem reflect_observation_law (μ : Measure (Schedule 1)) :
    (observationLaw μ id).map reflectObservation =
      observationLaw (μ.map reverseVisits) id := by
  let D (o : Observation) := ENNReal.ofReal (cellMass id (reduce o))
  have hD : Measurable D :=
    ((measurable_cellMass measurable_id).comp measurable_reduce).ennreal_ofReal
  have hmass (o : Observation) : D (reflectObservation o) = D o := by
    have h := reflect_likelihood (n := 1) (fun _ => o) id
    have hid : reflectFit id = id := by funext t; simp [reflectFit]
    rw [hid] at h
    simpa [fullLikelihood, reduce, D, Function.comp_def] using congrArg ENNReal.ofReal h
  ext s hs
  rw [Measure.map_apply measurable_reflect_obs hs]
  change (observationBase μ).withDensity D (reflectObservation ⁻¹' s) =
    (observationBase (μ.map reverseVisits)).withDensity D s
  rw [← reflect_base, withDensity_apply _ (measurable_reflect_obs hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_reflect_obs hs), ← lintegral_indicator hs,
    lintegral_map (hD.indicator hs) measurable_reflect_obs]
  apply lintegral_congr
  intro o
  by_cases ho : reflectObservation o ∈ s <;> simp [ho, hmass]

/-- The full reflected sample law, including the exact joint law of the marks. -/
theorem reflect_sample_law (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ) :
    (sampleLaw μ id n).map reflectSample = sampleLaw (μ.map reverseVisits) id n := by
  letI : IsProbabilityMeasure (μ.map reverseVisits) :=
    isProbabilityMeasure_map measurable_reverseVisits.aemeasurable
  letI := observationLaw_probability (μ.map reverseVisits) validCDF_id
  exact (measurePreserving_pi (fun _ : Fin n => observationLaw μ id)
    (fun _ => observationLaw (μ.map reverseVisits) id)
    (fun _ => ⟨measurable_reflect_obs, reflect_observation_law μ⟩)).map_eq

private def reversePair (p : ℝ × ℝ) : ℝ × ℝ := (1 - p.2, 1 - p.1)

private theorem reversePair_involutive (p : ℝ × ℝ) : reversePair (reversePair p) = p := by
  simp [reversePair]

/-- The reflected schedule retains the compact design density, with the
coordinates reversed about the midpoint. -/
theorem reflect_compact_design (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ}
    (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J) :
    (μ.map reverseVisits).map visitPair = originalDesign 0 1
      (fun p => J (1-p.2, 1-p.1)) := by
  have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have hp : MeasurePreserving reversePair volume volume :=
    (Measure.measurePreserving_sub_left volume ((1 : ℝ), (1 : ℝ))).comp hswap
  have hcomp : visitPair ∘ reverseVisits = reversePair ∘ visitPair := by
    funext v
    rfl
  have hv := visitPair_embedding.measurable
  rw [Measure.map_map hv measurable_reverseVisits, hcomp, ← Measure.map_map hp.measurable hv, hμ]
  let U := orderedTriangle (0 : ℝ) 1
  have hU : MeasurableSet U := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have heq : reversePair ⁻¹' U = U := by
    ext p
    change ((1-p.2 ∈ Ioo (0:ℝ) 1 ∧ 1-p.1 ∈ Ioo (0:ℝ) 1 ∧ 1-p.2 < 1-p.1) ↔
      p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧ p.1 < p.2)
    simp only [mem_Ioo]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩,by linarith⟩
  have hvol : ((volume : Measure (ℝ × ℝ)).restrict U).map reversePair = volume.restrict U := by
    nth_rw 1 [← heq]
    rw [← Measure.restrict_map hp.measurable hU, hp.map_eq]
  ext E hE
  rw [Measure.map_apply hp.measurable hE]
  change ((volume.restrict U).withDensity (ENNReal.ofReal ∘ J)) (reversePair ⁻¹' E) =
    ((volume.restrict U).withDensity (ENNReal.ofReal ∘ J ∘ reversePair)) E
  rw [withDensity_apply _ (hp.measurable hE), withDensity_apply _ hE,
    ← lintegral_indicator (hp.measurable hE), ← lintegral_indicator hE]
  have hD : Measurable (E.indicator (ENNReal.ofReal ∘ J ∘ reversePair)) :=
    ((hJ.comp hp.measurable).ennreal_ofReal).indicator hE
  conv_rhs => rw [← hvol, lintegral_map hD hp.measurable]
  apply lintegral_congr
  intro p
  by_cases hm : reversePair p ∈ E <;> simp [hm, reversePair_involutive]

/-- Use two right-boundary events to bracket every fit on its original ball. -/
theorem strict_finite_row_boundaries (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (n : ℕ) (l e x : ℝ) (ball leftBall : Sample n → (ℝ → ℝ) → Prop)
    {δR δL : ℝ≥0∞}
    (hball : ∀ s F, F ∈ fits s → ball s F → leftBall (reflectSample s) (reflectFit F))
    (hR : LEANG3.Except (sampleLaw μ id n) δR (fun s => ∀ F ∈ fits s, ball s F → x < F e))
    (hL : LEANG3.Except (sampleLaw (μ.map reverseVisits) id n) δL
      (fun s => ∀ F ∈ fits s, leftBall s F → 1 - x < F (1 - l))) :
    LEANG3.Except (sampleLaw μ id n) (δR + δL)
      (fun s => ∀ F ∈ fits s, ball s F → F l < x ∧ x < F e) := by
  rw [← reflect_sample_law] at hL
  have hm : Measurable (@reflectSample n) :=
    measurable_pi_lambda _ (fun i => measurable_reflect_obs.comp (measurable_pi_apply i))
  refine (hR.union (LEANJ4B.except_map_pullback hm hL)).mono le_rfl ?_
  intro s hs F hF hb
  have hl := hs.2 (reflectFit F) (reflect_mem_fits hF) (hball s F hF hb)
  change 1 - x < 1 - F (1 - (1 - l)) at hl
  rw [show (1 : ℝ) - (1 - l) = l by ring] at hl
  exact ⟨by linarith, hs.1 F hF hb⟩

#print axioms measurable_reverseVisits
#print axioms reflect_observation_law
#print axioms reflect_sample_law
#print axioms reflect_compact_design
#print axioms strict_finite_row_boundaries

end GW.LEANJ5B
