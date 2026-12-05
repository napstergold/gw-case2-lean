import GW.LEANINT10.Quantile

/-! The likelihood fibre is invariant under an increasing time change. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators

namespace GW.LEANINT10

open LEANG1 LEANMIX

noncomputable section

abbrev OriginalObservation := (ℝ × ℝ) × Fin 3
abbrev OriginalSample (n : ℕ) := Fin n → OriginalObservation

/-- The observed original-time pair and its cell mark. -/
def originalRow {n : ℕ} (e : ℝ ≃o ℝ) (s : Sample n) : OriginalSample n :=
  fun i => (Prod.map e.symm e.symm (visitPair (s i).1), (s i).2)

theorem measurable_originalRow {n : ℕ} (e : ℝ ≃o ℝ) : Measurable (@originalRow n e) := by
  have hp : Measurable (Prod.map e.symm e.symm : ℝ × ℝ → ℝ × ℝ) :=
    (e.symm.continuous.measurable.comp measurable_fst).prodMk
      (e.symm.continuous.measurable.comp measurable_snd)
  exact measurable_pi_lambda _ fun i =>
    (((hp.comp visitPair_embedding.measurable).comp measurable_fst).prodMk measurable_snd).comp
      (measurable_pi_apply i)

private def originalCell (o : OriginalObservation) : Cell :=
  if o.2 = 0 then .inl o.1.1 else if o.2 = 1 then .inr (.inl o.1) else .inr (.inr o.1.2)

/-- The product of the probabilities of the marked cells. Independent
inspection densities contribute only a candidate-independent factor. -/
def originalLikelihood {n : ℕ} (s : OriginalSample n) (F : ℝ → ℝ) : ℝ :=
  reducedLikelihood (originalCell ∘ s) F

def originalFits {n : ℕ} (a b : ℝ) (s : OriginalSample n) : Set (ℝ → ℝ) :=
  { F | (Monotone F ∧ MapsTo F (Ioo a b) (Icc 0 1)) ∧
    ∀ G, (Monotone G ∧ MapsTo G (Ioo a b) (Icc 0 1)) →
      originalLikelihood s G ≤ originalLikelihood s F }

theorem originalLikelihood_transport {n : ℕ} (e : ℝ ≃o ℝ) (s : Sample n) (F : ℝ → ℝ) :
    originalLikelihood (originalRow e s) F =
      fullLikelihood (fun _ => 1) s (F ∘ e.symm) := by
  unfold originalLikelihood reducedLikelihood fullLikelihood
  apply Finset.prod_congr rfl
  intro i _
  change cellMass F (originalCell (Prod.map e.symm e.symm (visitPair (s i).1), (s i).2)) =
    cellMass (F ∘ e.symm) (occupied (s i).1 (s i).2)
  rcases s i with ⟨v, j⟩
  fin_cases j
  · rfl
  · change _ = cellMass (F ∘ e.symm) (occupied v 1)
    rw [show occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) from occupied_middle v 0]
    rfl
  · change _ = cellMass (F ∘ e.symm) (occupied v 2)
    rw [show occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) from occupied_last v]
    rfl

/-- Composition by the inverse clock maps the entire maximizing fibre
onto the quantile maximizing fibre, including arbitrary monotone
interpolants between observed visit times. -/
theorem originalFits_transport {a b : ℝ} {n : ℕ} (e : ℝ ≃o ℝ)
    (ha : e a = 0) (hb : e b = 1) (s : Sample n) (F : ℝ → ℝ) :
    F ∈ originalFits a b (originalRow e s) ↔ F ∘ e.symm ∈ fits s := by
  have hvalid (G : ℝ → ℝ) :
      (Monotone G ∧ MapsTo G (Ioo a b) (Icc 0 1)) ↔ ValidCDF (G ∘ e.symm) := by
    constructor
    · rintro ⟨hm, hrange⟩
      refine ⟨hm.comp e.symm.monotone, fun y hy => hrange ?_⟩
      rw [← e.symm_apply_apply a, ha, ← e.symm_apply_apply b, hb]
      exact ⟨e.symm.strictMono hy.1, e.symm.strictMono hy.2⟩
    · rintro ⟨hm, hrange⟩
      refine ⟨?_, ?_⟩
      · intro x y hxy
        simpa only [Function.comp_apply, e.symm_apply_apply] using hm (e.monotone hxy)
      · intro x hx
        have hs : e x ∈ Ioo (0:ℝ) 1 := by
          rw [← ha, ← hb]
          exact ⟨e.strictMono hx.1, e.strictMono hx.2⟩
        simpa only [Function.comp_apply, e.symm_apply_apply] using hrange (e x) hs
  change ((Monotone F ∧ MapsTo F (Ioo a b) (Icc 0 1)) ∧ _) ↔ (ValidCDF (F ∘ e.symm) ∧ _)
  constructor
  · rintro ⟨hF, hmax⟩
    refine ⟨(hvalid F).mp hF, fun G hG => ?_⟩
    have hcomp : G ∘ e ∘ e.symm = G := funext fun x => by simp
    have hG' : Monotone (G ∘ e) ∧ MapsTo (G ∘ e) (Ioo a b) (Icc 0 1) :=
      (hvalid _).mpr (by simpa [Function.comp_assoc, hcomp] using hG)
    have h := hmax _ hG'
    rw [originalLikelihood_transport, originalLikelihood_transport,
      Function.comp_assoc, hcomp] at h
    exact h
  · rintro ⟨hF, hmax⟩
    refine ⟨(hvalid F).mpr hF, fun G hG => ?_⟩
    rw [originalLikelihood_transport, originalLikelihood_transport]
    exact hmax _ ((hvalid G).mp hG)

/-- The mark with equality assigned to the cell on the left. -/
def originalObserve (p : (ℝ × ℝ) × ℝ) : OriginalObservation :=
  (p.1, if p.2 ≤ p.1.1 then 0 else if p.2 ≤ p.1.2 then 1 else 2)

theorem measurable_originalObserve : Measurable originalObserve :=
  measurable_fst.prodMk
    (measurable_const.ite (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
      (measurable_const.ite (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
        measurable_const))

/-- Independent original visit pairs and event times, observed only through
the original visit pair and the occupied cell. -/
def originalSampleLaw (ν : Measure ℝ) (η : Measure (ℝ × ℝ)) (n : ℕ) :
    Measure (OriginalSample n) :=
  (Measure.pi fun _ : Fin n => η.prod ν).map fun s i => originalObserve (s i)

instance originalSampleLaw_probability (ν : Measure ℝ) (η : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η] (n : ℕ) :
    IsProbabilityMeasure (originalSampleLaw ν η n) := by
  have hm : Measurable (fun (s : Fin n → (ℝ × ℝ) × ℝ) i => originalObserve (s i)) :=
    measurable_pi_lambda _ fun i => measurable_originalObserve.comp (measurable_pi_apply i)
  constructor
  rw [originalSampleLaw, Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.pi_univ]
  simp

theorem originalSampleLaw_transport (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (η : Measure (ℝ × ℝ))
    (e : ℝ ≃o ℝ) (hη : μ.map (Prod.map e.symm e.symm ∘ visitPair) = η)
    (hinv : ∀ y ∈ Ioo (0:ℝ) 1, cdf ν (e.symm y) = y) (n : ℕ) :
    (sampleLaw μ id n).map (originalRow e) = originalSampleLaw ν η n := by
  let Q : ℝ → ℝ := e.symm
  let pair : Schedule 1 → ℝ × ℝ := Prod.map Q Q ∘ visitPair
  have hpair : Measurable pair :=
    ((e.symm.continuous.measurable.comp measurable_fst).prodMk
      (e.symm.continuous.measurable.comp measurable_snd)).comp visitPair_embedding.measurable
  have hlatent : MeasurePreserving (Prod.map pair (id : ℝ → ℝ)) (μ.prod ν) (η.prod ν) := by
    refine ⟨hpair.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map μ ν hpair measurable_id, hη, Measure.map_id]
  letI : IsProbabilityMeasure η := hη ▸ isProbabilityMeasure_map hpair.aemeasurable
  have hrows := measurePreserving_pi (fun _ : Fin n => μ.prod ν) (fun _ => η.prod ν) (fun _ => hlatent)
  have hobs : Measurable (fun (s : Fin n → Schedule 1 × ℝ) i => observe Q (s i)) :=
    measurable_pi_lambda _ fun i => (measurable_observe e.symm.continuous.measurable).comp
      (measurable_pi_apply i)
  have hraw : Measurable (fun (s : Fin n → (ℝ × ℝ) × ℝ) i => originalObserve (s i)) :=
    measurable_pi_lambda _ fun i => measurable_originalObserve.comp (measurable_pi_apply i)
  rw [← sampleLaw_from_independent μ ν e.symm.continuous.measurable
        (e.symm.monotone.monotoneOn _) hinv, Measure.map_map (measurable_originalRow e) hobs,
    originalSampleLaw, ← hrows.map_eq, Measure.map_map hraw hrows.measurable]
  rfl

#print axioms measurable_originalRow
#print axioms originalLikelihood_transport
#print axioms originalFits_transport
#print axioms measurable_originalObserve
#print axioms originalSampleLaw_probability
#print axioms originalSampleLaw_transport

end
end GW.LEANINT10
