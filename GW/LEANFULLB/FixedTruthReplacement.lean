import GW.LEANFULLB.FixedTruthProductHellinger

/-! Row replacement and the law of the inserted points in S15.5. -/

open Function MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

variable {X : Type*} [MeasurableSpace X]

noncomputable def fixedTruthReplacementProbability (P : Measure X) (R Z : Set X)
    (θ : ℝ≥0∞) : ℝ≥0∞ :=
  θ / P R * P Z

/-- Keep the original row on the diagonal, except for the deleted fraction
of right rows. The product term draws the two replacement coordinates
independently from their restricted measures. -/
noncomputable def fixedTruthReplacement (P : Measure X) (R Z : Set X)
    (θ : ℝ≥0∞) : Measure (X × X) :=
  ((P.restrict Rᶜ + (1 - fixedTruthReplacementProbability P R Z θ) • P.restrict R).map
    (fun x => (x, x))) + (θ / P R) • (P.restrict R).prod (P.restrict Z)

/-- The modified law reduces right mass by the replacement probability
and increases the left mass in the insertion zone by the tilt. -/
noncomputable def fixedTruthModified (P : Measure X) (R Z : Set X)
    (θ : ℝ≥0∞) : Measure X :=
  P.restrict Rᶜ + (1 - fixedTruthReplacementProbability P R Z θ) • P.restrict R +
    θ • P.restrict Z

theorem fixed_truth_replacement_marginals (P : Measure X) [IsFiniteMeasure P]
    {R Z : Set X} (hR : MeasurableSet R) (hPR : P R ≠ 0) {θ : ℝ≥0∞}
    (hprob : fixedTruthReplacementProbability P R Z θ ≤ 1) :
    (fixedTruthReplacement P R Z θ).map Prod.fst = P ∧
      (fixedTruthReplacement P R Z θ).map Prod.snd = fixedTruthModified P R Z θ := by
  have hd : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  have hf : Prod.fst ∘ (fun x : X => (x, x)) = id := rfl
  have hs : Prod.snd ∘ (fun x : X => (x, x)) = id := rfl
  constructor
  · rw [fixedTruthReplacement, Measure.map_add _ _ measurable_fst,
      Measure.map_map measurable_fst hd, hf, Measure.map_id, Measure.map_smul,
      Measure.map_fst_prod, Measure.restrict_apply_univ, smul_smul]
    change P.restrict Rᶜ + (1 - fixedTruthReplacementProbability P R Z θ) • P.restrict R +
      fixedTruthReplacementProbability P R Z θ • P.restrict R = P
    rw [add_assoc, ← add_smul, tsub_add_cancel_of_le hprob, one_smul,
      add_comm, Measure.restrict_add_restrict_compl hR]
  · rw [fixedTruthReplacement, fixedTruthModified, Measure.map_add _ _ measurable_snd,
      Measure.map_map measurable_snd hd, hs, Measure.map_id, Measure.map_smul,
      Measure.map_snd_prod, Measure.restrict_apply_univ, smul_smul,
      ENNReal.div_mul_cancel hPR (measure_ne_top P R)]

/-- Inserting in a smaller set inside the zone has exact mass `θ * P S`.
Disjointness of the right and left marks removes the diagonal contribution. -/
theorem fixed_truth_replacement_insertion (P : Measure X) [IsFiniteMeasure P]
    {R Z S : Set X} (hR : MeasurableSet R) (hS : MeasurableSet S)
    (hPR : P R ≠ 0) (hRS : Disjoint R S) (hSZ : S ⊆ Z) (θ : ℝ≥0∞) :
    fixedTruthReplacement P R Z θ (R ×ˢ S) = θ * P S := by
  have hd : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  have hempty : (fun x : X => (x, x)) ⁻¹' (R ×ˢ S) = ∅ := by
    ext x
    simp only [mem_preimage, mem_prod, mem_empty_iff_false, iff_false]
    exact fun h => Set.disjoint_left.mp hRS h.1 h.2
  rw [fixedTruthReplacement, Measure.add_apply,
    Measure.map_apply hd (hR.prod hS), hempty, measure_empty, zero_add,
    Measure.smul_apply, smul_eq_mul, Measure.prod_prod,
    Measure.restrict_apply_self, Measure.restrict_apply hS, inter_eq_left.mpr hSZ,
    ← mul_assoc, ENNReal.div_mul_cancel hPR (measure_ne_top P R)]

/-- Outside the replacement rectangle the original and modified row agree. -/
theorem fixed_truth_replacement_rows (P : Measure X) [IsFiniteMeasure P]
    {R Z : Set X} (hR : MeasurableSet R) (hZ : MeasurableSet Z)
    (hdiag : MeasurableSet {p : X × X | p.1 = p.2}) (θ : ℝ≥0∞) :
    ∀ᵐ p ∂fixedTruthReplacement P R Z θ, p.1 = p.2 ∨ (p.1 ∈ R ∧ p.2 ∈ Z) := by
  have hd : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  rw [fixedTruthReplacement, ae_add_measure_iff]
  constructor
  · exact (ae_map_iff hd.aemeasurable (hdiag.union (hR.prod hZ))).mpr
      (Filter.Eventually.of_forall fun _ => Or.inl rfl)
  · apply Measure.ae_smul_measure _ (θ / P R)
    have h : ∀ᵐ p ∂(P.restrict R).prod (P.restrict Z), p ∈ R ×ˢ Z := by
      apply (Measure.ae_prod_iff_ae_ae (hR.prod hZ)).mpr
      filter_upwards [ae_restrict_mem (μ := P) hR] with x hx
      exact (ae_restrict_mem (μ := P) hZ).mono fun _ hz => ⟨hx, hz⟩
    exact h.mono fun _ hp => Or.inr hp

/-- Taking the product of the one-row couplings performs the replacements
independently. Projection gives the two iid sample laws. -/
theorem fixed_truth_replacement_sample_marginals (P : Measure X) [IsProbabilityMeasure P]
    {R Z : Set X} (hR : MeasurableSet R) (hPR : P R ≠ 0) {θ : ℝ≥0∞}
    (hprob : fixedTruthReplacementProbability P R Z θ ≤ 1) (n : ℕ) :
    let Q := Measure.pi fun _ : Fin n => fixedTruthReplacement P R Z θ
    IsProbabilityMeasure Q ∧
      Q.map (fun row i => (row i).1) = (Measure.pi fun _ : Fin n => P) ∧
      Q.map (fun row i => (row i).2) =
        (Measure.pi fun _ : Fin n => fixedTruthModified P R Z θ) := by
  let Γ := fixedTruthReplacement P R Z θ
  let P' := fixedTruthModified P R Z θ
  obtain ⟨hfst, hsnd⟩ := fixed_truth_replacement_marginals P (Z := Z) hR hPR hprob
  change Γ.map Prod.fst = P at hfst
  change Γ.map Prod.snd = P' at hsnd
  letI : IsProbabilityMeasure Γ := ⟨by
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
      using congrArg (fun P : Measure X => P univ) hfst |>.trans (measure_univ (μ := P))⟩
  letI : IsProbabilityMeasure P' := hsnd ▸ isProbabilityMeasure_map measurable_snd.aemeasurable
  exact ⟨inferInstance,
    (measurePreserving_pi (fun _ : Fin n => Γ) (fun _ => P)
      (fun _ => ⟨measurable_fst, hfst⟩)).map_eq,
    (measurePreserving_pi (fun _ : Fin n => Γ) (fun _ => P')
      (fun _ => ⟨measurable_snd, hsnd⟩)).map_eq⟩

#print axioms fixed_truth_replacement_marginals
#print axioms fixed_truth_replacement_insertion
#print axioms fixed_truth_replacement_rows
#print axioms fixed_truth_replacement_sample_marginals

end GW.LEANFULLB
