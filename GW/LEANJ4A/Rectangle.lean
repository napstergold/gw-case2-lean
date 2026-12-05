import GW.LEANH1.Geometry
import GW.LEANJ4A.Fitting

/-! The strip-mass assumptions in the rectangle bound hold on compact rows. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology

namespace GW.LEANJ4A

open LEANG1 LEANH1 LEANINT2 LEANMIX

/-- Any marked strip has measure bounded by the design-density cap times
its width, including the null-width case. -/
theorem compact_marked_strip (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    (i : Fin 3) {a b : ℝ} (hab : a ≤ b) :
    let P := observationLaw μ id
    P.real (marked i (Icc a b ×ˢ (univ : Set ℝ))) ≤ M * (b-a) ∧
      P.real (marked i ((univ : Set ℝ) ×ˢ Icc a b)) ≤ M * (b-a) := by
  let T := orderedTriangle 0 1
  have hT : MeasurableSet T :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  let q (p : ℝ × ℝ) := if i = 0 then p.1 else if i = 1 then p.2 - p.1 else 1 - p.2
  have hq (p : ℝ × ℝ) (hp : p ∈ T) : ENNReal.ofReal (q p) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    dsimp [q]
    split_ifs <;> linarith [hp.1.1, hp.1.2, hp.2.1.1, hp.2.1.2]
  have hbound {A R : Set (ℝ × ℝ)} (hA : MeasurableSet A)
      (hsub : A ∩ T ⊆ R) (hvol : volume R = ENNReal.ofReal (b-a)) :
      (observationLaw μ id).real (marked i A) ≤ M * (b-a) := by
    have hle : observationLaw μ id (marked i A) ≤ ENNReal.ofReal (M * (b-a)) := by
      rw [compact_marked_probability μ hj hμ i hA, ENNReal.ofReal_mul hM₀]
      change (∫⁻ p in A ∩ T, ENNReal.ofReal (j p) * ENNReal.ofReal (q p)) ≤ _
      calc
        _ ≤ ∫⁻ _ in A ∩ T, ENNReal.ofReal M := by
          refine lintegral_mono_ae ((ae_restrict_mem (hA.inter hT)).mono ?_)
          intro p hp
          exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (hM p hp.2)) (hq p hp.2)).trans_eq (mul_one _)
        _ ≤ ∫⁻ _ in R, ENNReal.ofReal M :=
          lintegral_mono' (Measure.restrict_mono_set _ hsub) le_rfl
        _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, hvol]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hM₀ (sub_nonneg.mpr hab)))
  constructor
  · apply hbound (measurableSet_Icc.prod MeasurableSet.univ)
      (R := Icc a b ×ˢ Icc (0 : ℝ) 1)
      (fun _ hp => ⟨hp.1.1, Ioo_subset_Icc_self hp.2.2.1⟩)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    simp
  · apply hbound (MeasurableSet.univ.prod measurableSet_Icc)
      (R := Icc (0 : ℝ) 1 ×ˢ Icc a b)
      (fun _ hp => ⟨Ioo_subset_Icc_self hp.2.1, hp.1.2⟩)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    simp

/-- Coordinates and marks in the order used by the rectangle theorem. -/
def tagged (o : Observation) : Fin 3 × (ℝ × ℝ) := (o.2, visitPair o.1)

theorem compact_rectangle_exception (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {n : ℕ} (hn : 0 < n) (hlarge : 8 * M ≤ (n : ℝ) ^ 3) :
    let P := (observationLaw μ id).map tagged
    let u := 20 * Real.log ((n : ℝ) + 1)
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (12 / ((n : ℝ) + 1) ^ 4))
      (fun w => ∀ R : LEANEMP2.TaggedRectangle 3,
        |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (tagged (w i))) - n * P.real R.event| ≤
          2 * Real.sqrt (n * P.real R.event * u) + 5 * u) := by
  intro P u
  have ht : Measurable tagged := measurable_snd.prodMk (visitPair_embedding.measurable.comp measurable_fst)
  letI := observationLaw_probability μ validCDF_id
  letI := sampleLaw_probability μ validCDF_id n
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_map ht.aemeasurable
  have hiid := sample_iid μ n
  have hreal (i : Fin 3) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
      P.real ({i} ×ˢ A) = (observationLaw μ id).real (marked i A) := by
    unfold Measure.real
    rw [Measure.map_apply ht ((measurableSet_singleton _).prod hA)]
    rfl
  have he := LEANG3.rectangle_exception (P := P)
    (sample := fun (i : Fin n) (w : Sample n) => tagged (w i))
    (fun _ => ht.comp (measurable_pi_apply _))
    (hiid.1.comp (fun _ => tagged) (fun _ => ht))
    (fun i => by
      change Measure.map (tagged ∘ fun w : Sample n => w i) (sampleLaw μ id n) = P
      rw [← Measure.map_map ht (measurable_pi_apply i), hiid.2 i])
    hn M hM₀ hlarge
    (fun i _ _ hab => (hreal i (measurableSet_Icc.prod MeasurableSet.univ)).trans_le
      (compact_marked_strip μ hj hμ hM₀ hM i hab).1)
    (fun i _ _ hab => (hreal i (MeasurableSet.univ.prod measurableSet_Icc)).trans_le
      (compact_marked_strip μ hj hμ hM₀ hM i hab).2)
  norm_num only [Nat.cast_ofNat, show (4 : ℝ) * 3 = 12 by norm_num] at he
  exact he

#print axioms compact_marked_strip
#print axioms compact_rectangle_exception

end GW.LEANJ4A
