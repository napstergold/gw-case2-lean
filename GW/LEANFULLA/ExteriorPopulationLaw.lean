import GW.LEANFULLA.ExteriorRows
import GW.LEANFULLB.MarkedPartner
import GW.LEANQR.Population

/-! An integral over the lifted middle observations uses the actual
mixed adjacent-pair intensity. -/

open Function MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANBRK FG_GWC4
open private law_le_cellBase from GW.LEANFULLA.Rectangles
open private middle_integral_of_tagged_law from GW.LEANFULLB.MarkedPartner

/-- Any measurable middle-cell integrand can be integrated directly against
the mixed pair intensity times the true occupied gap. -/
theorem mixed_exterior_population_integral {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (upper : Bool)
    {S V : Set ℝ} (hS : MeasurableSet S) (hV : MeasurableSet V)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    (∫ o in eligible upper S V, f (visits upper o) ∂exteriorLaw μ) =
      ∫ p in (orient upper ⁻¹' (S ×ˢ V)) ∩ orderedTriangle 0 1,
        J p * (p.2-p.1) * f (orient upper p) := by
  let A := orient upper ⁻¹' (S ×ˢ V)
  let R : Set (Fin 3 × (ℝ × ℝ)) := {(1 : Fin 3)} ×ˢ A
  have horient : Measurable (orient upper) := by
    cases upper
    · exact measurable_id
    · exact measurable_swap
  have hA : MeasurableSet A := horient (hS.prod hV)
  have hR : MeasurableSet R := (measurableSet_singleton _).prod hA
  have hE := measurable_eligible upper hS hV
  have hlegal : ∀ᵐ c ∂cellLaw μ, c ∈ legalCells := ae_mono (law_le_cellBase μ) (ae_legalCells μ)
  calc
    _ = ∫ c, (eligible upper S V).indicator (f ∘ visits upper) (exteriorRow c) ∂cellLaw μ := by
      rw [← integral_indicator hE, exteriorLaw]
      exact integral_map measurable_exteriorRow.aemeasurable
        ((hf.comp (measurable_visits upper)).indicator hE).aestronglyMeasurable
    _ = ∫ c, R.indicator (fun p => f (orient upper p.2)) (taggedCell c) ∂cellLaw μ := by
      apply integral_congr_ae
      filter_upwards [hlegal] with c hc
      let o := exteriorRow c
      have he : o ∈ eligible upper S V ↔ taggedCell c ∈ R := by
        have heq : o ∈ eligible upper S V ↔ LEANJ4A.tagged o ∈ R := Iff.rfl
        exact heq.trans (by simpa only [o, reduce_exteriorRow hc] using middle_rectangle_iff A o)
      by_cases ho : o ∈ eligible upper S V
      · rw [indicator_of_mem ho, indicator_of_mem (he.mp ho)]
        have hpair : (taggedCell c).2 = visitPair o.1 := by
          rw [← show reduce o = c from reduce_exteriorRow hc]
          obtain ⟨q,j⟩ := o
          have hj : j = 1 := ho.1
          subst j
          rw [reduce, show occupied q (1 : Fin 3) = Sum.inr (Sum.inl (visitPair q))
            from occupied_middle q 0]
          rfl
        simp only [comp_apply, visits, hpair]
      · rw [indicator_of_not_mem ho, indicator_of_not_mem (mt he.mpr ho)]
    _ = ∫ p in R, f (orient upper p.2) ∂(cellLaw μ).map taggedCell := by
      rw [← integral_indicator hR]
      exact (integral_map measurable_taggedCell.aemeasurable
        (((hf.comp horient).comp measurable_snd).indicator hR).aestronglyMeasurable).symm
    _ = _ := by
      simpa only [Nat.cast_one, one_smul, one_mul] using
        middle_integral_of_tagged_law hμ 1 hA (hf.comp horient)

/-- In the compact two-visit experiment, restricting to the middle mark
and projecting to the pair gives the same gap weighting of its pair measure. -/
theorem compact_middle_pair_law (ν : Measure (Schedule 1)) {j : ℝ × ℝ → ℝ}
    (hj : Measurable j) (hν : ν.map visitPair = originalDesign 0 1 j) :
    let mid : Set LEANG1.Observation := {o | o.2 = 1}
    ((observationLaw ν id).restrict mid).map (visitPair ∘ Prod.fst) =
      (volume.restrict (orderedTriangle 0 1)).withDensity
        (fun p => ENNReal.ofReal (j p) * ENNReal.ofReal (p.2-p.1)) := by
  classical
  intro mid
  let v : LEANG1.Observation → ℝ × ℝ := visitPair ∘ Prod.fst
  have hv : Measurable v := visitPair_embedding.measurable.comp measurable_fst
  ext A hA
  rw [Measure.map_apply hv hA, Measure.restrict_apply (hv hA), withDensity_apply _ hA]
  have hEq : MeasurableSet mid := measurableSet_eq_fun measurable_snd measurable_const
  have hE : MeasurableSet (v ⁻¹' A ∩ mid) := (hv hA).inter hEq
  rw [← lintegral_indicator_one hE, ← lintegral_indicator hA]
  have hcut (o : LEANG1.Observation) :
      (v ⁻¹' A ∩ mid).indicator (fun _ => (1 : ℝ≥0∞)) o =
        if o.2 = 1 then A.indicator (fun _ => (1 : ℝ≥0∞)) (visitPair o.1) else 0 := by
    by_cases ho : o.2 = 1 <;> by_cases hp : visitPair o.1 ∈ A <;>
      simp [indicator_apply, mid, v, ho, hp]
  change (∫⁻ o, (v ⁻¹' A ∩ mid).indicator (fun _ => (1 : ℝ≥0∞)) o ∂observationLaw ν id) = _
  simp_rw [hcut]
  rw [LEANM1.middle_lintegral ν hj hν (measurable_const.indicator hA)]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ A <;> simp [indicator_apply, hp]

/-- A middle-band integral under the compact and mixed laws agrees
whenever the actual adjacent intensity is a rescaling of the compact
pair density. The tails need no matching law. -/
theorem rescale_exterior_middle_integral {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (ν : Measure (Schedule 1))
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hν : ν.map visitPair = originalDesign 0 1 j)
    (hj₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ j p) {scale : ℝ}
    (hscale : ∀ p ∈ orderedTriangle 0 1, J p = scale * j p)
    (upper : Bool) {S V : Set ℝ} (hS : MeasurableSet S) (hV : MeasurableSet V)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    (∫ o in eligible upper S V, f (visits upper o) ∂exteriorLaw μ) =
      scale * ∫ o in eligible upper S V, f (visits upper o) ∂observationLaw ν id := by
  let A := orient upper ⁻¹' (S ×ˢ V)
  let T := orderedTriangle (0:ℝ) 1
  let mid : Set LEANG1.Observation := {o | o.2 = 1}
  let v : LEANG1.Observation → ℝ × ℝ := visitPair ∘ Prod.fst
  have hv : Measurable v := visitPair_embedding.measurable.comp measurable_fst
  have horient : Measurable (orient upper) := by
    cases upper
    · exact measurable_id
    · exact measurable_swap
  have hA : MeasurableSet A := horient (hS.prod hV)
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  let g := fun p : ℝ × ℝ => ENNReal.ofReal (j p) * ENNReal.ofReal (p.2-p.1)
  have hg : Measurable g := hj.ennreal_ofReal.mul (measurable_snd.sub measurable_fst).ennreal_ofReal
  have hgap : ∀ᵐ p ∂(volume.restrict T).restrict A, g p < ⊤ :=
    ae_of_all _ fun p => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have he : eligible upper S V = v ⁻¹' A ∩ mid := by
    ext o
    exact and_comm
  rw [mixed_exterior_population_integral hμ upper hS hV hf, he,
    ← Measure.restrict_restrict (hv hA)]
  change (∫ p in A ∩ T, J p * (p.2-p.1) * f (orient upper p)) =
    scale * ∫ o in v ⁻¹' A, (f ∘ orient upper) (v o) ∂(observationLaw ν id).restrict mid
  rw [← setIntegral_map hA (hf.comp horient).aestronglyMeasurable hv.aemeasurable,
    compact_middle_pair_law ν hj hν,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hg.aemeasurable hgap _ hA,
    Measure.restrict_restrict hA, ← integral_const_mul]
  apply setIntegral_congr_fun (hA.inter hT)
  intro p hp
  simp only [g, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hj₀ p hp.2),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.2.2.le), smul_eq_mul, comp_apply, hscale p hp.2]
  ring

#print axioms mixed_exterior_population_integral
#print axioms compact_middle_pair_law
#print axioms rescale_exterior_middle_integral

end GW.LEANFULLA
