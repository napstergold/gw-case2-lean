import GW.LEANFULLB.FixedTruthTranslationDrift
import GW.LEANFULLB.FixedTruthTranslationMeasure

/-! The one-row Hellinger comparison for S15.4. -/

open Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace GW.LEANFULLB

open LEANMIX (Cell Design cellBase cellMass)
open LEANG1 (orderedTriangle)

private noncomputable abbrev leftCarrier : Measure ℝ := volume.restrict (Ioo 0 1)
private noncomputable abbrev middleCarrier : Measure (ℝ × ℝ) := volume.restrict (orderedTriangle 0 1)

private theorem middleCarrier_measurable : MeasurableSet (orderedTriangle (0 : ℝ) 1) :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))

private theorem inlEmbedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (Sum.inl : α → α ⊕ β) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩

private theorem inrEmbedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (Sum.inr : β → α ⊕ β) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩

private abbrev middleMark (p : ℝ × ℝ) : Cell := Sum.inr (Sum.inl p)
private abbrev lastMark (x : ℝ) : Cell := Sum.inr (Sum.inr x)

private theorem middleEmbedding : MeasurableEmbedding middleMark := inrEmbedding.comp inlEmbedding
private theorem lastEmbedding : MeasurableEmbedding lastMark := inrEmbedding.comp inrEmbedding

/-- Lebesgue measure on the two tail intervals and the middle triangle,
with the marks kept distinct. -/
noncomputable def fixedTruthMarkedVolume : Measure Cell :=
  leftCarrier.map Sum.inl + middleCarrier.map middleMark + leftCarrier.map lastMark

theorem fixed_truth_marked_volume_le : fixedTruthMarkedVolume univ ≤ 3 := by
  have hI : (volume : Measure ℝ) (Ioo 0 1) = 1 := by rw [Real.volume_Ioo]; norm_num
  have hT : (volume : Measure (ℝ × ℝ)) (orderedTriangle 0 1) ≤ 1 := by
    have hsub : orderedTriangle (0 : ℝ) 1 ⊆ Ioo 0 1 ×ˢ Ioo 0 1 :=
      fun _ hp => ⟨hp.1, hp.2.1⟩
    refine (measure_mono hsub).trans_eq ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, hI, one_mul]
  simp only [fixedTruthMarkedVolume, Measure.add_apply, Measure.map_apply measurable_inl
      MeasurableSet.univ, Measure.map_apply middleEmbedding.measurable MeasurableSet.univ,
    Measure.map_apply lastEmbedding.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, hI]
  exact (add_le_add_right (add_le_add_left hT 1) 1).trans (by norm_num)

private theorem withDensity_map_embedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) {f : α → β} (hf : MeasurableEmbedding f) (w : β → ℝ≥0∞) :
    (ρ.map f).withDensity w = (ρ.withDensity (w ∘ f)).map f := by
  ext S hS
  rw [withDensity_apply _ hS, hf.map_apply, withDensity_apply _ (hf.measurable hS),
    hf.restrict_map, hf.lintegral_map]
  rfl

private abbrev markedWeight (a : ℝ → ℝ) (b : ℝ × ℝ → ℝ) (c : ℝ → ℝ) : Cell → ℝ :=
  Sum.elim a (Sum.elim b c)

private theorem markedWeight_density (a : ℝ → ℝ) (b : ℝ × ℝ → ℝ) (c : ℝ → ℝ) :
    fixedTruthMarkedVolume.withDensity (ENNReal.ofReal ∘ markedWeight a b c) =
      (densityOn (Ioo 0 1) a).map Sum.inl +
        (middleCarrier.withDensity (ENNReal.ofReal ∘ b)).map middleMark +
        (densityOn (Ioo 0 1) c).map lastMark := by
  rw [fixedTruthMarkedVolume, withDensity_add_measure, withDensity_add_measure,
    withDensity_map_embedding _ inlEmbedding, withDensity_map_embedding _ middleEmbedding,
    withDensity_map_embedding _ lastEmbedding]
  rfl

private theorem markedWeight_aemeasurable {a : ℝ → ℝ} {b : ℝ × ℝ → ℝ} {c : ℝ → ℝ}
    (ha : ContinuousOn a (Ioo 0 1)) (hb : ContinuousOn b (orderedTriangle 0 1))
    (hc : ContinuousOn c (Ioo 0 1)) :
    AEMeasurable (markedWeight a b c) fixedTruthMarkedVolume := by
  unfold fixedTruthMarkedVolume
  refine (AEMeasurable.add_measure (AEMeasurable.add_measure ?_ ?_) ?_)
  · exact inlEmbedding.aemeasurable_map_iff.mpr (ha.aemeasurable measurableSet_Ioo)
  · exact middleEmbedding.aemeasurable_map_iff.mpr (hb.aemeasurable middleCarrier_measurable)
  · exact lastEmbedding.aemeasurable_map_iff.mpr (hc.aemeasurable measurableSet_Ioo)

private theorem ae_markedVolume {P : Cell → Prop}
    (ha : ∀ x ∈ Ioo 0 1, P (Sum.inl x)) (hb : ∀ p ∈ orderedTriangle 0 1, P (middleMark p))
    (hc : ∀ x ∈ Ioo 0 1, P (lastMark x)) : ∀ᵐ c ∂fixedTruthMarkedVolume, P c := by
  rw [fixedTruthMarkedVolume, ae_add_measure_iff, ae_add_measure_iff]
  refine ⟨⟨inlEmbedding.ae_map_iff.mpr ?_, middleEmbedding.ae_map_iff.mpr ?_⟩,
    lastEmbedding.ae_map_iff.mpr ?_⟩
  · exact (ae_restrict_mem measurableSet_Ioo).mono ha
  · exact (ae_restrict_mem middleCarrier_measurable).mono hb
  · exact (ae_restrict_mem measurableSet_Ioo).mono hc

/-- The squared Hellinger integral of the original and pulled-back
occupied-row laws is bounded by a constant times the squared displacement. -/
theorem fixed_truth_translation_one_row_hellinger {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y) :
    ∃ r > 0, ∃ ε > 0, ∃ K > 0, ∀ σ : ℝ, |σ| ≤ ε →
      ∃ ψ : ℝ ≃o ℝ, ψ 0 = 0 ∧ ψ 1 = 1 ∧ (∀ x, dist x y ≤ r → ψ x = x + σ) ∧
      ∃ p q : Cell → ℝ, AEMeasurable p fixedTruthMarkedVolume ∧
        AEMeasurable q fixedTruthMarkedVolume ∧
        (∀ᵐ c ∂fixedTruthMarkedVolume, 0 ≤ p c ∧ 0 ≤ q c) ∧
        (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c)) =
          fixedTruthMarkedVolume.withDensity (ENNReal.ofReal ∘ p) ∧
        ((cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))).map
          (mapOccupiedCoords ψ.symm) = fixedTruthMarkedVolume.withDensity (ENNReal.ofReal ∘ q) ∧
        (∫⁻ c, ENNReal.ofReal ((√(p c) - √(q c))^2) ∂fixedTruthMarkedVolume) ≤
          ENNReal.ofReal (K * σ^2) := by
  obtain ⟨r, hr, ε, hε, C, hC, hcomp⟩ := fixed_truth_translation_marked_drifts hμ hy h₀ h₁
  refine ⟨r, hr, ε, hε, 3 * C^2, by positivity, fun σ hσ => ?_⟩
  obtain ⟨ψ, hsmooth, hzero, hone, hshift, hderiv, ha, hc, hb⟩ := hcomp σ hσ
  let p := markedWeight (fun x => s₀ x * x) (fun x => J x * (x.2 - x.1))
    (fun x => s₁ x * (1 - x))
  let q := markedWeight (fun x => s₀ (ψ x) * (ψ x * deriv ψ x))
    (fun x => J (ψ x.1, ψ x.2) * ((ψ x.2 - ψ x.1) * (deriv ψ x.1 * deriv ψ x.2)))
    (fun x => s₁ (ψ x) * ((1 - ψ x) * deriv ψ x))
  have hψi {x : ℝ} (hx : x ∈ Icc 0 1) : ψ x ∈ Icc 0 1 :=
    ⟨hzero ▸ ψ.monotone hx.1, hone ▸ ψ.monotone hx.2⟩
  have hψm {x : ℝ × ℝ} (hx : x ∈ closedTriangle 0 1) :
      (ψ x.1, ψ x.2) ∈ closedTriangle 0 1 :=
    ⟨hψi hx.1, hψi hx.2.1, ψ.monotone hx.2.2⟩
  have hT {x : ℝ × ℝ} (hx : x ∈ orderedTriangle 0 1) : x ∈ closedTriangle 0 1 :=
    ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2.1, hx.2.2.le⟩
  refine ⟨ψ, hzero, hone, hshift, p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact markedWeight_aemeasurable
      ((hμ.2.1.continuousOn.mono Ioo_subset_Icc_self).mul continuousOn_id)
      ((hμ.2.2.2.2.2.1.continuousOn.mono (fun _ hx => hT hx)).mul
        ((continuous_snd.sub continuous_fst).continuousOn))
      ((hμ.2.2.1.continuousOn.mono Ioo_subset_Icc_self).mul
        (continuous_const.sub continuous_id).continuousOn)
  · have hψ := hsmooth.continuous
    have hD := (contDiff_infty.mp hsmooth 1).continuous_deriv (by norm_num)
    have hψpair := (hψ.comp continuous_fst).prodMk (hψ.comp continuous_snd)
    exact markedWeight_aemeasurable
      ((hμ.2.1.continuousOn.comp hψ.continuousOn (fun _ hx => hψi (Ioo_subset_Icc_self hx))).mul
        ((hψ.mul hD).continuousOn))
      ((hμ.2.2.2.2.2.1.continuousOn.comp hψpair.continuousOn
          (fun _ hx => hψm (hT hx))).mul
        (((hψ.comp continuous_snd).sub (hψ.comp continuous_fst)).mul
          ((hD.comp continuous_fst).mul (hD.comp continuous_snd))).continuousOn)
      ((hμ.2.2.1.continuousOn.comp hψ.continuousOn (fun _ hx => hψi (Ioo_subset_Icc_self hx))).mul
        (((continuous_const.sub hψ).mul hD).continuousOn))
  · apply ae_markedVolume
    · intro x hx
      have hi : x ∈ Icc 0 1 := Ioo_subset_Icc_self hx
      exact ⟨mul_nonneg (hμ.2.2.2.1 x hi) hi.1,
        mul_nonneg (hμ.2.2.2.1 _ (hψi hi)) (mul_nonneg (hψi hi).1 (hderiv x).le)⟩
    · intro x hx
      have hi := hT hx
      exact ⟨mul_nonneg (hμ.2.2.2.2.2.2.1 x hi) (sub_nonneg.mpr hi.2.2),
        mul_nonneg (hμ.2.2.2.2.2.2.1 _ (hψm hi))
          (mul_nonneg (sub_nonneg.mpr (hψm hi).2.2)
            (mul_nonneg (hderiv x.1).le (hderiv x.2).le))⟩
    · intro x hx
      have hi : x ∈ Icc 0 1 := Ioo_subset_Icc_self hx
      exact ⟨mul_nonneg (hμ.2.2.2.2.1 x hi) (sub_nonneg.mpr hi.2),
        mul_nonneg (hμ.2.2.2.2.1 _ (hψi hi))
          (mul_nonneg (sub_nonneg.mpr (hψi hi).2) (hderiv x).le)⟩
  · rw [mixed_marked_law hμ]
    exact (markedWeight_density _ _ _).symm
  · rw [fixed_truth_translation_marked_pullback hμ hzero hone
      ((contDiff_infty.mp hsmooth 1).differentiable (by norm_num)) (fun x => (hderiv x).le)]
    exact (markedWeight_density _ _ _).symm
  · have hroot : ∀ᵐ c ∂fixedTruthMarkedVolume, |√(q c) - √(p c)| ≤ C * |σ| :=
      ae_markedVolume (fun x hx => ha x (Ioo_subset_Icc_self hx))
        (fun x hx => hb x (hT hx)) (fun x hx => hc x (Ioo_subset_Icc_self hx))
    calc
      _ ≤ ∫⁻ _ : Cell, ENNReal.ofReal (C^2 * σ^2) ∂fixedTruthMarkedVolume := by
        apply lintegral_mono_ae
        filter_upwards [hroot] with c hc
        apply ENNReal.ofReal_le_ofReal
        rw [← sq_abs σ, ← mul_pow, ← sq_abs (√(p c) - √(q c)), abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      _ ≤ ENNReal.ofReal ((3 * C^2) * σ^2) := by
        rw [lintegral_const]
        calc
          _ ≤ ENNReal.ofReal (C^2 * σ^2) * 3 :=
            mul_le_mul_left' fixed_truth_marked_volume_le _
          _ = _ := by
            rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring

#print axioms fixed_truth_marked_volume_le
#print axioms fixed_truth_translation_one_row_hellinger

end GW.LEANFULLB
