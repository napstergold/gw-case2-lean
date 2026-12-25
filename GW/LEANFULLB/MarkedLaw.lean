import GW.LEANFULLB.Statement

/-! The three marked densities of the reduced mixed experiment. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)

private theorem measurable_middleTag :
    Measurable (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell)) :=
  measurable_inr.comp measurable_inl

private theorem measurable_lastTag : Measurable (fun x : ℝ => (Sum.inr (Sum.inr x) : Cell)) :=
  measurable_inr.comp measurable_inr

private theorem withDensity_map_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) {f : α → β} (hf : Measurable f) {w : β → ℝ≥0∞} (hw : Measurable w) :
    (ρ.map f).withDensity w = (ρ.withDensity (w ∘ f)).map f := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    Measure.restrict_map hf hs, lintegral_map hw hf]
  rfl

private theorem density_mul_on {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    {T : Set α} (hT : MeasurableSet T) {d w : α → ℝ}
    (hd : AEMeasurable d (ρ.restrict T)) (hw : Measurable w)
    (hpos : ∀ x ∈ T, 0 ≤ d x) :
    ((ρ.restrict T).withDensity (ENNReal.ofReal ∘ d)).withDensity (ENNReal.ofReal ∘ w) =
      (ρ.restrict T).withDensity (fun x => ENNReal.ofReal (d x * w x)) := by
  simp only [Function.comp_def]
  rw [← withDensity_mul₀ hd.ennreal_ofReal hw.aemeasurable.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := ρ) hT] with x hx
  exact (ENNReal.ofReal_mul (hpos x hx)).symm

/-- The marks have separate densities because the probability of each
occupied cell multiplies the density of that visit or adjacent pair. -/
theorem mixed_marked_law {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) :
    (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c)) =
      (densityOn (Ioo 0 1) (fun x => s₀ x * x)).map Sum.inl +
      ((volume.restrict (orderedTriangle 0 1)).withDensity
        (fun p : ℝ × ℝ => ENNReal.ofReal (J p * (p.2 - p.1)))).map
          (fun p => Sum.inr (Sum.inl p)) +
      (densityOn (Ioo 0 1) (fun x => s₁ x * (1-x))).map (fun x => Sum.inr (Sum.inr x)) := by
  obtain ⟨_, h₀, h₁, h₀p, h₁p, hJ, hJp, hfirst, hlast, hmiddle, _⟩ := hμ
  have hT : MeasurableSet (orderedTriangle (0 : ℝ) 1) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hsub : orderedTriangle (0 : ℝ) 1 ⊆ closedTriangle 0 1 :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  have hw := (measurable_cellMass measurable_id).ennreal_ofReal
  rw [cellBase_split, withDensity_add_measure, withDensity_add_measure,
    withDensity_map_comp _ measurable_inl hw,
    withDensity_map_comp _ measurable_middleTag hw,
    withDensity_map_comp _ measurable_lastTag hw,
    hfirst, hmiddle, hlast]
  change ((densityOn (Ioo 0 1) s₀).withDensity (ENNReal.ofReal ∘ id)).map Sum.inl +
    ((originalDesign 0 1 J).withDensity (ENNReal.ofReal ∘ (fun p => p.2-p.1))).map
      (fun p => Sum.inr (Sum.inl p)) +
    ((densityOn (Ioo 0 1) s₁).withDensity (ENNReal.ofReal ∘ (fun x => 1-x))).map
      (fun x => Sum.inr (Sum.inr x)) = _
  unfold densityOn originalDesign
  rw [density_mul_on _ measurableSet_Ioo ((h₀.continuousOn.mono Ioo_subset_Icc_self).aemeasurable
      measurableSet_Ioo) measurable_id (fun x hx => h₀p x (Ioo_subset_Icc_self hx)),
    density_mul_on _ hT ((hJ.continuousOn.mono hsub).aemeasurable hT)
      (measurable_snd.sub measurable_fst) (fun p hp => hJp p (hsub hp)),
    density_mul_on _ measurableSet_Ioo (w := fun x => 1-x)
      ((h₁.continuousOn.mono Ioo_subset_Icc_self).aemeasurable
      measurableSet_Ioo) (measurable_const.sub measurable_id)
      (fun x hx => h₁p x (Ioo_subset_Icc_self hx))]
  rfl

/-- A score supported on the middle mark can be integrated against the
pair density directly, with the observed gap already included. -/
theorem mixed_middle_lintegral {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ c, Sum.elim (fun _ => 0) (Sum.elim f (fun _ => 0)) c
      ∂(cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))) =
      ∫⁻ p, f p ∂(volume.restrict (orderedTriangle 0 1)).withDensity
        (fun p : ℝ × ℝ => ENNReal.ofReal (J p * (p.2 - p.1))) := by
  let g : Cell → ℝ≥0∞ := Sum.elim (fun _ => 0) (Sum.elim f (fun _ => 0))
  have hg : Measurable g := measurable_const.sumElim (hf.sumElim measurable_const)
  change (∫⁻ c, g c ∂(cellBase μ).withDensity _) = _
  rw [mixed_marked_law hμ, lintegral_add_measure, lintegral_add_measure,
    lintegral_map hg measurable_inl, lintegral_map hg measurable_middleTag,
    lintegral_map hg measurable_lastTag]
  simp [g]

#print axioms mixed_marked_law
#print axioms mixed_middle_lintegral

end GW.LEANFULLB
