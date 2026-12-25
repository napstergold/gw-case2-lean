import GW.LEANFULLA.ReflectionCells
import GW.LEANFULLA.HalvingBridge

/-! Reflection preserves the density and visit domination assumptions. -/

open Function MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open private sigmaMk_embedding from GW.LEANFULLA.Experiment

/-- The change of coordinates for an individual visit. -/
def reflectVisit (x : ℝ) : ℝ := 1 - x

/-- An ordered adjacent pair stays ordered after reversing the visits. -/
def reflectPair (p : ℝ × ℝ) : ℝ × ℝ := (reflectVisit p.2, reflectVisit p.1)

private theorem measurable_reflectVisit : Measurable reflectVisit :=
  measurable_const.sub measurable_id

private theorem measurePreserving_reflectVisit :
    MeasurePreserving reflectVisit volume volume :=
  Measure.measurePreserving_sub_left volume 1

private theorem measurePreserving_reflectPair :
    MeasurePreserving reflectPair volume volume := by
  have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  exact (Measure.measurePreserving_sub_left volume ((1 : ℝ), (1 : ℝ))).comp hswap

private theorem reflectVisit_involutive : Involutive reflectVisit := by
  intro x
  simp [reflectVisit]

private theorem reflectPair_involutive : Involutive reflectPair := by
  rintro ⟨x,y⟩
  exact Prod.ext (reflectVisit_involutive x) (reflectVisit_involutive y)

theorem first_last_reflectMixedDesign (μ : Design) :
    (lastMeasure μ).map reflectVisit = firstMeasure (reflectMixedDesign μ) ∧
    (firstMeasure μ).map reflectVisit = lastMeasure (reflectMixedDesign μ) := by
  constructor
  · unfold firstMeasure lastMeasure
    rw [Measure.map_sum measurable_reflectVisit.aemeasurable]
    congr 1
    funext m
    rw [reflectMixedDesign, Measure.map_map measurable_reflectVisit (measurable_visit (Fin.last m)),
      Measure.map_map (measurable_visit 0) (measurable_reflectMixedSchedule m)]
    simp [Function.comp_def, reflectMixedSchedule, reflectVisit]
  · unfold firstMeasure lastMeasure
    rw [Measure.map_sum measurable_reflectVisit.aemeasurable]
    congr 1
    funext m
    rw [reflectMixedDesign, Measure.map_map measurable_reflectVisit (measurable_visit 0),
      Measure.map_map (measurable_visit (Fin.last m)) (measurable_reflectMixedSchedule m)]
    simp [Function.comp_def, reflectMixedSchedule, reflectVisit]

theorem adjacentMeasure_reflectMixedDesign (μ : Design) :
    (adjacentMeasure μ).map reflectPair = adjacentMeasure (reflectMixedDesign μ) := by
  let R := measurePreserving_reflectPair.measurable
  unfold adjacentMeasure
  rw [Measure.map_sum R.aemeasurable]
  congr 1
  funext m
  rw [← Measure.mapₗ_apply_of_measurable R, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable R]
  let P (i : Fin m) (v : Schedule m) := (v.val i.castSucc, v.val i.succ)
  let N (i : Fin m) := (reflectMixedDesign μ m).map (P i)
  have hP (i : Fin m) : Measurable (P i) :=
    (measurable_visit i.castSucc).prodMk (measurable_visit i.succ)
  calc
    _ = ∑ i : Fin m, N i.rev := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [N, reflectMixedDesign]
      rw [Measure.map_map R (hP i), Measure.map_map (hP i.rev) (measurable_reflectMixedSchedule m)]
      congr 1
      funext v
      simp [P, Function.comp_def, reflectPair, reflectVisit, reflectMixedSchedule,
        Fin.rev_castSucc, Fin.rev_succ]
    _ = ∑ i : Fin m, N i := Equiv.sum_comp Fin.revPerm N

theorem truncVisitMeasure_reflectMixedDesign (μ : Design) (N : ℕ) :
    (truncVisitMeasure μ N).map reflectVisit = truncVisitMeasure (reflectMixedDesign μ) N := by
  unfold truncVisitMeasure
  unfold reflectVisit
  rw [visitMeasure_reflectMixedDesign]
  congr 1
  funext m
  by_cases hm : m+1 ≤ N <;> simp [hm, reflectMixedDesign]

private theorem mapsTo_reflectVisit_cc :
    MapsTo reflectVisit (Icc 0 1) (Icc 0 1) := by
  rintro x ⟨h₀,h₁⟩
  exact ⟨sub_nonneg.mpr h₁, sub_le_self _ h₀⟩

private theorem mapsTo_reflectPair_closed :
    MapsTo reflectPair (closedTriangle 0 1) (closedTriangle 0 1) := by
  rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
  exact ⟨mapsTo_reflectVisit_cc hy, mapsTo_reflectVisit_cc hx, sub_le_sub_left hxy 1⟩

private theorem aemeasurable_densityOn {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {U : Set X} {g : X → ℝ}
    (hU : MeasurableSet U) (hg : ContinuousOn g U) :
    AEMeasurable (ENNReal.ofReal ∘ g) (μ.restrict U) := by
  classical
  have hm : Measurable (U.piecewise g (fun _ => 0)) :=
    hg.measurable_piecewise continuousOn_const hU
  apply hm.ennreal_ofReal.aemeasurable.congr
  filter_upwards [ae_restrict_mem (μ := μ) hU] with x hx
  simp [piecewise_eq_of_mem U g _ hx, Function.comp_apply]

private theorem reflect_density {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {U : Set X} {R : X → X} {g : X → ℝ}
    (hU : MeasurableSet U) (hR : MeasurePreserving R μ μ) (hInv : Involutive R)
    (hpre : R ⁻¹' U = U) (hgR : ContinuousOn (g ∘ R) U) :
    ((μ.restrict U).withDensity (ENNReal.ofReal ∘ g)).map R =
      (μ.restrict U).withDensity (ENNReal.ofReal ∘ (g ∘ R)) := by
  have hvol : (μ.restrict U).map R = μ.restrict U := by
    nth_rw 1 [← hpre]
    rw [← Measure.restrict_map hR.measurable hU, hR.map_eq]
  ext E hE
  rw [Measure.map_apply hR.measurable hE, withDensity_apply _ (hR.measurable hE),
    withDensity_apply _ hE]
  have hmap : ((μ.restrict U).restrict (R ⁻¹' E)).map R = (μ.restrict U).restrict E := by
    rw [← Measure.restrict_map hR.measurable hE, hvol]
  have hm := (aemeasurable_densityOn (μ := μ) hU hgR).mono_ac
    (Measure.restrict_le_self (μ := μ.restrict U) (s := E)).absolutelyContinuous
  rw [← hmap] at hm ⊢
  rw [lintegral_map' hm hR.measurable.aemeasurable]
  apply lintegral_congr
  intro x
  simp [Function.comp_apply, hInv x]

theorem tailDensity_reflect {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    (tailDensity g).map reflectVisit = tailDensity (g ∘ reflectVisit) := by
  have hpre : reflectVisit ⁻¹' Ioo 0 1 = Ioo 0 1 := by
    ext x
    change 0 < 1-x ∧ 1-x < 1 ↔ 0 < x ∧ x < 1
    constructor <;> rintro ⟨h₀,h₁⟩ <;> exact ⟨by linarith, by linarith⟩
  exact reflect_density measurableSet_Ioo measurePreserving_reflectVisit reflectVisit_involutive hpre
    ((hg.comp (continuous_const.sub continuous_id).continuousOn mapsTo_reflectVisit_cc).mono Ioo_subset_Icc_self)

theorem adjacentDensity_reflect {J : ℝ × ℝ → ℝ} (hJ : ContinuousOn J (closedTriangle 0 1)) :
    (LEANG1.originalDesign 0 1 J).map reflectPair = LEANG1.originalDesign 0 1 (J ∘ reflectPair) := by
  let U := LEANG1.orderedTriangle (0:ℝ) 1
  have hU : MeasurableSet U := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hpre : reflectPair ⁻¹' U = U := by
    ext p
    change ((1-p.2 ∈ Ioo (0:ℝ) 1 ∧ 1-p.1 ∈ Ioo (0:ℝ) 1 ∧ 1-p.2 < 1-p.1) ↔
      p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧ p.1 < p.2)
    simp only [mem_Ioo]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith⟩
  have hc : Continuous reflectPair :=
    (continuous_const.sub continuous_snd).prodMk (continuous_const.sub continuous_fst)
  have hsub : U ⊆ closedTriangle 0 1 :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1,hp.2.2.le⟩
  exact reflect_density hU measurePreserving_reflectPair reflectPair_involutive hpre
    ((hJ.comp hc.continuousOn mapsTo_reflectPair_closed).mono hsub)

private def scheduleLaw (μ : Design) : Measure (ScheduleDraw 0 1) :=
  Measure.sum fun m => (μ m).map (Sigma.mk m)

private theorem stratum_scheduleLaw (μ : Design) (m : ℕ) :
    stratum (scheduleLaw μ) m = μ m := by
  have emb := sigmaMk_embedding (X := Schedule) m
  ext E hE
  rw [stratum, emb.comap_apply, scheduleLaw, Measure.sum_apply _ (emb.measurableSet_image.mpr hE)]
  rw [tsum_eq_single m]
  · rw [Measure.map_apply emb.measurable (emb.measurableSet_image.mpr hE), preimage_image_eq _ emb.injective]
  · intro k hk
    have embK : MeasurableEmbedding (Sigma.mk k : Schedule k → ScheduleDraw 0 1) :=
      sigmaMk_embedding k
    rw [Measure.map_apply embK.measurable (emb.measurableSet_image.mpr hE)]
    have hemp : (Sigma.mk k : Schedule k → ScheduleDraw 0 1) ⁻¹' (Sigma.mk m '' E) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      rintro x ⟨y,_,hy⟩
      exact hk (congrArg Sigma.fst hy).symm
    rw [hemp, measure_empty]

/-- The reflected probability-scale schedule law uses the same strata. -/
def reflectedScheduleLaw (μ : Design) : Measure (ScheduleDraw 0 1) :=
  scheduleLaw (reflectMixedDesign μ)

theorem reflectedScheduleLaw_probability {μ : Design} (hμ : (∑' m, μ m univ) = 1) :
    IsProbabilityMeasure (reflectedScheduleLaw μ) := by
  constructor
  rw [reflectedScheduleLaw, scheduleLaw, Measure.sum_apply _ MeasurableSet.univ, ← hμ]
  apply tsum_congr
  intro m
  rw [Measure.map_apply (sigmaMk_embedding m).measurable MeasurableSet.univ,
    preimage_univ, reflectMixedDesign,
    Measure.map_apply (measurable_reflectMixedSchedule m) MeasurableSet.univ, preimage_univ]

theorem transform_reflectedScheduleLaw (μ : Design) :
    transformDesign (H := id) (reflectedScheduleLaw μ) (strictMono_id.strictMonoOn (Ioo 0 1)) (fun _ hx => hx) =
      reflectMixedDesign μ := by
  funext m
  have h : transformSchedule (m := m) (H := id) (strictMono_id.strictMonoOn (Ioo 0 1)) (fun _ hx => hx) =
      id := by
    funext s
    apply Subtype.ext
    rfl
  rw [transformDesign, reflectedScheduleLaw, stratum_scheduleLaw, h, Measure.map_id]

/-- Smoothness and either visit domination condition survive reversal.
The reflected design is expressed as a schedule experiment with the identity clock. -/
theorem smoothMixedDesign_reflected {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) :
    SmoothMixedDesign (reflectedScheduleLaw μ) id (s₁ ∘ reflectVisit) (s₀ ∘ reflectVisit)
      (J ∘ reflectPair) := by
  obtain ⟨hf',hl',ha',hv',hN'⟩ := intensities_transform (reflectedScheduleLaw μ)
    measurable_id (strictMono_id.strictMonoOn (Ioo 0 1)) (fun _ hx => hx)
  rw [transform_reflectedScheduleLaw] at hf' hl' ha' hv' hN'
  obtain ⟨hfR,hlR⟩ := first_last_reflectMixedDesign μ
  rcases hμ with ⟨_,hc₀,hc₁,hn₀,hn₁,hcJ,hnJ,hf,hl,hJ,hdom⟩
  have hR {n : ℕ∞} : ContDiff ℝ n reflectVisit :=
    contDiff_const.sub contDiff_id
  have hP : ContDiff ℝ 2 reflectPair :=
    (contDiff_const.sub contDiff_snd).prodMk (contDiff_const.sub contDiff_fst)
  refine ⟨hc₁.comp hR.contDiffOn mapsTo_reflectVisit_cc, hc₀.comp hR.contDiffOn mapsTo_reflectVisit_cc,
    hcJ.comp hP.contDiffOn mapsTo_reflectPair_closed,
    fun x hx => hn₁ _ (mapsTo_reflectVisit_cc hx), fun x hx => hn₀ _ (mapsTo_reflectVisit_cc hx),
    fun p hp => hnJ _ (mapsTo_reflectPair_closed hp), ?_, ?_, ?_, ?_⟩
  · rw [← hf', ← hfR, hl]
    exact tailDensity_reflect hc₁.continuousOn
  · rw [← hl', ← hlR, hf]
    exact tailDensity_reflect hc₀.continuousOn
  · rw [← ha', ← adjacentMeasure_reflectMixedDesign, hJ]
    exact adjacentDensity_reflect hcJ.continuousOn
  · rw [← hv', ← visitMeasure_reflectMixedDesign]
    rcases hdom with ⟨C,N,hC⟩ | ⟨C,hC⟩
    · left
      refine ⟨C,N,?_⟩
      have heq : truncVisitMeasure μ N = LEANFULLB.truncatedVisits μ N := by
        unfold truncVisitMeasure visitMeasure LEANFULLB.truncatedVisits
        congr 1
        funext m
        split <;> simp [*]
      rw [← hN', ← truncVisitMeasure_reflectMixedDesign, heq, ← Measure.map_smul]
      exact Measure.map_mono hC measurable_reflectVisit
    · right
      refine ⟨C,?_⟩
      rw [show (fun x => (s₁ ∘ reflectVisit) x + (s₀ ∘ reflectVisit) x) =
        (fun x => s₀ x + s₁ x) ∘ reflectVisit from funext fun x => add_comm _ _,
        ← tailDensity_reflect (hc₀.continuousOn.add hc₁.continuousOn), ← Measure.map_smul]
      exact Measure.map_mono hC measurable_reflectVisit

#print axioms first_last_reflectMixedDesign
#print axioms adjacentMeasure_reflectMixedDesign
#print axioms truncVisitMeasure_reflectMixedDesign
#print axioms tailDensity_reflect
#print axioms adjacentDensity_reflect
#print axioms reflectedScheduleLaw_probability
#print axioms transform_reflectedScheduleLaw
#print axioms smoothMixedDesign_reflected

end GW.LEANFULLA
