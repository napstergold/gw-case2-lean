import GW.LEANFULLA.JointCompactDesign
import GW.LEANFULLA.JointCompactSample
import GW.LEANFULLB.MixedFibre

/-! The compact visit lower bound supplies the positive tail intensity
required by the mixed zero-diagonal argument. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLB

open LEANFULLA (OriginalSchedule stratum visitIntensity firstIntensity lastIntensity
  SmoothMixedDesign)
open LEANMIX (Cell)
open LEANFULLA (Sample quantileOccupied transformDesign sampleLaw compactRowOfSchedules)
open private sigmaMk_embedding from GW.LEANFULLA.Experiment
open private stratum_of_one_map stratum_of_one_map_other from GW.LEANFULLA.JointCompactDesign
open private tail_densities_add from GW.LEANFULLB.MixedFibre

/-- With two visits, the visit intensity is the sum of the two
tail intensities and the sum of the transformed pair marginals. -/
theorem fixed_truth_compact_schedule_visits {a b : ℝ} (ρ : Measure (OriginalSchedule a b 1))
    {ι : Measure (ℝ × ℝ)} (hpair : ρ.map (fun s => (s.val 0, s.val 1)) = ι)
    {H : ℝ → ℝ} (hm : Measurable H) :
    let η := ρ.map (Sigma.mk 1)
    visitIntensity η H = firstIntensity η H + lastIntensity η H ∧
    visitIntensity η H = (ι.map Prod.fst + ι.map Prod.snd).map H := by
  let η := ρ.map (Sigma.mk 1)
  have hstratum : stratum η 1 = ρ := stratum_of_one_map ρ
  have hzero {m : ℕ} (hm' : m ≠ 1) : stratum η m = 0 := stratum_of_one_map_other ρ hm'
  have hsingle (M : ℕ → Measure ℝ) (hM : ∀ m ≠ 1, M m = 0) : Measure.sum M = M 1 := by
    ext A hA
    rw [Measure.sum_apply _ hA, tsum_eq_single 1]
    intro m h
    simp [hM m h]
  have hv : visitIntensity η H =
      ρ.map (fun s => H (s.val 0)) + ρ.map (fun s => H (s.val 1)) := by
    rw [visitIntensity, hsingle _ (fun m h => by simp [hzero h]), hstratum, Fin.sum_univ_two]
  have hf : firstIntensity η H = ρ.map (fun s => H (s.val 0)) := by
    rw [firstIntensity, hsingle _ (fun m h => by simp [hzero h]), hstratum]
  have hl : lastIntensity η H = ρ.map (fun s => H (s.val 1)) := by
    rw [lastIntensity, hsingle _ (fun m h => by simp [hzero h]), hstratum]
    rfl
  have hvisit (i : Fin (1+1)) : Measurable (fun s : OriginalSchedule a b 1 => s.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  have hp := (hvisit 0).prodMk (hvisit 1)
  refine ⟨by rw [hv, hf, hl], ?_⟩
  rw [hv, Measure.map_add _ _ hm, ← hpair, Measure.map_map measurable_fst hp,
    Measure.map_map measurable_snd hp,
    Measure.map_map hm (measurable_fst.comp hp), Measure.map_map hm (measurable_snd.comp hp)]
  rfl

private theorem continuous_visit_density_lower {s : ℝ → ℝ}
    (hs : ContinuousOn s (Icc 0 1)) {c : ℝ} (hc : 0 < c)
    {m : ℝ → ℝ} (hm : ∀ x ∈ Icc (0 : ℝ) 1, c ≤ m x)
    (h : densityOn (Ioo 0 1) s = densityOn (Ioo 0 1) m)
    {y : ℝ} (hy : y ∈ Ioo 0 1) : c ≤ s y := by
  by_contra! hlt
  let d := (max (s y) 0 + c) / 2
  have hmax : max (s y) 0 < c := max_lt hlt hc
  have hd₀ : 0 < d := by dsimp [d]; linarith [le_max_right (s y) 0]
  have hd₁ : s y < d := by dsimp [d]; linarith [le_max_left (s y) 0]
  have hd₂ : d < c := by dsimp [d]; linarith
  have hI := Ioo_mem_nhds hy.1 hy.2
  have hcont := (hs y (Ioo_subset_Icc_self hy)).continuousAt
    (mem_of_superset hI Ioo_subset_Icc_self)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hI (hcont (Iio_mem_nhds hd₁)))
  let B := Metric.ball y r
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB' : B ⊆ Ioo 0 1 := fun x hx => (hsub hx).1
  have hAE := ae_restrict_mem (μ := (volume : Measure ℝ)) hB
  have hdiff : ENNReal.ofReal c * volume B ≤ ENNReal.ofReal d * volume B := by
    have hS := congrArg (fun ρ : Measure ℝ => ρ B) h
    simp only [densityOn, withDensity_apply _ hB, Measure.restrict_restrict hB,
      inter_eq_left.mpr hB'] at hS
    rw [← Measure.restrict_apply_univ, ← lintegral_const, ← lintegral_const]
    calc
      _ ≤ ∫⁻ x in B, ENNReal.ofReal (m x) :=
        lintegral_mono_ae (hAE.mono fun x hx =>
          ENNReal.ofReal_le_ofReal (hm x (Ioo_subset_Icc_self (hB' hx))))
      _ = ∫⁻ x in B, ENNReal.ofReal (s x) := hS.symm
      _ ≤ _ := lintegral_mono_ae (hAE.mono fun _ hx => ENNReal.ofReal_le_ofReal (hsub hx).2.le)
  have hvol : volume B = ENNReal.ofReal (2*r) := by
    rw [show B = Metric.ball y r from rfl, Real.ball_eq_Ioo, Real.volume_Ioo]
    congr 1
    ring
  rw [hvol, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hd₀.le] at hdiff
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  exact (not_le_of_gt hd₂) (le_of_mul_le_mul_right hreal (by positivity))

/-- The visit lower bound applies pointwise to the continuous sum of
the two tail densities at an interior target. -/
theorem fixed_truth_compact_schedule_tail_positive {a b : ℝ}
    (ρ : Measure (OriginalSchedule a b 1)) {ι : Measure (ℝ × ℝ)}
    (hpair : ρ.map (fun s => (s.val 0, s.val 1)) = ι)
    {H s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hm : Measurable H)
    (hd : SmoothMixedDesign (ρ.map (Sigma.mk 1)) H s₀ s₁ J)
    (hvisit : VisitsBoundedBelow ((ι.map Prod.fst + ι.map Prod.snd).map H))
    {y : ℝ} (hy : y ∈ Ioo 0 1) : 0 < s₀ y + s₁ y := by
  obtain ⟨hf, hv⟩ := fixed_truth_compact_schedule_visits ρ hpair hm
  obtain ⟨hc₀, hc₁, _, hn₀, hn₁, _, h₀, h₁, _, _⟩ := hd
  obtain ⟨m, ⟨c, hc, hlower⟩, hvisit⟩ := hvisit
  have hD : densityOn (Ioo 0 1) (s₀ + s₁) = densityOn (Ioo 0 1) m := by
    rw [tail_densities_add hc₀.continuousOn hn₀ hn₁]
    exact (congrArg₂ (· + ·) h₀ h₁).symm.trans (hf.symm.trans (hv.trans hvisit))
  exact hc.trans_le (continuous_visit_density_lower (hc₀.continuousOn.add hc₁.continuousOn)
    hc hlower hD hy)

/-- Apply the event clock to the occupied coordinates of one
two-visit observation. -/
def compactQuantileCell (H : ℝ → ℝ) (o : OriginalRecord) : Cell :=
  originalCell ((H o.1.1, H o.1.2), o.2)

private theorem measurable_compactQuantileCell {H : ℝ → ℝ} (hm : Measurable H) :
    Measurable (compactQuantileCell H) := by
  have h₀ := hm.comp (measurable_fst.comp
    (measurable_fst : Measurable (Prod.fst : OriginalRecord → ℝ × ℝ)))
  have h₁ := hm.comp (measurable_snd.comp
    (measurable_fst : Measurable (Prod.fst : OriginalRecord → ℝ × ℝ)))
  exact (measurable_inl.comp h₀).ite (measurableSet_eq_fun measurable_snd measurable_const)
    ((measurable_inr.comp (measurable_inl.comp (h₀.prodMk h₁))).ite
      (measurableSet_eq_fun measurable_snd measurable_const) (measurable_inr.comp (measurable_inr.comp h₁)))

private theorem compactQuantileCell_of_schedule {a b : ℝ} {H : ℝ → ℝ}
    (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (o : LEANFULLA.Observation a b) (ho : o.1 = 1) :
    compactQuantileCell H (LEANFULLA.compactObservationOfSchedule o) = quantileOccupied hH hI o := by
  rcases o with ⟨m,s,i⟩
  change m = 1 at ho
  subst m
  fin_cases i
  · rfl
  · change compactQuantileCell H
      (LEANFULLA.compactObservationOfSchedule ⟨1,s,(0 : Fin 1).castSucc.succ⟩) =
        LEANMIX.occupied (LEANFULLA.transformSchedule hH hI s) (0 : Fin 1).castSucc.succ
    rw [LEANMIX.occupied_middle]
    rfl
  · change compactQuantileCell H
      (LEANFULLA.compactObservationOfSchedule ⟨1,s,(Fin.last 1).succ⟩) =
        LEANMIX.occupied (LEANFULLA.transformSchedule hH hI s) (Fin.last 1).succ
    rw [LEANMIX.occupied_last]
    rfl

/-- The original pair sample reduces directly to the mixed marked law
on the transformed two-visit stratum. -/
theorem fixed_truth_compact_marked_samples {a b : ℝ} (ν : ProbabilityMeasure ℝ)
    (ι : ProbabilityMeasure (ℝ × ℝ)) (ρ : ProbabilityMeasure (OriginalSchedule a b 1))
    (hpair : ρ.toMeasure.map (fun s => (s.val 0, s.val 1)) = ι.toMeasure)
    (hH : StrictMonoOn (cdf (ν : Measure ℝ)) (Ioo a b))
    (hI : MapsTo (cdf (ν : Measure ℝ)) (Ioo a b) (Ioo 0 1)) (n : ℕ) :
    let η := ρ.toMeasure.map (Sigma.mk 1)
    (originalSamples ν ι n).map (fun (row : Rows OriginalRecord n) i =>
      compactQuantileCell (cdf (ν : Measure ℝ)) (row i)) = mixedSamples (transformDesign η hH hI) n := by
  let η := ρ.toMeasure.map (Sigma.mk 1)
  let H := cdf (ν : Measure ℝ)
  let reduce (row : Rows OriginalRecord n) (i : Fin n) := compactQuantileCell H (row i)
  have hm : Measurable reduce :=
    measurable_pi_lambda _ fun i => (measurable_compactQuantileCell (monotone_cdf _).measurable).comp
      (measurable_pi_apply i)
  have hmap : (sampleLaw η ν n).map compactRowOfSchedules = originalSamples ν ι n := by
    rw [LEANFULLA.compactSampleLaw_of_twoVisit, hpair]
    rfl
  letI : IsProbabilityMeasure η :=
    isProbabilityMeasure_map ((sigmaMk_embedding (X := OriginalSchedule a b) 1).measurable).aemeasurable
  change (originalSamples ν ι n).map reduce = _
  rw [← hmap, Measure.map_map hm LEANFULLA.measurable_compactRowOfSchedules]
  rw [Measure.map_congr (show reduce ∘ compactRowOfSchedules =ᵐ[sampleLaw η ν n]
      (fun (w : Sample a b n) i => quantileOccupied hH hI (w i)) by
    filter_upwards [LEANFULLA.ae_twoVisit_sample ρ ν n] with w hw
    funext i
    exact compactQuantileCell_of_schedule hH hI (w i) (hw i))]
  exact LEANFULLA.occupied_quantile_sample_law η ν n hH hI

/-- At a sample whose visits are interior, the original likelihood and
the reduced likelihood agree for every CDF evaluated through the clock. -/
theorem fixed_truth_compact_maximizers_transport {a b : ℝ} (ν : ProbabilityMeasure ℝ)
    (e : ℝ ≃o ℝ) (he : EqOn e (cdf (ν : Measure ℝ)) (Icc a b))
    (ha : e a = 0) (hb : e b = 1) {n : ℕ} (row : Rows OriginalRecord n)
    (hrow : ∀ i, (row i).1.1 ∈ Ioo a b ∧ (row i).1.2 ∈ Ioo a b) :
    ∀ F, F ∈ originalMaximizers row ↔ F ∈ mixedOriginalMaximizers a b ν
      (fun i => compactQuantileCell (cdf (ν : Measure ℝ)) (row i)) := by
  let H := cdf (ν : Measure ℝ)
  have hclock (u : ℝ) (hu : u ∈ Ioo a b) : inverseClock a b ν (H u) = u := by
    have ht : H u ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
    rw [inverseClock_eqOn ν e he ha hb ht, ← he (Ioo_subset_Icc_self hu),
      e.symm_apply_apply]
  have hlik (F : ℝ → ℝ) : LEANMIX.reducedLikelihood (originalCell ∘ row) F =
      LEANMIX.reducedLikelihood (fun i => compactQuantileCell H (row i)) (F ∘ inverseClock a b ν) := by
    apply Finset.prod_congr rfl
    intro i _
    simp only [Function.comp_apply, compactQuantileCell, originalCell]
    split_ifs <;> simp only [LEANMIX.cellMass, Function.comp_apply, hclock _ (hrow i).1,
      hclock _ (hrow i).2]
  intro F
  simp only [originalMaximizers, maximizingCDFs, mixedOriginalMaximizers, mem_setOf_eq, hlik]
  rfl

end GW.LEANFULLB
