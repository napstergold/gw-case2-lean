import GW.LEANFULLB.Interpolation
import GW.LEANWHIT.Extension
import GW.LEANINT10.Density
import GW.LEANINT10.Selection

/-! Draft integration of the compact two-visit upper half of Theorem 5.
Full elaboration awaits the dependency replay described in STATUS.md. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG1 (Observation Sample orderedTriangle originalDesign compactScheduleLaw
  sampleLaw visitPair visitPair_embedding fits)
open LEANINT10 (originalRow originalFits originalSampleLaw originalFits_transport
  originalSampleLaw_transport measurable_originalRow)
open LEANMIX (Schedule)
open LEANG3 (Except)

noncomputable section

private def padding : Observation :=
  (⟨fun i => ((i.val : ℝ) + 1) / 3, ⟨by
      intro i j hij
      have h : (i.val : ℝ) < j.val := by exact_mod_cast hij
      linarith, by intro i; fin_cases i <;> norm_num⟩⟩, 0)

private theorem originalCell_endpoints {a b : ℝ} (o : OriginalRecord)
    (ho : o.1 ∈ orderedTriangle a b) :
    (cellEndpoints (originalCell o) : Set ℝ) ⊆ Ioo a b := by
  classical
  unfold originalCell
  split_ifs
  · simpa [cellEndpoints] using ho.1
  · intro t ht
    simp only [cellEndpoints, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact ho.1
    · exact ho.2.1
  · simpa [cellEndpoints] using ho.2.1

private theorem originalMaximizers_mem_originalFits {a b : ℝ} (hab : a < b)
    {n : ℕ} {row : Rows OriginalRecord n}
    (hrow : ∀ i, (row i).1 ∈ orderedTriangle a b) {F : ℝ → ℝ}
    (hF : F ∈ originalMaximizers row) : F ∈ originalFits a b row := by
  have hvalid : Monotone F ∧ MapsTo F (Ioo a b) (Icc 0 1) := by
    obtain ⟨ν, _, h⟩ := hF.1
    rw [h]
    exact ⟨monotone_cdf ν, fun t _ => ⟨cdf_nonneg ν t, cdf_le_one ν t⟩⟩
  have hend (i : Fin n) : (cellEndpoints ((originalCell ∘ row) i) : Set ℝ) ⊆ Ioo a b :=
    originalCell_endpoints _ (hrow i)
  have hmax := (maximizingCDFs_iff_monotone_competitors (originalCell ∘ row)
    hab hend hF.1).mp hF
  exact ⟨hvalid, fun G hG => hmax G hG.1 hG.2⟩

private theorem originalRow_interior {a b : ℝ} (e : ℝ ≃o ℝ)
    (ha : e a = 0) (hb : e b = 1) {n : ℕ} (s : Sample n) (i : Fin n) :
    (originalRow e s i).1 ∈ orderedTriangle a b := by
  have h₀ := (s i).1.property.2 0
  have h₁ := (s i).1.property.2 1
  have ht := (s i).1.property.1 (by decide : (0 : Fin 2) < 1)
  change (e.symm ((s i).1.val 0), e.symm ((s i).1.val 1)) ∈ orderedTriangle a b
  rw [← e.symm_apply_apply a, ← e.symm_apply_apply b, ha, hb]
  exact ⟨⟨e.symm.strictMono h₀.1, e.symm.strictMono h₀.2⟩,
    ⟨e.symm.strictMono h₁.1, e.symm.strictMono h₁.2⟩, e.symm.strictMono ht⟩

private theorem original_sample_bad_le (e : ℝ ≃o ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (μ : Measure (Schedule 1))
    [IsProbabilityMeasure μ] (ι : Measure (ℝ × ℝ))
    (hι : μ.map (Prod.map e.symm e.symm ∘ visitPair) = ι)
    (hinv : ∀ z ∈ Ioo (0 : ℝ) 1, cdf ν (e.symm z) = z)
    {n : ℕ} {A : Set (Sample n)} {B : Set (Rows OriginalRecord n)}
    (hA : MeasurableSet A) (hsub : originalRow e ⁻¹' B ⊆ A) :
    originalSamples ν ι n B ≤ sampleLaw μ id n A := by
  let decode : ℝ × ℝ → Schedule 1 := Function.extend visitPair id (fun _ => padding.1)
  have hdec : Measurable decode :=
    visitPair_embedding.measurable_extend measurable_id measurable_const
  let L (s : Rows OriginalRecord n) : Sample n :=
    fun i => (decode (Prod.map e e (s i).1), (s i).2)
  have hm : Measurable L := by
    have hpair : Measurable (Prod.map e e : ℝ × ℝ → ℝ × ℝ) :=
      (e.continuous.measurable.comp measurable_fst).prodMk
        (e.continuous.measurable.comp measurable_snd)
    exact measurable_pi_lambda _ fun i =>
      ((hdec.comp (hpair.comp measurable_fst)).prodMk measurable_snd).comp (measurable_pi_apply i)
  have hL : LeftInverse L (originalRow e) := by
    intro s
    funext i
    have hp : Prod.map e e (originalRow e s i).1 = visitPair (s i).1 := by
      ext <;> exact e.apply_symm_apply _
    change (decode (Prod.map e e (originalRow e s i).1), (s i).2) = s i
    rw [hp]
    change (Function.extend visitPair id (fun _ => padding.1) (visitPair (s i).1), _) = _
    simp only [visitPair_embedding.injective.extend_apply, id_eq]
  change originalSampleLaw ν ι n B ≤ _
  rw [← originalSampleLaw_transport ν μ ι e hι hinv n]
  have hR := measurable_originalRow (n := n) e
  have hfix : MeasurableSet {y : Rows OriginalRecord n | originalRow e (L y) = y} :=
    ((hR.comp hm).prodMk measurable_id) isClosed_diagonal.measurableSet
  exact outer_of_left_inverse _ hR hm hL hfix hA hsub

private theorem local_upper_of_compact {a b x : ℝ} (hx : x ∈ Ioo a b)
    (ν : ProbabilityMeasure ℝ) {f : ℝ → ℝ} (hf : EventDensity a b ν f)
    (ι : ProbabilityMeasure (ℝ × ℝ)) {k : ℝ × ℝ → ℝ} (hk : PairDensity a b ι k)
    (hdiag : 0 < k (x,x)) :
    ∃ d > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ n in atTop,
      originalSamples ν ι n {row | ∃ F ∈ originalMaximizers row, ∃ t ∈ Metric.ball x d,
        B * cubeRate n < |F t - cdf (ν : Measure ℝ) t|} ≤ ENNReal.ofReal ε := by
  have hab := hx.1.trans hx.2
  obtain ⟨f', hf', hfeq⟩ := LEANWHIT.contDiff_extension_Icc hab hf.smooth
  obtain ⟨k', hk', hkeq⟩ := LEANWHIT.contDiff_extension_triangle hab hk.smooth
  obtain ⟨m, hm, hmin⟩ := hf.positive
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < f' t := by
    rw [hfeq ht]
    exact hm.trans_le (hmin t ht)
  have hν : (ν : Measure ℝ) = densityOn (Icc a b) f' := by
    rw [hf.law]
    unfold densityOn
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := volume)] with t ht
    exact congrArg ENNReal.ofReal (hfeq ht).symm
  have hι : (ι : Measure (ℝ × ℝ)) = originalDesign a b k' :=
    hk.law.trans (LEANH1.design_eq_of_eqOn_triangle
      (fun p hp => hkeq ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩)).symm
  letI : IsProbabilityMeasure (originalDesign a b k') := hι ▸ inferInstance
  have hnonneg (p : ℝ × ℝ) (ht : p.1 ∈ Icc a b) (hu : p.2 ∈ Icc a b)
      (htu : p.1 ≤ p.2) : 0 ≤ k' p := by
    rw [hkeq ⟨ht, hu, htu⟩]
    exact hk.nonneg p ⟨ht, hu, htu⟩
  let F₀ : ℝ → ℝ := cdf (ν : Measure ℝ)
  let y := F₀ x
  let μ := compactScheduleLaw a b k' F₀
  letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability hx
    hf'.continuous.continuousOn hpos ν hν k'
  obtain ⟨e, g, _, hQ, he, ha, hb, hg, hg₀, hgf⟩ :=
    LEANINT10.smooth_compact_clock hab hf' hpos ν hν
  obtain ⟨J, G, K, hJ, hG, hJG, hK, hJ₀, hcap, hLip, hμ, hJdiag, horig, hinv⟩ :=
    LEANINT10.transport_inspection_density hx hf'.continuous.continuousOn hpos ν hν
      hk' hnonneg e hQ he ha hb hg hg₀ hgf
  have hxe : e x = y := he (Ioo_subset_Icc_self hx)
  have hy : y ∈ Ioo 0 1 := by
    rw [← hxe, ← ha, ← hb]
    exact ⟨e.strictMono hx.1, e.strictMono hx.2⟩
  have hJpos : 0 < J (y,y) := by
    rw [hJdiag, hkeq ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hx, le_rfl⟩]
    exact div_pos hdiag (pow_pos (hpos x (Ioo_subset_Icc_self hx)) 2)
  obtain ⟨D, hD, κ, hκ, hlo, hhi, hpositive⟩ :=
    LEANINT9.compact_window_of_positive_diagonal hy hJ.continuousAt hJpos
  have hpre := LEANPRE2.preliminaryExteriorEvent_of_smooth_density μ hJ.measurable hμ
    hK hJ₀ hcap hLip hG hJG hD hκ hlo hhi hpositive
  have hmargins := LEANINT9.halving_event_of_preliminary_exterior μ hJ.measurable hμ
    hJ₀ hcap hD hκ hlo hhi hpositive hpre
  have hV : (e ⁻¹' Metric.ball y D) ∩ Ioo a b ∈ 𝓝 x :=
    ((Metric.isOpen_ball.preimage e.continuous).inter isOpen_Ioo).mem_nhds
      ⟨by simpa only [mem_preimage, hxe] using Metric.mem_ball_self hD, hx⟩
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨d, hd, fun ε hε => ?_⟩
  obtain ⟨B, _, BLoc, hBLoc, hev⟩ :=
    LEANINT9.fitting_event_of_halving μ padding hJ.measurable hμ hK.le
      (fun p _ => (le_abs_self _).trans (hcap p)) hD hκ hlo hhi hpositive hmargins hε
  refine ⟨BLoc, hBLoc, ?_⟩
  filter_upwards [hev] with n h
  obtain ⟨A, hA, hgood, hbudget⟩ := h
  refine (original_sample_bad_le e (ν : Measure ℝ) μ ι (horig.trans hι.symm) hinv hA ?_).trans hbudget
  intro s
  rintro ⟨F, hF, t, ht, hlarge⟩
  by_contra hs
  have ht' := hsub ht
  have hfit := (originalFits_transport e ha hb s F).mp
    (originalMaximizers_mem_originalFits hab (originalRow_interior e ha hb s) hF)
  have hball : e t ∈ Icc (y - D) (y + D) := by
    have hdist : dist (e t) y < D := ht'.1
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨by linarith [hdist.1], by linarith [hdist.2]⟩
  have hbound := (hgood s hs (F ∘ e.symm) hfit).2 _ hball
  have hclock := he (Ioo_subset_Icc_self ht'.2)
  rw [← hclock] at hlarge
  exact (not_le_of_gt hlarge) (by
    simpa only [Function.comp_apply, e.symm_apply_apply, LEANJ4A.fittingFloor, cubeRate] using hbound)

/-- The outer-probability upper bound of Theorem 5 on the original
two-visit compact model, uniform over all maximizing CDFs. -/
theorem compact_supnorm_upper {a b l u : ℝ} (ν : ProbabilityMeasure ℝ)
    (ι : ProbabilityMeasure (ℝ × ℝ)) {f : ℝ → ℝ} {k : ℝ × ℝ → ℝ}
    (hf : EventDensity a b ν f) (hk : PairDensity a b ι k)
    (hl : a < l) (hlu : l < u) (hu : u < b)
    (hdiag : ∀ t ∈ Icc l u, 0 < k (t,t)) :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      originalSamples ν ι n {row | ∃ F ∈ originalMaximizers row,
        C * cubeRate n < supError (Icc l u) F (cdf (ν : Measure ℝ))} ≤ ENNReal.ofReal ε := by
  exact supnorm_upper_of_local (originalSamples ν ι) (fun _ => originalMaximizers)
    (cdf (ν : Measure ℝ)) isCompact_Icc (nonempty_Icc.mpr hlu.le)
    (fun t ht => local_upper_of_compact ⟨hl.trans_le ht.1, ht.2.trans_lt hu⟩ ν hf ι hk (hdiag t ht))

#print axioms compact_supnorm_upper

end
end GW.LEANFULLB
