import GW.LEANFULLA.Fitting
import GW.LEANJ4A.Coarse

/-! The preliminary and coarse fitting balls on the original mixed experiment. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)
open LEANJ4A (preliminaryRadius coarseRadius)
open private isCDF_comp from GW.LEANFULLA.Experiment

private theorem ordered_subset_closed : orderedTriangle 0 1 ⊆ closedTriangle 0 1 :=
  fun _ hx => ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2.1, hx.2.2.le⟩

private theorem bounded_design {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (h₀ : ContinuousOn s₀ (Icc 0 1)) (h₁ : ContinuousOn s₁ (Icc 0 1))
    (hJ : ContinuousOn J (closedTriangle 0 1)) :
    ∃ M ≥ (0 : ℝ), (∀ x ∈ Ioo 0 1, s₀ x ≤ M) ∧ (∀ x ∈ Ioo 0 1, s₁ x ≤ M) ∧
      ∀ p ∈ orderedTriangle 0 1, J p ≤ M := by
  have hcompact : IsCompact (closedTriangle 0 1) := by
    have heq : closedTriangle 0 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
        {p : ℝ × ℝ | p.1 ≤ p.2} := by
      ext p
      simp only [closedTriangle, mem_setOf_eq, mem_inter_iff, mem_prod, and_assoc]
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
  obtain ⟨m₀, hm₀⟩ := isCompact_Icc.exists_bound_of_continuousOn h₀
  obtain ⟨m₁, hm₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h₁
  obtain ⟨mJ, hmJ⟩ := hcompact.exists_bound_of_continuousOn hJ
  let M := max (max 0 m₀) (max m₁ mJ)
  refine ⟨M, (le_max_left _ _).trans (le_max_left _ _), ?_, ?_, ?_⟩
  · intro x hx
    exact (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hm₀ x (Ioo_subset_Icc_self hx) :
      |s₀ x| ≤ m₀).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · intro x hx
    exact (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hm₁ x (Ioo_subset_Icc_self hx) :
      |s₁ x| ≤ m₁).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · intro p hp
    exact (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hmJ p (ordered_subset_closed hp) :
      |J p| ≤ mJ).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem isCDF_valid {F : ℝ → ℝ} (hF : IsCDF F) : ValidCDF F := by
  refine ⟨hF.1, fun x _ => ⟨?_, ?_⟩⟩
  · exact le_of_tendsto hF.2.2.1 ((eventually_le_atBot x).mono fun _ hy => hF.1 hy)
  · exact ge_of_tendsto hF.2.2.2 ((eventually_ge_atTop x).mono fun _ hy => hF.1 hy)

theorem quantile_fit_superlevel {a b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ}
    (hH : StrictMonoOn (cdf ν) (Ioo a b)) (hI : MapsTo (cdf ν) (Ioo a b) (Ioo 0 1))
    (e : ℝ ≃o ℝ) (he : EqOn e (cdf ν) (Ioo a b))
    {w : Sample a b n} {F : ℝ → ℝ} (hF : F ∈ maximizingFits likelihood w) :
    F ∘ e.symm ∈ superlevel (quantileOccupied hH hI ∘ w) := by
  obtain ⟨hG, hmax⟩ := (maximizingFits_quantile_iff hH hI e he w F).mp hF
  refine ⟨isCDF_valid hG, ?_⟩
  have hν : IsCDF (cdf ν) := ⟨monotone_cdf ν, (cdf ν).right_continuous,
    tendsto_cdf_atBot ν, tendsto_cdf_atTop ν⟩
  have htrue := hmax (cdf ν ∘ e.symm) (isCDF_comp hν e.symm)
  let v i := quantileOccupied hH hI (w i)
  have heq (i : Fin n) :
      density id (v i) = cellMass (cdf ν ∘ e.symm) (v i) := by
    rw [show v i = occupied (transformSchedule hH hI (w i).2.1) (w i).2.2 from rfl, density_occupied]
    have hpoint (j : Fin ((w i).1 + 1)) :
        (cdf ν ∘ e.symm) ((transformSchedule hH hI (w i).2.1).val j) =
        (transformSchedule hH hI (w i).2.1).val j := by
      change cdf ν (e.symm (cdf ν ((w i).2.1.val j))) = cdf ν ((w i).2.1.val j)
      have h := he ((w i).2.1.property.2 j)
      rw [← h, e.symm_apply_apply, h]
    generalize (w i).2.2 = k
    induction k using Fin.cases with
    | zero => exact (hpoint 0).symm
    | succ k =>
      induction k using Fin.lastCases with
      | last =>
        rw [occupied_last]
        change 1 - _ = 1 - _
        simp only [id_eq, hpoint]
      | cast k =>
        rw [occupied_middle]
        change _ - _ = _ - _
        simp only [id_eq, hpoint]
  change (∏ i, density id (v i)) ≤ ∏ i, density (F ∘ e.symm) (v i)
  simp_rw [heq, show ∀ i, density (F ∘ e.symm) (v i) = cellMass (F ∘ e.symm) (v i) from
    fun i => density_occupied _ _ _]
  exact htrue

/-- A rectangle of partner visits on the right gives a local lower bound for
the visit measure used in the weighted fitting error. -/
theorem mixed_row_lower (design : Design)
    {j : ℝ × ℝ → ℝ}
    (hμ : adjacentMeasure design = originalDesign 0 1 j)
    {a b c d m : ℝ} (ha : 0 < a) (hbc : b < c) (hcd : c < d) (hd : d < 1)
    (hm : 0 < m) (hlower : ∀ p ∈ Icc a b ×ˢ Ioo c d, m ≤ j p) :
    ENNReal.ofReal (m * (d - c)) • (volume : Measure ℝ).restrict (Icc a b) ≤ rowMeasure design := by
  trans (adjacentMeasure design).map Prod.fst
  · rw [Measure.le_iff]
    intro s hs
    rw [hμ, Measure.map_apply measurable_fst hs, originalDesign,
      withDensity_apply _ (measurable_fst hs), Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hs, ENNReal.ofReal_mul hm.le]
    let R : Set (ℝ × ℝ) := (s ∩ Icc a b) ×ˢ Ioo c d
    have hR : MeasurableSet R := (hs.inter measurableSet_Icc).prod measurableSet_Ioo
    have hsub : R ⊆ Prod.fst ⁻¹' s ∩ orderedTriangle 0 1 := by
      rintro p ⟨hp, hq⟩
      exact ⟨hp.1, ⟨ha.trans_le hp.2.1, hp.2.2.trans_lt (hbc.trans (hcd.trans hd))⟩,
        ⟨(ha.trans_le hp.2.1).trans (hp.2.2.trans_lt (hbc.trans hq.1)), hq.2.trans hd⟩,
        hp.2.2.trans_lt (hbc.trans hq.1)⟩
    rw [Measure.restrict_restrict (measurable_fst hs)]
    calc
      _ = ∫⁻ _ in R, ENNReal.ofReal m := by
        rw [lintegral_const, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Ioo]
        ac_rfl
      _ ≤ ∫⁻ p in R, (ENNReal.ofReal ∘ j) p := by
        apply lintegral_mono_ae
        exact (ae_restrict_mem hR).mono (fun p hp =>
          ENNReal.ofReal_le_ofReal (hlower p ⟨hp.1.2, hp.2⟩))
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono_set _ hsub) le_rfl
  · unfold rowMeasure
    exact Measure.le_add_left (Measure.le_add_left le_rfl)

/-- Continuity at a positive diagonal point supplies a uniformly positive
visit density on an interior neighborhood. -/
theorem mixed_row_lower_of_diagonal (design : Design)
    {j : ℝ × ℝ → ℝ}
    (hμ : adjacentMeasure design = originalDesign 0 1 j)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hcj : ContinuousOn j (closedTriangle 0 1)) (hp : 0 < j (y,y)) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ENNReal.ofReal c • (volume : Measure ℝ).restrict (Icc (y - 2*r) (y + 2*r)) ≤ rowMeasure design := by
  let m := j (y,y) / 2
  have hm : 0 < m := half_pos hp
  have hy' : (y,y) ∈ closedTriangle 0 1 :=
    ⟨Ioo_subset_Icc_self hy, Ioo_subset_Icc_self hy, le_rfl⟩
  obtain ⟨η, hη, hn⟩ := Metric.continuousWithinAt_iff.mp (hcj (y,y) hy') m hm
  let r := min η (min y (1-y)) / 8
  have hr : 0 < r := div_pos (lt_min hη (lt_min hy.1 (sub_pos.mpr hy.2))) (by norm_num)
  have hrη : 4 * r < η := by dsimp [r]; linarith [min_le_left η (min y (1-y))]
  have hry : 4 * r < y := by
    dsimp [r]
    linarith [min_le_right η (min y (1-y)), min_le_left y (1-y), hy.1]
  have hr₁ : 4 * r < 1 - y := by
    dsimp [r]
    linarith [min_le_right η (min y (1-y)), min_le_right y (1-y), hy.2]
  have hlower (p : ℝ × ℝ) (h : p ∈ Icc (y - 2*r) (y + 2*r) ×ˢ Ioo (y + 3*r) (y + 4*r)) :
      m ≤ j p := by
    have h₁ : |p.1 - y| < η := abs_lt.mpr ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
    have h₂ : |p.2 - y| < η := abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
    have hdist : dist p (y,y) < η := by
      change max (dist p.1 y) (dist p.2 y) < η
      simpa only [Real.dist_eq, max_lt_iff] using And.intro h₁ h₂
    have hp' : p ∈ closedTriangle 0 1 := ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
      ⟨by linarith [h.2.1], by linarith [h.2.2]⟩, by linarith [h.1.2, h.2.1]⟩
    have hclose : |j p - j (y,y)| < m := by simpa only [Real.dist_eq] using hn hp' hdist
    have he := (abs_lt.mp hclose).1
    dsimp [m] at *
    linarith
  exact ⟨r, m * ((y + 4*r) - (y + 3*r)), hr, mul_pos hm (by linarith),
    mixed_row_lower design hμ (by linarith) (by linarith) (by linarith)
      (by linarith) hm hlower⟩

/-- With a locally positive visit density, the full fit fiber satisfies both
the weighted ball and the manuscript's coarse interior start radius. -/
theorem eventual_coarse_fitting_balls
    (design : Design) [IsFiniteMeasure (cellBase design)] [IsProbabilityMeasure (cellLaw design)]
    {K : ℝ≥0∞} (hK : K < ∞)
    (hweighted : ∀ F, ValidCDF F →
      (∫⁻ x, sqError F id x ∂rowMeasure design) ≤ K * reducedHellingerSq design F id)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 12 ≤ A)
    (cover : ∀ t > 0, ∃ m : ℕ,
      (m : ℝ) ≤ Real.exp (C / t * Real.sqrt (Real.log (A / t))) ∧
      ∃ lo hi : Fin m → Cell → ℝ,
        (∀ i, Measurable (lo i) ∧ Measurable (hi i) ∧ lo i ≤ hi i ∧
          (∫⁻ o, ENNReal.ofReal ((hi i o - lo i o)^2) ∂cellBase design) ≤
            ENNReal.ofReal (t^2/2)) ∧
        ∀ F : {F // ValidCDF F}, ∃ i,
          lo i ≤ (fun o => Real.sqrt ((density F.val o + density id o)/2)) ∧
            (fun o => Real.sqrt ((density F.val o + density id o)/2)) ≤ hi i)
    {y r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hlower : ENNReal.ofReal c • (volume : Measure ℝ).restrict (Icc (y - 2*r) (y + 2*r))
      ≤ rowMeasure design) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (cellSampleLaw design n) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ superlevel ω,
          (∫⁻ x, sqError F id x ∂rowMeasure design) ≤ K * 16 * ENNReal.ofReal (preliminaryRadius B n ^ 2) ∧
          GW.LeanHalv.fitsOn F y r (coarseRadius n)) := by
  obtain ⟨B, hB, hball⟩ := eventual_preliminary_ball design hC hA cover hε
  let M := (K * 16).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hKM : ENNReal.ofReal M = K * 16 :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top hK.ne (by norm_num))
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hDzero : Tendsto coarseRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/5)).comp hn
  have hrate : Tendsto (fun n : ℕ => M * B ^ 2 *
      ((n : ℝ) ^ (-(1 / 15) : ℝ) * Real.log n ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
    have h := (GW.LeanHalv.power_log_vanishes (by norm_num : (-(1/15) : ℝ) < 0)
      (1 / 3)).comp hn
    simpa only [mul_zero] using h.const_mul (M * B ^ 2)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hball, hDzero.eventually_lt_const (show 0 < 2*r by positivity),
    hrate.eventually_lt_const (show 0 < c/8 by positivity), eventually_gt_atTop (1 : ℕ)]
    with n hw hD hsmall hn'
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn'
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn₁
  have hlog := Real.log_nonneg hn₁.le
  have hD₀ : 0 < coarseRadius n := Real.rpow_pos_of_pos hn₀ _
  have hscale : M * preliminaryRadius B n ^ 2 =
      (M * B ^ 2 * ((n : ℝ) ^ (-(1 / 15) : ℝ) * Real.log n ^ (1 / 3 : ℝ))) *
        coarseRadius n ^ 3 := by
    rw [preliminaryRadius, coarseRadius, mul_pow, mul_pow,
      ← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_mul_natCast hlog,
      ← Real.rpow_mul_natCast hn₀.le]
    simp only [Nat.cast_ofNat]
    rw [show (1 / 6 : ℝ) * 2 = 1 / 3 by norm_num,
      show (-(1/3) : ℝ) * 2 = -(1 / 15) + (-(1/5)) * 3 by norm_num, Real.rpow_add hn₀]
    ring
  have hsmall' : K * 16 * ENNReal.ofReal (preliminaryRadius B n ^ 2) <
      ENNReal.ofReal ((coarseRadius n / 2) ^ 2) *
        (ENNReal.ofReal c * ENNReal.ofReal (coarseRadius n / 2)) := by
    rw [← hKM, ← ENNReal.ofReal_mul hM,
      ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    rw [hscale]
    have h := mul_lt_mul_of_pos_right hsmall (pow_pos hD₀ 3)
    convert h using 1
    ring
  refine hw.mono le_rfl fun ω hω F hF => ?_
  have hmid : reducedHellingerSq design (fun x => (F x + x) / 2) id ≤
      ENNReal.ofReal (preliminaryRadius B n ^ 2) := by
    rw [midpoint_distance_sq hF.1]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hω F hF) 2)
  have hweighted' :=
    (hweighted F hF.1).trans (mul_le_mul_left'
      ((hellinger_le_midpoint design hF.1 validCDF_id).trans (mul_le_mul_left' hmid 16)) K)
  rw [← mul_assoc] at hweighted'
  exact ⟨hweighted', LEANG3.coarse_of_weighted_ball hF.1.1 hD₀ (by linarith) hlower
    (hweighted'.trans_lt hsmall')⟩

/-- The coarse quantile fitting ball holds on the original sample law,
on one measurable event for every maximizing CDF. -/
theorem eventual_mixed_coarse_fitting_balls
    {a b t : ℝ} (ht : t ∈ Ioo a b) {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hν : SmoothEventLaw a b ν f)
    (hd : SmoothMixedDesign η (cdf ν) s₀ s₁ J)
    (hp : 0 < J (cdf ν t, cdf ν t)) :
    ∃ e : ℝ ≃o ℝ, EqOn e (cdf ν) (Icc a b) ∧
      ∃ r > 0, ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ ε > 0, ∃ B > 0, ∀ᶠ n : ℕ in atTop,
          LEANG3.Except (sampleLaw η ν n) (ENNReal.ofReal ε)
            (fun w => ∀ F ∈ maximizingFits likelihood w,
              (∫⁻ x, sqError (F ∘ e.symm) id x ∂((2 : ℝ≥0∞) • visitIntensity η (cdf ν)))
                ≤ K * 16 * ENNReal.ofReal (preliminaryRadius B n ^ 2) ∧
              GW.LeanHalv.fitsOn (F ∘ e.symm) (cdf ν t) r (coarseRadius n)) := by
  have hab := ht.1.trans ht.2
  have hm := (monotone_cdf ν).measurable
  obtain ⟨hH, hI⟩ := cdf_clock hab hν
  obtain ⟨e, he⟩ := orderIso_clock hab hν
  let μ := transformDesign η hH hI
  have hbase := occupied_base_of_mixed_design hm hH hI hd
  have hs₀ : ContinuousOn s₀ (Ioo 0 1) := hd.1.continuousOn.mono Ioo_subset_Icc_self
  have hs₁ : ContinuousOn s₁ (Ioo 0 1) := hd.2.1.continuousOn.mono Ioo_subset_Icc_self
  have hjc := hd.2.2.1.continuousOn
  have hj := hjc.mono ordered_subset_closed
  obtain ⟨M, hM, hm₀, hm₁, hmJ⟩ := bounded_design hd.1.continuousOn hd.2.1.continuousOn hjc
  letI : IsFiniteMeasure (cellBase μ) := ⟨(cellBase_mass_le μ hbase hs₀ hs₁ hj hm₀ hm₁ hmJ).trans_lt
    (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)⟩
  letI : IsProbabilityMeasure (cellLaw μ) := by
    constructor
    let reduce (p : ScheduleDraw a b × ℝ) := quantileOccupied hH hI (observe p.1 p.2)
    have hreduce : Measurable reduce :=
      (measurable_quantileOccupied hm hH hI).comp measurable_observe
    have hmap : (η.prod ν).map reduce = _ := occupied_quantile_law η ν hH hI
    rw [cellLaw, withDensity_eq_occupied, ← hmap,
      Measure.map_apply hreduce MeasurableSet.univ, preimage_univ, measure_univ]
  obtain ⟨C, A, hC, hA, hcover⟩ := mixed_midpoint_root_cover μ hbase hs₀ hs₁ hj hM hm₀ hm₁ hmJ
  obtain ⟨_, _, hpair, hvis, _⟩ := intensities_transform η hm hH hI
  obtain ⟨K, hK, hw⟩ := weighted_error_of_mixed_design hm hH hI hd
  have hrow : rowMeasure μ = (2 : ℝ≥0∞) • visitIntensity η (cdf ν) := by
    rw [rowMeasure_eq, ← hvis]
  have hw' : ∀ F, ValidCDF F →
      (∫⁻ x, sqError F id x ∂rowMeasure μ) ≤ K * reducedHellingerSq μ F id := by
    simpa only [hrow] using hw
  obtain ⟨r, c, hr, hc, hlocal⟩ :=
    mixed_row_lower_of_diagonal μ (hpair.trans hd.2.2.2.2.2.2.2.2.1) (hI ht) hjc hp
  refine ⟨e, he, r, hr, K, hK, ?_⟩
  intro ε hε
  obtain ⟨B, hB, hball⟩ := eventual_coarse_fitting_balls μ hK hw' hC hA hcover hr hc hlocal hε
  refine ⟨B, hB, ?_⟩
  filter_upwards [hball] with n hn
  obtain ⟨S, hS, hg, hprob⟩ := hn
  let red (w : Sample a b n) : CellSample n := quantileOccupied hH hI ∘ w
  have hred : Measurable red :=
    measurable_pi_lambda _ fun i => (measurable_quantileOccupied hm hH hI).comp (measurable_pi_apply i)
  refine ⟨red ⁻¹' S, hred hS, ?_, ?_⟩
  · intro w hw F hF
    have hfit := quantile_fit_superlevel hH hI e (he.mono Ioo_subset_Icc_self) hF
    simpa only [hrow] using hg (red w) hw (F ∘ e.symm) hfit
  · rw [← Measure.map_apply hred hS]
    have hlaw : (sampleLaw η ν n).map red = cellSampleLaw μ n := by
      change (sampleLaw η ν n).map (fun w i => quantileOccupied hH hI (w i)) = _
      rw [occupied_quantile_sample_law η ν n hH hI, cellSampleLaw, cellLaw, withDensity_eq_occupied]
    rwa [hlaw]

#print axioms quantile_fit_superlevel
#print axioms mixed_row_lower_of_diagonal
#print axioms eventual_coarse_fitting_balls
#print axioms eventual_mixed_coarse_fitting_balls

end GW.LEANFULLA
