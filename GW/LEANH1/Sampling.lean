import GW.LEANG1.Design
import GW.LEANMIX.Hellinger
import GW.LEANG3.Preliminary
import GW.LEANPRE.Brackets

/-! Likelihood and preliminary-score inputs for the actual compact-design row. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANH1

open LEANG1 LEANMIX

def density (F : ℝ → ℝ) (o : Observation) : ℝ :=
  cellMass F (reduce o)

private theorem density_measurable {F : ℝ → ℝ} (hF : ValidCDF F) :
    Measurable (density F) :=
  (measurable_cellMass hF.1.measurable).comp measurable_reduce

private theorem density_id_pos (o : Observation) : 0 < density id o := by
  obtain ⟨v, i⟩ := o
  change 0 < cellMass id (occupied v i)
  fin_cases i
  · exact (v.property.2 0).1
  · change 0 < cellMass id (occupied v (1 : Fin 3))
    rw [show occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1))
        from occupied_middle v (0 : Fin 1)]
    exact sub_pos.mpr (v.property.1 (by decide : (0 : Fin 2) < 1))
  · change 0 < cellMass id (occupied v (2 : Fin 3))
    rw [show occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) from occupied_last v]
    exact sub_pos.mpr (v.property.2 1).2

/-- The finite product maximizer supplies the log-likelihood superlevel
condition, simultaneously for every monotone interpolation. -/
theorem fit_log_superlevel {n : ℕ} {w : Sample n} {F : ℝ → ℝ} (hF : F ∈ fits w) :
    (∀ i, 0 < density id (w i) ∧ 0 < density F (w i)) ∧
      0 ≤ ∑ i, Real.log (density F (w i) / density id (w i)) := by
  have hl : (∏ i, density id (w i)) ≤ ∏ i, density F (w i) := hF.2 id validCDF_id
  have h0 : 0 < ∏ i, density id (w i) :=
    Finset.prod_pos (fun i _ => density_id_pos (w i))
  have hp (i : Fin n) : 0 < density F (w i) := by
    refine lt_of_le_of_ne (cellMass_nonneg hF.1 (w i).1 (w i).2) ?_
    intro hz
    exact (h0.trans_le hl).ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz.symm)
  refine ⟨fun i => ⟨density_id_pos (w i), hp i⟩, ?_⟩
  rw [← Real.log_prod _ _ (fun i _ => (div_pos (hp i) (density_id_pos (w i))).ne'),
    Finset.prod_div_distrib]
  exact Real.log_nonneg ((le_div_iff₀ h0).2 (by simpa using hl))

private theorem eval_law (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin n) :
    (sampleLaw μ id n).map (fun w => w i) = observationLaw μ id := by
  classical
  letI := observationLaw_probability μ validCDF_id
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply i) hA, sampleLaw]
  change Measure.pi (fun _ : Fin n => observationLaw μ id) (Function.eval i ⁻¹' A) = _
  rw [← univ_pi_update_univ, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

/-- The evaluations of the exact sampling row are independent and have
the actual marked observation law. -/
theorem sample_iid (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ) :
    iIndepFun (fun (i : Fin n) (w : Sample n) => w i) (sampleLaw μ id n) ∧
      ∀ i : Fin n, (sampleLaw μ id n).map (fun w => w i) = observationLaw μ id := by
  letI := sampleLaw_probability μ validCDF_id n
  refine ⟨(iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply i : Measurable (fun w : Sample n => w i)).aemeasurable)).2 ?_,
    eval_law μ⟩
  simp_rw [eval_law μ]
  exact Measure.map_id

/-- A two-sided occupancy argument can use any two measurable marked
subsets which witness the corresponding retained coordinate. -/
theorem empty_marked_set (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (n : ℕ) (A : Set Observation) (hA : MeasurableSet A) :
    sampleLaw μ id n {w | ∀ i, w i ∉ A} = (1 - observationLaw μ id A) ^ n := by
  letI := observationLaw_probability μ validCDF_id
  have he : {w : Sample n | ∀ i, w i ∉ A} = univ.pi (fun _ : Fin n => Aᶜ) := by
    ext w
    simp [mem_univ_pi]
  rw [he, sampleLaw, Measure.pi_pi, measure_compl hA (measure_ne_top _ _), measure_univ]
  simp

private theorem density_nonneg {F : ℝ → ℝ} (hF : ValidCDF F) (o : Observation) :
    0 ≤ density F o := cellMass_nonneg hF o.1 o.2

private theorem density_le_one {F : ℝ → ℝ} (hF : ValidCDF F) (o : Observation) :
    density F o ≤ 1 := by
  rw [← sum_cellMass F o.1]
  exact Finset.single_le_sum (fun i _ => cellMass_nonneg hF o.1 i) (Finset.mem_univ o.2)

private theorem integral_density (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF : ValidCDF F) : ∫ o, density F o ∂observationBase μ = 1 := by
  letI : IsFiniteMeasure (observationBase μ) := by
    unfold observationBase
    infer_instance
  have hi : Integrable (density F) (observationBase μ) :=
    (integrable_const (1 : ℝ)).mono' (density_measurable hF).aestronglyMeasurable
      (ae_of_all _ fun o => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (density_nonneg hF o)] using density_le_one hF o)
  letI := observationLaw_probability μ hF
  have h := measure_univ (μ := observationLaw μ F)
  rw [observationLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
  change (∫⁻ o, ENNReal.ofReal (density F o) ∂observationBase μ) = 1 at h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (density_nonneg hF))] at h
  exact ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (density_nonneg hF)) zero_le_one |>.mp
    (h.trans ENNReal.ofReal_one.symm)

theorem midpoint_score (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF : ValidCDF F) :
    let u := fun o => Real.sqrt ((density F o + density id o) / 2)
    let v := fun o => Real.sqrt (density id o)
    let g := fun o => Real.log (u o / v o)
    let D := ∫ o, (u o - v o)^2 ∂observationBase μ
    D ∈ Icc (0 : ℝ) 2 ∧ Measurable g ∧ Integrable g (observationLaw μ id) ∧
      (∫ o, g o ∂observationLaw μ id) ≤ -D/2 ∧
      LEANPRE.bernsteinSq (observationLaw μ id) g ≤ ENNReal.ofReal (2*D) := by
  intro u v g D
  let base := observationBase μ
  letI : IsFiniteMeasure base := by
    dsimp [base, observationBase]
    infer_instance
  have hu : Measurable u :=
    (((density_measurable hF).add (density_measurable validCDF_id)).div_const 2).sqrt
  have hv : Measurable v := (density_measurable validCDF_id).sqrt
  have hg : Measurable g := (hu.div hv).log
  have hu0 (o : Observation) : 0 < u o :=
    Real.sqrt_pos.2 (by linarith [density_nonneg hF o, density_id_pos o])
  have hv0 (o : Observation) : 0 < v o := Real.sqrt_pos.2 (density_id_pos o)
  have huv2 (o : Observation) :
      (u o)^2 = (density F o + density id o) / 2 ∧ (v o)^2 = density id o :=
    ⟨Real.sq_sqrt (by linarith [density_nonneg hF o, density_id_pos o]),
      Real.sq_sqrt (density_id_pos o).le⟩
  have hu1 (o : Observation) : u o ≤ 1 := by
    nlinarith [(huv2 o).1, density_le_one hF o, density_le_one validCDF_id o, hu0 o]
  have hv1 (o : Observation) : v o ≤ 1 := by
    nlinarith [(huv2 o).2, density_le_one validCDF_id o, hv0 o]
  have hbound {h : Observation → ℝ} (hm : Measurable h) (hh : ∀ o, |h o| ≤ 2) :
      Integrable h base :=
    (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun o => by simpa [Real.norm_eq_abs] using hh o)
  have hu2 := hbound (hu.pow_const 2) (fun o => by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [(huv2 o).1, density_le_one hF o, density_le_one validCDF_id o])
  have hv2 := hbound (hv.pow_const 2) (fun o => by
    rw [abs_of_nonneg (sq_nonneg _), (huv2 o).2]
    linarith [density_le_one validCDF_id o])
  have huv := hbound (hu.mul hv) (fun o => by
    rw [abs_of_nonneg (mul_nonneg (hu0 o).le (hv0 o).le)]
    linarith [mul_le_one₀ (hu1 o) (hv0 o).le (hv1 o)])
  have hD := hbound ((hu.sub hv).pow_const 2) (fun o => by
    have hh : |u o - v o| ≤ 1 := abs_le.mpr ⟨by linarith [hu0 o, hv1 o],
      by linarith [hu1 o, hv0 o]⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (u o - v o), abs_nonneg (u o - v o),
      mul_le_mul_of_nonneg_right hh (abs_nonneg (u o - v o))])
  have hratio (o : Observation) : v o ≤ 2 * u o := by
    nlinarith [(huv2 o).1, (huv2 o).2, density_nonneg hF o, hu0 o, hv0 o]
  have hscore : Integrable (fun o => (v o)^2 * g o) base := by
    apply hbound ((hv.pow_const 2).mul hg)
    intro o
    have hlo : -1 ≤ g o := by
      have h := Real.log_le_sub_one_of_pos (div_pos (hv0 o) (hu0 o))
      rw [Real.log_div (hv0 o).ne' (hu0 o).ne'] at h
      dsimp [g]
      rw [Real.log_div (hu0 o).ne' (hv0 o).ne']
      linarith [(div_le_iff₀ (hu0 o)).2 (hratio o)]
    have hhi : g o ≤ u o / v o - 1 := Real.log_le_sub_one_of_pos (div_pos (hu0 o) (hv0 o))
    apply abs_le.mpr
    constructor
    · linarith [mul_le_mul_of_nonneg_left hlo (sq_nonneg (v o)), (huv2 o).2,
        density_le_one validCDF_id o]
    · have h := mul_le_mul_of_nonneg_left hhi (sq_nonneg (v o))
      have he : (v o)^2 * (u o / v o - 1) = u o * v o - (v o)^2 := by
        field_simp [(hv0 o).ne']
        ring
      rw [he] at h
      linarith [sq_nonneg (v o), mul_le_one₀ (hu1 o) (hv0 o).le (hv1 o)]
  have hvnorm : ∫ o, (v o)^2 ∂base = 1 := by
    simp_rw [(huv2 _).2]
    exact integral_density μ validCDF_id
  have hunorm : ∫ o, (u o)^2 ∂base = 1 := by
    have hi {G} (hG : ValidCDF G) : Integrable (density G) base :=
      hbound (density_measurable hG) (fun o => by
        rw [abs_of_nonneg (density_nonneg hG o)]
        linarith [density_le_one hG o])
    simp_rw [(huv2 _).1]
    rw [integral_div, integral_add (hi hF) (hi validCDF_id),
      integral_density μ hF, integral_density μ validCDF_id]
    norm_num
  have hp := (density_measurable validCDF_id).ennreal_ofReal
  have hweight (o : Observation) : (ENNReal.ofReal (density id o)).toReal = (v o)^2 := by
    rw [ENNReal.toReal_ofReal (density_id_pos o).le, (huv2 o).2]
  have hD_range : D ∈ Icc (0 : ℝ) 2 := by
    refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
    calc
      D ≤ ∫ o, (u o)^2 + (v o)^2 ∂base :=
        integral_mono hD (hu2.add hv2)
          (fun o => by nlinarith [mul_nonneg (hu0 o).le (hv0 o).le])
      _ = 2 := by rw [integral_add hu2 hv2, hunorm, hvnorm]; norm_num
  refine ⟨hD_range, hg, ?_, ?_, ?_⟩
  · change Integrable g (base.withDensity fun o => ENNReal.ofReal (density id o))
    rw [integrable_withDensity_iff_integrable_smul' hp
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [hweight, smul_eq_mul] using hscore
  · change (∫ o, g o ∂(base.withDensity fun o => ENNReal.ofReal (density id o))) ≤ _
    rw [integral_withDensity_eq_integral_toReal_smul hp
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [hweight, smul_eq_mul]
    exact LEANPRE.midpoint_population_drift base u v (fun o => (hv0 o).le)
      (fun o _ => hu0 o) hu2 hv2 huv hunorm hvnorm hscore
  · have he (o : Observation) :
        |g o| = |Real.log (max (u o) (v o) / min (u o) (v o))| := by
      by_cases hh : v o ≤ u o
      · simp [g, max_eq_left hh, min_eq_right hh]
      · have hl := le_of_not_ge hh
        simp only [g, max_eq_right hl, min_eq_left hl,
          Real.log_div (hu0 o).ne' (hv0 o).ne', Real.log_div (hv0 o).ne' (hu0 o).ne',
          abs_sub_comm]
    have ht := LEANPRE.bernstein_root_transfer base (density id)
      (fun o => max (u o) (v o)) (fun o => min (u o) (v o))
      (density_measurable validCDF_id) (hu.max hv) (hu.min hv)
      (fun _ => min_le_max) (fun o => le_min (hu0 o).le (hv0 o).le) (fun o => by
        change density id o ≤ 2 * min (u o) (v o) ^ 2
        rcases le_total (u o) (v o) with hh | hh
        · rw [min_eq_left hh]
          linarith [(huv2 o).1, density_nonneg hF o]
        · rw [min_eq_right hh]
          linarith [(huv2 o).2, density_id_pos o])
    change 2 * (∫⁻ o, ENNReal.ofReal (Real.exp |g o| - 1 - |g o|)
      ∂observationLaw μ id) ≤ _
    simp_rw [he]
    refine ht.trans_eq ?_
    change _ = ENNReal.ofReal (2 * ∫ o, (u o - v o)^2 ∂base)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ofReal_integral_eq_lintegral_ofReal hD (ae_of_all _ fun _ => sq_nonneg _)]
    congr 1
    apply lintegral_congr
    intro o
    change ENNReal.ofReal ((max (u o) (v o) - min (u o) (v o))^2) = _
    congr 1
    rcases le_total (u o) (v o) with hh | hh
    · rw [max_eq_right hh, min_eq_left hh]
      ring
    · rw [max_eq_left hh, min_eq_right hh]

/-- Turn a cover of the midpoint roots into the exact generalized Bernstein
cover consumed by the finite-sample peeling theorem. The lower and upper
edges are both clipped at the common positive floor. -/
theorem midpoint_root_cover_to_entropy (μ : Measure (Schedule 1)) (entropy : ℝ → ℝ)
    (cover : ∀ t > 0, ∃ m : ℕ, (m : ℝ) ≤ Real.exp (entropy t) ∧
      ∃ lo hi : Fin m → Observation → ℝ,
        (∀ i, Measurable (lo i) ∧ Measurable (hi i) ∧ lo i ≤ hi i ∧
          (∫⁻ o, ENNReal.ofReal ((hi i o - lo i o)^2) ∂observationBase μ) ≤
            ENNReal.ofReal (t^2/2)) ∧
        ∀ F : {F // ValidCDF F}, ∃ i,
          lo i ≤ (fun o => Real.sqrt ((density F.val o + density id o)/2)) ∧
            (fun o => Real.sqrt ((density F.val o + density id o)/2)) ≤ hi i) :
    LEANPRE.entropyMajorant (observationLaw μ id)
      (fun (F : {F // ValidCDF F}) o =>
        Real.log (Real.sqrt ((density F.val o + density id o)/2) /
          Real.sqrt (density id o))) entropy := by
  intro t ht
  obtain ⟨m, hm, lo, hi, hbr, hcov⟩ := cover t ht
  let p := density id
  let floor (o : Observation) := Real.sqrt (p o/2)
  let clip (f : Observation → ℝ) (o : Observation) := max (f o) (floor o)
  let logEdge (f : Observation → ℝ) (o : Observation) :=
    Real.log (clip f o / Real.sqrt (p o))
  have hp : Measurable p := density_measurable validCDF_id
  have hf : Measurable floor := (hp.div_const 2).sqrt
  have hfpos (o : Observation) : 0 < floor o := Real.sqrt_pos.2 (half_pos (density_id_pos o))
  have hden (o : Observation) : 0 < Real.sqrt (p o) := Real.sqrt_pos.2 (density_id_pos o)
  have hclip (f) (o) : 0 < clip f o := (hfpos o).trans_le (le_max_right _ _)
  have hmeas {f} (h : Measurable f) : Measurable (logEdge f) :=
    (((h.max hf).div hp.sqrt).log)
  refine ⟨m, hm, fun i => logEdge (lo i), fun i => logEdge (hi i), ?_, ?_⟩
  · intro i
    obtain ⟨hl, hh, hle, hw⟩ := hbr i
    have hs (o : Observation) : p o ≤ 2 * (clip (lo i) o)^2 := by
      have he : (floor o)^2 = p o/2 := Real.sq_sqrt (half_pos (density_id_pos o)).le
      -- The square is monotone on the positive half-line.
      nlinarith [sq_nonneg (clip (lo i) o - floor o),
        mul_nonneg (sub_nonneg.mpr (le_max_right (lo i o) (floor o)))
          (add_nonneg (hclip (lo i) o).le (hfpos o).le)]
    have he (o : Observation) :
        logEdge (hi i) o - logEdge (lo i) o =
          Real.log (clip (hi i) o / clip (lo i) o) := by
      dsimp [logEdge]
      rw [Real.log_div (hclip (hi i) o).ne' (hden o).ne',
        Real.log_div (hclip (lo i) o).ne' (hden o).ne',
        Real.log_div (hclip (hi i) o).ne' (hclip (lo i) o).ne']
      ring
    refine ⟨hmeas hl, hmeas hh, ?_⟩
    unfold LEANPRE.bernsteinSq
    simp_rw [Pi.sub_apply, he]
    calc
      _ ≤ 2 * ∫⁻ o, ENNReal.ofReal ((clip (hi i) o - clip (lo i) o)^2)
          ∂observationBase μ :=
        LEANPRE.bernstein_root_transfer _ p _ _ hp (hh.max hf) (hl.max hf)
          (fun o => max_le_max (hle o) le_rfl) (fun o => (hclip (lo i) o).le) hs
      _ ≤ 2 * ENNReal.ofReal (t^2/2) := by
        apply mul_le_mul_left' _ 2
        refine (lintegral_mono fun o => ENNReal.ofReal_le_ofReal ?_).trans hw
        have h := LEANPRE.clip_width (c := floor o) (hle o)
        simp only [max_comm (floor o)] at h
        exact (sq_le_sq₀ h.1 (sub_nonneg.mpr (hle o))).2 h.2
      _ = ENNReal.ofReal (t^2) := by
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        ring
  · intro F
    obtain ⟨i, hl, hh⟩ := hcov F
    refine ⟨i, ?_, ?_⟩ <;> intro o
    · have hfloor : floor o ≤ Real.sqrt ((density F.val o + density id o)/2) :=
        Real.sqrt_le_sqrt (by dsimp [p]; linarith [density_nonneg F.property o])
      exact Real.log_le_log (div_pos (hclip (lo i) o) (hden o))
        (div_le_div_of_nonneg_right (max_le (hl o) hfloor) (hden o).le)
    · have hroot : 0 < Real.sqrt ((density F.val o + density id o)/2) :=
        Real.sqrt_pos.2 (by linarith [density_nonneg F.property o, density_id_pos o])
      exact Real.log_le_log (div_pos hroot (hden o))
        (div_le_div_of_nonneg_right ((hh o).trans (le_max_left _ _)) (hden o).le)

/-- The preliminary distance is the midpoint Hellinger loss used by the
weighted-error transfer, specialized to designs with two visits. -/
theorem midpoint_hellinger_eq_reduced (μ : Design) (htwo : ∀ n ≠ 1, μ n = 0)
    {F : ℝ → ℝ} (hF : ValidCDF F) :
    (∫⁻ o, ENNReal.ofReal
      ((Real.sqrt ((density F o + density id o)/2) - Real.sqrt (density id o))^2)
        ∂observationBase (μ 1)) =
      reducedHellingerSq μ (fun x => (F x + x)/2) id := by
  let G : ℝ → ℝ := fun x => (F x + x)/2
  have hg : Measurable G := (hF.1.measurable.add measurable_id).div_const 2
  have he (c : Cell) : cellMass G c = (cellMass F c + cellMass id c)/2 := by
    rcases c with x | (⟨x, y⟩ | x)
    · rfl
    · simp only [cellMass, G, id_eq]
      ring
    · simp only [cellMass, G, id_eq]
      ring
  rw [← full_hellinger_transfer μ hg measurable_id,
    tsum_eq_single 1 (fun n hn => by simp [cellBaseAt, htwo n hn])]
  apply lintegral_congr
  intro o
  change _ = hellingerTerm G id (reduce o)
  simp only [hellingerTerm, he, density]

/-- Lemma 1 on the exact finite sample, given the entropy majorant and the
numerical shell conditions. No abstract distance or likelihood comparison
is required from the caller. -/
theorem sample_hellinger_exception (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (entropy : ℝ → ℝ) (c b C A η : ℝ)
    (hc : 3 ≤ c) (hb : 0 < b) (hC : 0 ≤ C) (hA : 4*c ≤ A) (hη : 0 < η)
    (hsmall : 45*c*Real.sqrt (11*η) + 8*η ≤ 1/4)
    (hlarge : 1 ≤ η * ((n : ℝ)*b^2))
    (hbase : C/(c*b)*Real.sqrt (Real.log (A/(c*b))) ≤ η * (n*b^2))
    (hEntropy : ∀ u, 0 < u → u ≤ 2*c →
      0 ≤ entropy u ∧ entropy u ≤ C/u * Real.sqrt (Real.log (A/u))) :
    let root (F : ℝ → ℝ) o := Real.sqrt ((density F o + density id o) / 2)
    let g (F : {F // ValidCDF F}) o := Real.log (root F o / Real.sqrt (density id o))
    let d (F : ℝ → ℝ) := Real.sqrt
      (∫ o, (root F o - Real.sqrt (density id o))^2 ∂observationBase μ)
    LEANPRE.entropyMajorant (observationLaw μ id) g entropy →
      LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (6*Real.exp (-(η*(n*b^2)))))
        (fun w => ∀ F ∈ fits w, d F ≤ b) := by
  intro root g d hEntropyCover
  letI := observationLaw_probability μ validCDF_id
  letI := sampleLaw_probability μ validCDF_id n
  let fiber : Sample n → Set {F // ValidCDF F} := fun w => {F | F.val ∈ fits w}
  have hd_sq (F : {F // ValidCDF F}) :
      (d F)^2 = ∫ o, (root F o - Real.sqrt (density id o))^2 ∂observationBase μ :=
    Real.sq_sqrt (midpoint_score μ F.property).1.1
  have hd (F : {F // ValidCDF F}) : 0 ≤ d F ∧ d F ≤ 2 := by
    have hd0 : 0 ≤ d F := Real.sqrt_nonneg _
    exact ⟨hd0, by nlinarith [hd_sq F, (midpoint_score μ F.property).1.2]⟩
  have he := LEANG3.superlevel_exception
    (sample := fun (i : Fin n) (w : Sample n) => w i) fiber measurable_pi_apply
    (sample_iid μ n).1 (sample_iid μ n).2 hn (density id) (fun F o => density F.val o)
    (fun _ _ hF => fit_log_superlevel hF)
    (fun F => d F.val) entropy c b C A η hc hb hC hA hη hsmall hlarge hbase
    hEntropy hd
    (fun F => by rw [hd_sq]; exact (midpoint_score μ F.property).2.2.2.1)
    (fun F => by
      rw [hd_sq]
      have h := (midpoint_score μ F.property).2
      exact ⟨h.1, h.2.1, h.2.2.2⟩)
    hEntropyCover
  exact he.mono le_rfl (fun w hw F hF => hw ⟨F, hF.1⟩ hF)

#print axioms midpoint_hellinger_eq_reduced
#print axioms midpoint_root_cover_to_entropy
#print axioms sample_hellinger_exception
#print axioms midpoint_score
#print axioms fit_log_superlevel
#print axioms sample_iid
#print axioms empty_marked_set

end GW.LEANH1
