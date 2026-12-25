import GW.LEANFULLA.Brackets

/-! Simultaneous preliminary likelihood fitting on the mixed occupied-cell law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Classical

noncomputable section

namespace GW.LEANFULLA

open LEANMIX

/-- The exact one-row law, with the off-support extension of cell mass. -/
def cellLaw (μ : Design) : Measure Cell :=
  (cellBase μ).withDensity (fun c => ENNReal.ofReal (density id c))

abbrev CellSample (n : ℕ) := Fin n → Cell

def cellSampleLaw (μ : Design) (n : ℕ) : Measure (CellSample n) :=
  Measure.pi fun _ : Fin n => cellLaw μ

instance cellSampleLaw_probability (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) : IsProbabilityMeasure (cellSampleLaw μ n) := by
  unfold cellSampleLaw
  infer_instance

theorem withDensity_eq_occupied (μ : Design) (F : ℝ → ℝ) :
    (cellBase μ).withDensity (fun c => ENNReal.ofReal (density F c)) =
      (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass F c)) := by
  apply withDensity_congr_ae
  filter_upwards [ae_legalCells μ] with c hc
  rw [density, piecewise_eq_of_mem _ _ _ hc]

theorem integral_density (μ : Design) [IsFiniteMeasure (cellBase μ)]
    [IsProbabilityMeasure (cellLaw μ)] {F : ℝ → ℝ} (hF : ValidCDF F) :
    ∫ c, density F c ∂cellBase μ = 1 := by
  have hnonneg (c : Cell) := (density_unit hF c).1
  have hi : Integrable (density F) (cellBase μ) :=
    (integrable_const (1 : ℝ)).mono' (measurable_density hF.1.measurable).aestronglyMeasurable
      (ae_of_all _ fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg c)]
        exact (density_unit hF c).2)
  have h := measure_univ (μ := cellLaw μ)
  rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id] at h
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg) zero_le_one,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnonneg), ENNReal.ofReal_one,
    ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, withDensity_eq_occupied,
    reduced_mass_univ μ hF, h]

private theorem density_nonneg {F : ℝ → ℝ} (hF : ValidCDF F) (c : Cell) :
    0 ≤ density F c := (density_unit hF c).1

private theorem density_le_one {F : ℝ → ℝ} (hF : ValidCDF F) (c : Cell) :
    density F c ≤ 1 := (density_unit hF c).2

/-- One likelihood superlevel set includes every maximizing interpolation.
It also includes any fit at the true pin whose likelihood reaches the truth. -/
def superlevel {n : ℕ} (w : CellSample n) : Set (ℝ → ℝ) :=
  {F | ValidCDF F ∧ (∏ i, density id (w i)) ≤ ∏ i, density F (w i)}

private theorem log_superlevel {n : ℕ} {w : CellSample n} {F : ℝ → ℝ}
    (hF : F ∈ superlevel w) :
    (∀ i, 0 < density id (w i) ∧ 0 < density F (w i)) ∧
      0 ≤ ∑ i, Real.log (density F (w i) / density id (w i)) := by
  have h₀ : 0 < ∏ i, density id (w i) := Finset.prod_pos fun i _ => density_id_pos (w i)
  have hp (i : Fin n) : 0 < density F (w i) := by
    refine lt_of_le_of_ne (density_nonneg hF.1 (w i)) ?_
    intro hz
    exact (h₀.trans_le hF.2).ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz.symm)
  refine ⟨fun i => ⟨density_id_pos (w i), hp i⟩, ?_⟩
  rw [← Real.log_prod _ _ (fun i _ => (div_pos (hp i) (density_id_pos (w i))).ne'),
    Finset.prod_div_distrib]
  exact Real.log_nonneg ((le_div_iff₀ h₀).2 (by simpa using hF.2))

set_option maxHeartbeats 800000 in
private theorem midpoint_score (μ : Design) [IsFiniteMeasure (cellBase μ)]
    [IsProbabilityMeasure (cellLaw μ)]
    {F : ℝ → ℝ} (hF : ValidCDF F) :
    let u := fun o => Real.sqrt ((density F o + density id o) / 2)
    let v := fun o => Real.sqrt (density id o)
    let g := fun o => Real.log (u o / v o)
    let D := ∫ o, (u o - v o)^2 ∂cellBase μ
    D ∈ Icc (0 : ℝ) 2 ∧ Measurable g ∧ Integrable g (cellLaw μ) ∧
      (∫ o, g o ∂cellLaw μ) ≤ -D/2 ∧
      LEANPRE.bernsteinSq (cellLaw μ) g ≤ ENNReal.ofReal (2*D) := by
  intro u v g D
  let base := cellBase μ
  have hu : Measurable u :=
    (((measurable_density hF.1.measurable).add (measurable_density measurable_id)).div_const 2).sqrt
  have hv : Measurable v := (measurable_density measurable_id).sqrt
  have hg : Measurable g := (hu.div hv).log
  have hu0 (o : Cell) : 0 < u o :=
    Real.sqrt_pos.2 (by linarith [density_nonneg hF o, density_id_pos o])
  have hv0 (o : Cell) : 0 < v o := Real.sqrt_pos.2 (density_id_pos o)
  have huv2 (o : Cell) :
      (u o)^2 = (density F o + density id o) / 2 ∧ (v o)^2 = density id o :=
    ⟨Real.sq_sqrt (by linarith [density_nonneg hF o, density_id_pos o]),
      Real.sq_sqrt (density_id_pos o).le⟩
  have hu1 (o : Cell) : u o ≤ 1 := by
    nlinarith [(huv2 o).1, density_le_one hF o, density_le_one validCDF_id o, hu0 o]
  have hv1 (o : Cell) : v o ≤ 1 := by
    nlinarith [(huv2 o).2, density_le_one validCDF_id o, hv0 o]
  have hbound {h : Cell → ℝ} (hm : Measurable h) (hh : ∀ o, |h o| ≤ 2) :
      Integrable h base :=
    (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun o => by simpa [Real.norm_eq_abs] using hh o)
  have hu2 : Integrable (fun o => (u o)^2) base := hbound (hu.pow_const 2) (fun o => by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [(huv2 o).1, density_le_one hF o, density_le_one validCDF_id o])
  have hv2 : Integrable (fun o => (v o)^2) base := hbound (hv.pow_const 2) (fun o => by
    rw [abs_of_nonneg (sq_nonneg _), (huv2 o).2]
    linarith [density_le_one validCDF_id o])
  have huv : Integrable (fun o => u o * v o) base := hbound (hu.mul hv) (fun o => by
    rw [abs_of_nonneg (mul_nonneg (hu0 o).le (hv0 o).le)]
    linarith [mul_le_one₀ (hu1 o) (hv0 o).le (hv1 o)])
  have hD : Integrable (fun o => (u o - v o)^2) base := hbound ((hu.sub hv).pow_const 2) (fun o => by
    have hh : |u o - v o| ≤ 1 := abs_le.mpr ⟨by linarith [hu0 o, hv1 o],
      by linarith [hu1 o, hv0 o]⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (u o - v o), abs_nonneg (u o - v o),
      mul_le_mul_of_nonneg_right hh (abs_nonneg (u o - v o))])
  have hratio (o : Cell) : v o ≤ 2 * u o := by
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
      hbound (measurable_density hG.1.measurable) (fun o => by
        rw [abs_of_nonneg (density_nonneg hG o)]
        linarith [density_le_one hG o])
    simp_rw [(huv2 _).1]
    rw [integral_div, integral_add (hi hF) (hi validCDF_id),
      integral_density μ hF, integral_density μ validCDF_id]
    norm_num
  have hp := (measurable_density measurable_id).ennreal_ofReal
  have hweight (o : Cell) : (ENNReal.ofReal (density id o)).toReal = (v o)^2 := by
    rw [ENNReal.toReal_ofReal (density_id_pos o).le, (huv2 o).2]
  have hsum : Integrable (fun o => (u o)^2 + (v o)^2) base :=
    Integrable.add'' (f := fun o => (u o)^2) (g := fun o => (v o)^2) hu2 hv2
  have hD_range : D ∈ Icc (0 : ℝ) 2 := by
    refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
    calc
      D ≤ ∫ o, (u o)^2 + (v o)^2 ∂base :=
        integral_mono hD hsum (fun o => by
          change (u o - v o)^2 ≤ (u o)^2 + (v o)^2
          nlinarith only [mul_nonneg (hu0 o).le (hv0 o).le])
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
  · have he (o : Cell) :
        |g o| = |Real.log (max (u o) (v o) / min (u o) (v o))| := by
      by_cases hh : v o ≤ u o
      · simp [g, max_eq_left hh, min_eq_right hh]
      · have hl := le_of_not_ge hh
        simp only [g, max_eq_right hl, min_eq_left hl,
          Real.log_div (hu0 o).ne' (hv0 o).ne', Real.log_div (hv0 o).ne' (hu0 o).ne',
          abs_sub_comm]
    have ht := LEANPRE.bernstein_root_transfer base (density id)
      (fun o => max (u o) (v o)) (fun o => min (u o) (v o))
      (measurable_density measurable_id) (hu.max hv) (hu.min hv)
      (fun _ => min_le_max) (fun o => le_min (hu0 o).le (hv0 o).le) (fun o => by
        change density id o ≤ 2 * min (u o) (v o) ^ 2
        rcases le_total (u o) (v o) with hh | hh
        · rw [min_eq_left hh]
          linarith [(huv2 o).1, density_nonneg hF o]
        · rw [min_eq_right hh]
          linarith [(huv2 o).2, density_id_pos o])
    change 2 * (∫⁻ o, ENNReal.ofReal (Real.exp |g o| - 1 - |g o|)
      ∂cellLaw μ) ≤ _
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
private theorem midpoint_root_cover_to_entropy (μ : Design) (entropy : ℝ → ℝ)
    (cover : ∀ t > 0, ∃ m : ℕ, (m : ℝ) ≤ Real.exp (entropy t) ∧
      ∃ lo hi : Fin m → Cell → ℝ,
        (∀ i, Measurable (lo i) ∧ Measurable (hi i) ∧ lo i ≤ hi i ∧
          (∫⁻ o, ENNReal.ofReal ((hi i o - lo i o)^2) ∂cellBase μ) ≤
            ENNReal.ofReal (t^2/2)) ∧
        ∀ F : {F // ValidCDF F}, ∃ i,
          lo i ≤ (fun o => Real.sqrt ((density F.val o + density id o)/2)) ∧
            (fun o => Real.sqrt ((density F.val o + density id o)/2)) ≤ hi i) :
    LEANPRE.entropyMajorant (cellLaw μ)
      (fun (F : {F // ValidCDF F}) o =>
        Real.log (Real.sqrt ((density F.val o + density id o)/2) /
          Real.sqrt (density id o))) entropy := by
  intro t ht
  obtain ⟨m, hm, lo, hi, hbr, hcov⟩ := cover t ht
  let p := density id
  let floor (o : Cell) := Real.sqrt (p o/2)
  let clip (f : Cell → ℝ) (o : Cell) := max (f o) (floor o)
  let logEdge (f : Cell → ℝ) (o : Cell) :=
    Real.log (clip f o / Real.sqrt (p o))
  have hp : Measurable p := measurable_density measurable_id
  have hf : Measurable floor := (hp.div_const 2).sqrt
  have hfpos (o : Cell) : 0 < floor o := Real.sqrt_pos.2 (half_pos (density_id_pos o))
  have hden (o : Cell) : 0 < Real.sqrt (p o) := Real.sqrt_pos.2 (density_id_pos o)
  have hclip (f) (o) : 0 < clip f o := (hfpos o).trans_le (le_max_right _ _)
  have hmeas {f} (h : Measurable f) : Measurable (logEdge f) :=
    (((h.max hf).div hp.sqrt).log)
  refine ⟨m, hm, fun i => logEdge (lo i), fun i => logEdge (hi i), ?_, ?_⟩
  · intro i
    obtain ⟨hl, hh, hle, hw⟩ := hbr i
    have hs (o : Cell) : p o ≤ 2 * (clip (lo i) o)^2 := by
      have he : (floor o)^2 = p o/2 := Real.sq_sqrt (half_pos (density_id_pos o)).le
      -- The square is monotone on the positive half-line.
      nlinarith [sq_nonneg (clip (lo i) o - floor o),
        mul_nonneg (sub_nonneg.mpr (le_max_right (lo i o) (floor o)))
          (add_nonneg (hclip (lo i) o).le (hfpos o).le)]
    have he (o : Cell) :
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
          ∂cellBase μ :=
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

private theorem eval_law (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    {n : ℕ} (i : Fin n) :
    (cellSampleLaw μ n).map (fun w => w i) = cellLaw μ := by
  classical
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply i) hA, cellSampleLaw]
  change Measure.pi (fun _ : Fin n => cellLaw μ) (Function.eval i ⁻¹' A) = _
  rw [← univ_pi_update_univ, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

/-- The evaluations of the exact sampling row are independent and have
the actual marked observation law. -/
theorem cell_sample_iid (μ : Design) [IsProbabilityMeasure (cellLaw μ)] (n : ℕ) :
    iIndepFun (fun (i : Fin n) (w : CellSample n) => w i) (cellSampleLaw μ n) ∧
      ∀ i : Fin n, (cellSampleLaw μ n).map (fun w => w i) = cellLaw μ := by
  refine ⟨(iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply i : Measurable (fun w : CellSample n => w i)).aemeasurable)).2 ?_,
    eval_law μ⟩
  simp_rw [eval_law μ]
  exact Measure.map_id

def midpointDistance (μ : Design) (F : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ c, (Real.sqrt ((density F c + density id c) / 2) -
    Real.sqrt (density id c)) ^ 2 ∂cellBase μ)

/-- Lemma 1 on the exact finite sample, given the entropy majorant and the
numerical shell conditions. No abstract distance or likelihood comparison
is required from the caller. -/
theorem sample_hellinger_exception (μ : Design) [IsFiniteMeasure (cellBase μ)]
    [IsProbabilityMeasure (cellLaw μ)]
    {n : ℕ} (hn : 0 < n) (entropy : ℝ → ℝ) (c b C A η : ℝ)
    (hc : 3 ≤ c) (hb : 0 < b) (hC : 0 ≤ C) (hA : 4*c ≤ A) (hη : 0 < η)
    (hsmall : 45*c*Real.sqrt (11*η) + 8*η ≤ 1/4)
    (hlarge : 1 ≤ η * ((n : ℝ)*b^2))
    (hbase : C/(c*b)*Real.sqrt (Real.log (A/(c*b))) ≤ η * (n*b^2))
    (hEntropy : ∀ u, 0 < u → u ≤ 2*c →
      0 ≤ entropy u ∧ entropy u ≤ C/u * Real.sqrt (Real.log (A/u))) :
    let root (F : ℝ → ℝ) o := Real.sqrt ((density F o + density id o) / 2)
    let g (F : {F // ValidCDF F}) o := Real.log (root F o / Real.sqrt (density id o))
    let d := midpointDistance μ
    LEANPRE.entropyMajorant (cellLaw μ) g entropy →
      LEANG3.Except (cellSampleLaw μ n) (ENNReal.ofReal (6*Real.exp (-(η*(n*b^2)))))
        (fun w => ∀ F ∈ superlevel w, d F ≤ b) := by
  intro root g d hEntropyCover
  let fiber : CellSample n → Set {F // ValidCDF F} := fun w => {F | F.val ∈ superlevel w}
  have hd_sq (F : {F // ValidCDF F}) :
      (d F)^2 = ∫ o, (root F o - Real.sqrt (density id o))^2 ∂cellBase μ :=
    Real.sq_sqrt (midpoint_score μ F.property).1.1
  have hd (F : {F // ValidCDF F}) : 0 ≤ d F ∧ d F ≤ 2 := by
    have hd0 : 0 ≤ d F := Real.sqrt_nonneg _
    exact ⟨hd0, by nlinarith [hd_sq F, (midpoint_score μ F.property).1.2]⟩
  have he := LEANG3.superlevel_exception
    (sample := fun (i : Fin n) (w : CellSample n) => w i) fiber measurable_pi_apply
    (cell_sample_iid μ n).1 (cell_sample_iid μ n).2 hn (density id) (fun F o => density F.val o)
    (fun _ _ hF => log_superlevel hF)
    (fun F => d F.val) entropy c b C A η hc hb hC hA hη hsmall hlarge hbase
    hEntropy hd
    (fun F => by rw [hd_sq]; exact (midpoint_score μ F.property).2.2.2.1)
    (fun F => by
      rw [hd_sq]
      have h := (midpoint_score μ F.property).2
      exact ⟨h.1, h.2.1, h.2.2.2⟩)
    hEntropyCover
  exact he.mono le_rfl (fun w hw F hF => hw ⟨F, hF.1⟩ hF)

/-- The finite maximal inequality yields an arbitrarily small fitting exception
on the finite mixed rows, provided the model's midpoint-root cover is available. -/
theorem eventual_preliminary_ball (μ : Design) [IsFiniteMeasure (cellBase μ)]
    [IsProbabilityMeasure (cellLaw μ)]
    {C A : ℝ} (hC : 0 ≤ C) (hA : 12 ≤ A)
    (cover : ∀ t > 0, ∃ m : ℕ,
      (m : ℝ) ≤ Real.exp (C / t * Real.sqrt (Real.log (A / t))) ∧
      ∃ lo hi : Fin m → Cell → ℝ,
        (∀ i, Measurable (lo i) ∧ Measurable (hi i) ∧ lo i ≤ hi i ∧
          (∫⁻ o, ENNReal.ofReal ((hi i o - lo i o)^2) ∂cellBase μ) ≤
            ENNReal.ofReal (t^2/2)) ∧
        ∀ F : {F // ValidCDF F}, ∃ i,
          lo i ≤ (fun o => Real.sqrt ((density F.val o + density id o)/2)) ∧
            (fun o => Real.sqrt ((density F.val o + density id o)/2)) ≤ hi i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (cellSampleLaw μ n) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ superlevel ω, midpointDistance μ F ≤ LEANJ4A.preliminaryRadius B n) := by
  let η : ℝ := 1 / 10^8
  have hη : 0 < η := by norm_num [η]
  have hsqrt : Real.sqrt (11 * η) ≤ 1 / 1000 := by
    apply (Real.sqrt_le_iff).2
    norm_num [η]
  have hsmall : 45 * 3 * Real.sqrt (11 * η) + 8 * η ≤ 1 / 4 := by
    dsimp [η] at *
    linarith only [hsqrt]
  let B := max 1 (max A (C / (3 * η)))
  have hB₁ : 1 ≤ B := le_max_left _ _
  have hB : 0 < B := zero_lt_one.trans_le hB₁
  have hAB : A ≤ 3 * B := by
    have ha : A ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hCB : C ≤ η * 3 * B ^ 3 := by
    have hq : C / (3 * η) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    have hmul := (div_le_iff₀ (by positivity : 0 < 3 * η)).1 hq
    have hpow : B ≤ B ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hB₁),
        mul_nonneg hB.le (sub_nonneg.mpr hB₁)]
    nlinarith [mul_le_mul_of_nonneg_left hpow hη.le]
  let entropy : ℝ → ℝ := fun t => C / t * Real.sqrt (Real.log (A / t))
  have hEntropy : ∀ u : ℝ, 0 < u → u ≤ 2 * 3 →
      0 ≤ entropy u ∧ entropy u ≤ C / u * Real.sqrt (Real.log (A / u)) :=
    fun u hu _ => ⟨mul_nonneg (div_nonneg hC hu.le) (Real.sqrt_nonneg _), le_rfl⟩
  have hroot := midpoint_root_cover_to_entropy μ entropy cover
  have hsize : Tendsto (fun n : ℕ => η * (B ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))) atTop atTop :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (sq_pos_of_pos hB)).const_mul_atTop hη
  have hApos : 0 < A := by linarith
  refine ⟨B, hB, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.exp 1),
    hsize.eventually_ge_atTop 1, (LEANG3.preliminary_budget_tendsto hB hη).eventually_le_const
      (show (0 : ℝ≥0∞) < ENNReal.ofReal ε from ENNReal.ofReal_pos.mpr hε)] with n hn hlarge htail
  have hnpos : 0 < n := by
    exact_mod_cast (Real.exp_pos 1).trans_le hn
  obtain ⟨hb, hbsize, hbase, _⟩ :=
    LEANEMP2.midpoint_scale_conditions hn hB (by norm_num : (0 : ℝ) < 3) hC hApos hη hAB hCB
      (by simpa only [mul_assoc] using hlarge)
  have hf := sample_hellinger_exception μ hnpos entropy 3 (LEANJ4A.preliminaryRadius B n) C A η
    (by norm_num) hb hC (by linarith) hη hsmall hbsize hbase hEntropy hroot
  exact hf.mono htail (fun _ h => h)

/-- The off-support extension leaves the population Hellinger loss unchanged. -/
theorem midpoint_distance_sq {μ : Design} [IsFiniteMeasure (cellBase μ)]
    {F : ℝ → ℝ} (hF : ValidCDF F) :
    reducedHellingerSq μ (fun x => (F x + x) / 2) id =
      ENNReal.ofReal ((midpointDistance μ F) ^ 2) := by
  let u : Cell → ℝ := fun c => Real.sqrt ((density F c + density id c) / 2)
  let v : Cell → ℝ := fun c => Real.sqrt (density id c)
  have hu := ((measurable_density hF.1.measurable).add
    (measurable_density measurable_id)).div_const 2 |>.sqrt
  have hv := (measurable_density (show Measurable (id : ℝ → ℝ) from measurable_id)).sqrt
  have hi : Integrable (fun c => (u c - v c) ^ 2) (cellBase μ) := by
    apply (integrable_const (1 : ℝ)).mono' ((hu.sub hv).pow_const 2).aestronglyMeasurable
    filter_upwards with c
    have hu₁ : u c ≤ 1 := (Real.sqrt_le_iff).2 ⟨zero_le_one, by
      nlinarith [(density_unit hF c).2, (density_unit validCDF_id c).2]⟩
    have hv₁ : v c ≤ 1 := (Real.sqrt_le_iff).2 ⟨zero_le_one, by
      simpa only [one_pow] using (density_unit validCDF_id c).2⟩
    have habs : |u c - v c| ≤ 1 := abs_le.mpr
      ⟨by linarith [Real.sqrt_nonneg ((density F c + density id c) / 2)],
        by linarith [Real.sqrt_nonneg (density id c)]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (u c - v c)]
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow _)
  change _ = ENNReal.ofReal ((Real.sqrt (∫ c, (u c - v c) ^ 2 ∂cellBase μ)) ^ 2)
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr_ae ((ae_legalCells μ).mono fun c hc => ?_)
  have hmid : cellMass (fun x => (F x + x) / 2) c = (cellMass F c + cellMass id c) / 2 := by
    rcases c with t | (⟨t, v⟩ | t) <;> simp only [cellMass, id_eq] <;> ring
  simp only [hellingerTerm, hmid, u, v, density, piecewise_eq_of_mem _ _ _ hc]

#print axioms withDensity_eq_occupied
#print axioms cell_sample_iid
#print axioms sample_hellinger_exception
#print axioms eventual_preliminary_ball
#print axioms midpoint_distance_sq

end GW.LEANFULLA
