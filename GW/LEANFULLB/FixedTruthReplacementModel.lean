import GW.LEANFULLB.FixedTruthReplacementHellinger
import GW.LEANFULLB.FixedTruthTranslationProduct

/-! The right donor mass and the left insertion zone in the marked model. -/

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design cellBase cellMass lastMeasure reduced_mass_univ validCDF_id)
open private measurable_nonnegative_version from GW.LEANFULLB.FixedTruthTranslationProduct

private abbrev rightMark (x : ℝ) : Cell := Sum.inr (Sum.inr x)
private abbrev middleMark (x : ℝ × ℝ) : Cell := Sum.inr (Sum.inl x)

def fixedTruthRightRows : Set Cell := range rightMark

def fixedTruthLeftRows (S : Set ℝ) : Set Cell := Sum.inl '' S

theorem measurableSet_fixedTruthRightRows : MeasurableSet fixedTruthRightRows := by
  rw [fixedTruthRightRows, ← image_univ,
    show (rightMark : ℝ → Cell) = Sum.inr ∘ Sum.inr from rfl, image_comp]
  exact (MeasurableSet.univ.inr_image).inr_image

theorem measurableSet_fixedTruthLeftRows {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (fixedTruthLeftRows S) := hS.inl_image

theorem disjoint_fixedTruthRightRows_leftRows (S : Set ℝ) :
    Disjoint fixedTruthRightRows (fixedTruthLeftRows S) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨u, _, hu⟩
  cases hu

private noncomputable abbrev rowLaw (μ : Design) : Measure Cell :=
  (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))

theorem fixed_truth_replacement_left_mass {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {S : Set ℝ} (hS : MeasurableSet S) :
    rowLaw μ (fixedTruthLeftRows S) = densityOn (Ioo 0 1) (fun x => s₀ x * x) S := by
  have hleft : MeasurableSet (fixedTruthLeftRows S) := measurableSet_fixedTruthLeftRows hS
  have hmid : Measurable middleMark := measurable_inr.comp measurable_inl
  have hright : Measurable rightMark := measurable_inr.comp measurable_inr
  rw [rowLaw, mixed_marked_law hμ, Measure.add_apply, Measure.add_apply,
    Measure.map_apply measurable_inl hleft, Measure.map_apply hmid hleft,
    Measure.map_apply hright hleft]
  simp [fixedTruthLeftRows, preimage]

theorem fixed_truth_replacement_right_mass {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) :
    rowLaw μ fixedTruthRightRows = densityOn (Ioo 0 1) (fun x => s₁ x * (1-x)) univ := by
  have hmid : Measurable middleMark := measurable_inr.comp measurable_inl
  have hright : Measurable rightMark := measurable_inr.comp measurable_inr
  rw [rowLaw, mixed_marked_law hμ, Measure.add_apply, Measure.add_apply,
    Measure.map_apply measurable_inl measurableSet_fixedTruthRightRows,
    Measure.map_apply hmid measurableSet_fixedTruthRightRows,
    Measure.map_apply hright measurableSet_fixedTruthRightRows]
  simp [fixedTruthRightRows, preimage]

/-- Every schedule has a last visit in the open unit interval. The
negative right mark therefore has strictly positive probability. -/
theorem fixed_truth_replacement_right_pos {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) :
    0 < (rowLaw μ).real fixedTruthRightRows := by
  let V := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hS : AEMeasurable s₁ V :=
    (hμ.2.2.1.continuousOn.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  have hm : (V.withDensity (ENNReal.ofReal ∘ s₁)) univ = 1 := by
    obtain ⟨hμ₁, _, _, _, _, _, _, _, hlast, _, _⟩ := hμ
    change densityOn (Ioo 0 1) s₁ univ = _
    rw [← hlast]
    simpa [lastMeasure, Measure.sum_apply, Measure.map_apply,
      LEANMIX.measurable_visit] using hμ₁
  have hg : AEMeasurable (fun x => ENNReal.ofReal (s₁ x * (1 - x))) V :=
    (hS.mul (measurable_const.sub measurable_id).aemeasurable).ennreal_ofReal
  letI : IsProbabilityMeasure (rowLaw μ) := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  have hmass : rowLaw μ fixedTruthRightRows ≠ 0 := by
    intro hzero
    rw [fixed_truth_replacement_right_mass hμ] at hzero
    change (V.withDensity (fun x => ENNReal.ofReal (s₁ x * (1 - x)))) univ = 0 at hzero
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hzero
    have hz := (lintegral_eq_zero_iff' hg).mp hzero
    have hs : ∀ᵐ x ∂V, ENNReal.ofReal (s₁ x) = 0 := by
      filter_upwards [hz, ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hI
      exact ENNReal.ofReal_eq_zero.mpr (nonpos_of_mul_nonpos_left
        (ENNReal.ofReal_eq_zero.mp hx) (sub_pos.mpr hI.2))
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hm
    change (∫⁻ x, ENNReal.ofReal (s₁ x) ∂V) = 1 at hm
    rw [lintegral_congr_ae hs, lintegral_zero] at hm
    exact zero_ne_one hm
  exact ENNReal.toReal_pos hmass (measure_ne_top _ _)

/-- The insertion zone has mass at most a constant times its radius. -/
theorem fixed_truth_replacement_zone_mass {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) :
    ∃ C > 0, ∀ (y w : ℝ), 0 ≤ w →
      (rowLaw μ).real (fixedTruthLeftRows (Icc (y - w) (y + w))) ≤ C * w := by
  have hcon : ContinuousOn (fun x : ℝ => s₀ x * x) (Icc 0 1) :=
    hμ.2.1.continuousOn.mul continuous_id.continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcon
  let C := max 1 K
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨2 * C, by positivity, fun y w hw => ?_⟩
  let S := Icc (y - w) (y + w)
  have hS : MeasurableSet S := measurableSet_Icc
  have hT : MeasurableSet (S ∩ Ioo 0 1) := hS.inter measurableSet_Ioo
  have hV : (volume : Measure ℝ) S = ENNReal.ofReal (2 * w) := by
    rw [Real.volume_Icc, show y + w - (y - w) = 2 * w by ring]
  have hmass : rowLaw μ (fixedTruthLeftRows S) ≤ ENNReal.ofReal ((2 * C) * w) := by
    rw [fixed_truth_replacement_left_mass hμ hS, densityOn, withDensity_apply _ hS,
      Measure.restrict_restrict hS]
    calc
      _ ≤ ∫⁻ _ in S ∩ Ioo (0 : ℝ) 1, ENNReal.ofReal C ∂volume :=
        lintegral_mono_ae ((ae_restrict_mem (μ := volume) hT).mono fun x hx => by
          have hnorm : |s₀ x * x| ≤ K := by
            simpa only [Real.norm_eq_abs] using hK x (Ioo_subset_Icc_self hx.2)
          exact ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans (hnorm.trans (le_max_right _ _))))
      _ ≤ ENNReal.ofReal C * (volume : Measure ℝ) S := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_mul_left' (measure_mono inter_subset_left) _
      _ = _ := by rw [hV, ← ENNReal.ofReal_mul hC.le]; congr 1; ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Uniform comparison of all fitting events for the actual marked data.
Its right-hand side uses only the donor mass and the mass of the zone. -/
theorem fixed_truth_replacement_model_events {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y)
    {Z : Set ℝ} (hZ : MeasurableSet Z) {θ : ℝ} (hθ : 0 ≤ θ)
    (n : ℕ) {A : Set (Rows Cell n)} (hA : MeasurableSet A) :
    let P := rowLaw μ
    let R := fixedTruthRightRows
    let L := fixedTruthLeftRows Z
    let rate := θ / P.real R * P.real L
    rate ≤ 1 → |(mixedSamples μ n).real A -
      (Measure.pi fun _ : Fin n => fixedTruthModified P R L (ENNReal.ofReal θ)).real A| ≤
        2 * √((n : ℝ) * (rate^2 * P.real R + θ^2 * P.real L)) := by
  intro P R L rate hrate
  obtain ⟨_, _, _, hε, _, _, hrow⟩ := fixed_truth_translation_one_row_hellinger hμ hy h₀ h₁
  obtain ⟨_, _, _, _, p, _, hp, _, hnn, hP, _, _⟩ := hrow 0 (by simpa using hε.le)
  obtain ⟨p', hp', hp'₀, hpp⟩ := measurable_nonnegative_version hp (hnn.mono fun _ h => h.1)
  let ν := fixedTruthMarkedVolume
  letI : IsFiniteMeasure ν := ⟨fixed_truth_marked_volume_le.trans_lt (by norm_num)⟩
  letI : IsProbabilityMeasure (rowLaw μ) := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  have hLaw : rowLaw μ = ν.withDensity (ENNReal.ofReal ∘ p') :=
    hP.trans (withDensity_congr_ae (hpp.mono fun _ h => congrArg ENNReal.ofReal h))
  letI : IsProbabilityMeasure (ν.withDensity (ENNReal.ofReal ∘ p')) := hLaw ▸ inferInstance
  have he := fixed_truth_replacement_event_bound ν hp' hp'₀ measurableSet_fixedTruthRightRows
    (measurableSet_fixedTruthLeftRows hZ) (disjoint_fixedTruthRightRows_leftRows Z) hθ n hA
  rw [← hLaw] at he
  exact he (fixed_truth_replacement_right_pos hμ) hrate

/-- A row is inserted into `S` with probability `θ` times its original
left-mark mass, for each measurable `S` inside the chosen zone. -/
theorem fixed_truth_replacement_model_insertion {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {S Z : Set ℝ}
    (hS : MeasurableSet S) (hSZ : S ⊆ Z) (θ : ℝ≥0∞) :
    fixedTruthReplacement (rowLaw μ) fixedTruthRightRows (fixedTruthLeftRows Z) θ
      (fixedTruthRightRows ×ˢ fixedTruthLeftRows S) =
        θ * densityOn (Ioo 0 1) (fun x => s₀ x * x) S := by
  letI : IsProbabilityMeasure (rowLaw μ) := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  have hpos := fixed_truth_replacement_right_pos hμ
  have hR : rowLaw μ fixedTruthRightRows ≠ 0 := fun hz => by simp [measureReal_def, hz] at hpos
  rw [fixed_truth_replacement_insertion (rowLaw μ) (Z := fixedTruthLeftRows Z)
    measurableSet_fixedTruthRightRows
    (measurableSet_fixedTruthLeftRows hS) hR (disjoint_fixedTruthRightRows_leftRows S)
    (image_mono hSZ), fixed_truth_replacement_left_mass hμ hS]

/-- At the paper's radius and tilt, the Hellinger budget before taking its
square root is `K² (log n)^(-1/6)`. -/
theorem fixed_truth_replacement_scale {n : ℕ} (hn : 1 < (n : ℝ)) (K : ℝ) :
    (n : ℝ) * (K / logScale n)^2 * (cubeRate n * Real.log n^(1/2 : ℝ)) =
      K^2 * Real.log n^(-(1/6) : ℝ) := by
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn
  have hL := Real.log_pos hn
  rw [logScale, div_eq_mul_inv, ← Real.rpow_neg (mul_nonneg hn₀.le hL.le),
    Real.mul_rpow hn₀.le hL.le, cubeRate]
  calc
    _ = K^2 * (((n : ℝ) ^ (1 : ℝ)) *
        (((n : ℝ) ^ (-(1/3) : ℝ)) * ((n : ℝ) ^ (-(1/3) : ℝ)) * ((n : ℝ) ^ (-(1/3) : ℝ)))) *
        ((Real.log n ^ (-(1/3) : ℝ)) * (Real.log n ^ (-(1/3) : ℝ)) *
          (Real.log n ^ (1/2 : ℝ))) := by rw [Real.rpow_one]; ring
    _ = _ := by
      rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀,
        ← Real.rpow_add hL, ← Real.rpow_add hL]
      norm_num

/-- For fixed tilt constant the two sample laws approach each other
uniformly over measurable events. -/
theorem eventual_fixed_truth_replacement_model_events {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y) {K ε : ℝ}
    (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Set (Rows Cell n), MeasurableSet A →
      let w := cubeRate n * Real.log n^(1/2 : ℝ)
      let Z := fixedTruthLeftRows (Icc (y-w) (y+w))
      let θ := K / logScale n
      |(mixedSamples μ n).real A - (Measure.pi fun _ : Fin n =>
        fixedTruthModified (rowLaw μ) fixedTruthRightRows Z (ENNReal.ofReal θ)).real A| ≤ ε := by
  obtain ⟨C, hC, hmass⟩ := fixed_truth_replacement_zone_mass hμ
  let P := rowLaw μ
  let pR := P.real fixedTruthRightRows
  have hpR : 0 < pR := fixed_truth_replacement_right_pos hμ
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hN
  have hScale : Tendsto logScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3 : ℝ))).comp (hN.atTop_mul_atTop₀ hL)
  let B := (1 + 1 / pR) * C
  have hB : 0 < B := by dsimp [B]; positivity
  have hLimit : Tendsto (fun n : ℕ => B * K^2 * Real.log n^(-(1/6) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/6)).comp hL).const_mul (B * K^2))
  filter_upwards [hN.eventually_gt_atTop 1, hScale.eventually_ge_atTop (K / pR),
    hLimit.eventually (gt_mem_nhds (show 0 < (ε/2)^2 by positivity))] with n hn hScaleN hsmall A hA
  let w := cubeRate n * Real.log n^(1/2 : ℝ)
  let Z := fixedTruthLeftRows (Icc (y-w) (y+w))
  let θ := K / logScale n
  let pZ := P.real Z
  let rate := θ / pR * pZ
  have hn₀ := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  have hscale₀ : 0 < logScale n := Real.rpow_pos_of_pos (mul_pos hn₀ hlog) _
  have hθ : 0 ≤ θ := div_nonneg hK hscale₀.le
  have hθR : θ ≤ pR := by
    apply (div_le_iff₀ hscale₀).mpr
    simpa [mul_comm] using (div_le_iff₀ hpR).mp hScaleN
  have hpZ₀ : 0 ≤ pZ := ENNReal.toReal_nonneg
  have hpZ₁ : pZ ≤ 1 := by
    change (P Z).toReal ≤ 1
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : P Z ≤ 1)
  have hrate : rate ≤ 1 := by
    calc
      _ ≤ θ / pR * 1 := mul_le_mul_of_nonneg_left hpZ₁ (div_nonneg hθ hpR.le)
      _ ≤ 1 := by rw [mul_one]; exact (div_le_one hpR).mpr hθR
  have hw : 0 ≤ w := mul_nonneg (Real.rpow_nonneg hn₀.le _) (Real.rpow_nonneg hlog.le _)
  have hzw : pZ ≤ C*w := hmass y w hw
  have hquad : rate^2 * pR = (θ^2 / pR) * pZ^2 := by dsimp [rate]; field_simp; ring
  have hbudget : rate^2 * pR + θ^2 * pZ ≤ B * θ^2 * w := by
    have hsquare : pZ^2 ≤ pZ := by nlinarith [mul_nonneg hpZ₀ (sub_nonneg.mpr hpZ₁)]
    calc
      _ ≤ (θ^2 / pR + θ^2) * pZ := by
        rw [hquad, add_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hsquare (by positivity)) _
      _ ≤ (θ^2 / pR + θ^2) * (C*w) := mul_le_mul_of_nonneg_left hzw (by positivity)
      _ = _ := by dsimp [B]; ring
  have he := fixed_truth_replacement_model_events hμ hy h₀ h₁
    (Z := Icc (y-w) (y+w)) measurableSet_Icc hθ n hA hrate
  refine he.trans ?_
  have hbound : (n : ℝ) * (rate^2 * pR + θ^2 * pZ) ≤ (ε/2)^2 := by
    calc
      _ ≤ B * ((n : ℝ) * θ^2 * w) := by
        calc
          _ ≤ (n : ℝ) * (B * θ^2 * w) := mul_le_mul_of_nonneg_left hbudget hn₀.le
          _ = _ := by ring
      _ = B * K^2 * Real.log n^(-(1/6) : ℝ) := by
        rw [fixed_truth_replacement_scale hn K]; ring
      _ ≤ _ := le_of_lt hsmall
  have hb := (Real.sqrt_le_left (show 0 ≤ ε/2 by positivity)).mpr hbound
  linarith

#print axioms fixed_truth_replacement_left_mass
#print axioms fixed_truth_replacement_right_mass
#print axioms fixed_truth_replacement_right_pos
#print axioms fixed_truth_replacement_zone_mass
#print axioms fixed_truth_replacement_model_events
#print axioms fixed_truth_replacement_model_insertion
#print axioms fixed_truth_replacement_scale
#print axioms eventual_fixed_truth_replacement_model_events

end GW.LEANFULLB
