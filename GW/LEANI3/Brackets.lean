import GW.LEANCEX2.Design
import GW.LEANPRE.Brackets
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! Squared midpoint-root bracket width on the positive-gap stripe, integrated
against the actual inspection law. The two coordinate brackets can be
chosen independently under their respective marginals. -/

open Filter MeasureTheory Set
open scoped ENNReal
open GW.LEANCEX GW.LEANCEX2 GW.LEANPRE

namespace GW.LEANI3

private theorem stripe_ae_gap : ∀ᵐ p ∂explicitStripe, (1 / 3 : ℝ) ≤ p.2 - p.1 := by
  rw [ae_iff]
  change (volume.prod volume).withDensity (fun p => ENNReal.ofReal (stripeDensity p))
    {p | ¬(1 / 3 : ℝ) ≤ p.2 - p.1} = 0
  have hs : MeasurableSet {p : ℝ × ℝ | ¬(1 / 3 : ℝ) ≤ p.2 - p.1} :=
    (measurableSet_le measurable_const (measurable_snd.sub measurable_fst)).compl
  rw [withDensity_apply _ hs]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_mem (μ := volume.prod volume) hs] with p hp
  have hzero : stripeDensity p = 0 := by
    by_contra hn
    exact hp (stripe_support hn).2.1.le
  simp [hzero]

/-- Both endpoint brackets may use their own design marginal. The result controls
the integrated squared width of the middle-mark midpoint-root bracket. -/
theorem stripe_middle_l2_bracket {F lt ut lu uu : ℝ → ℝ} (hF : Monotone F)
    (hlt : Measurable lt) (hut : Measurable ut) (hlu : Measurable lu) (huu : Measurable uu)
    (ht : ∀ᵐ t ∂explicitStripe.map Prod.fst, lt t ≤ F t ∧ F t ≤ ut t)
    (hu : ∀ᵐ u ∂explicitStripe.map Prod.snd, lu u ≤ F u ∧ F u ≤ uu u) :
    (∀ᵐ p ∂explicitStripe,
      midpointRoot (max 0 (lu p.2 - ut p.1)) (p.2 - p.1) ≤
        midpointRoot (F p.2 - F p.1) (p.2 - p.1) ∧
      midpointRoot (F p.2 - F p.1) (p.2 - p.1) ≤
        midpointRoot (uu p.2 - lt p.1) (p.2 - p.1)) ∧
    (∫⁻ p, ENNReal.ofReal ((midpointRoot (uu p.2 - lt p.1) (p.2 - p.1) -
      midpointRoot (max 0 (lu p.2 - ut p.1)) (p.2 - p.1)) ^ 2) ∂explicitStripe) ≤
      6 * ((∫⁻ t, ENNReal.ofReal ((ut t - lt t) ^ 2) ∂explicitStripe.map Prod.fst) +
        ∫⁻ u, ENNReal.ofReal ((uu u - lu u) ^ 2) ∂explicitStripe.map Prod.snd) := by
  let a : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((ut t - lt t) ^ 2)
  let b : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal ((uu u - lu u) ^ 2)
  have ha : Measurable a := ((hut.sub hlt).pow_const 2).ennreal_ofReal
  have hb : Measurable b := ((huu.sub hlu).pow_const 2).ennreal_ofReal
  have hBounds := (ae_map_iff measurable_fst.aemeasurable
    ((measurableSet_le hlt hF.measurable).inter (measurableSet_le hF.measurable hut))).mp ht
  have hBounds' := (ae_map_iff measurable_snd.aemeasurable
    ((measurableSet_le hlu hF.measurable).inter (measurableSet_le hF.measurable huu))).mp hu
  have hlocal : ∀ᵐ p ∂explicitStripe,
      let lo := midpointRoot (max 0 (lu p.2 - ut p.1)) (p.2 - p.1)
      let hi := midpointRoot (uu p.2 - lt p.1) (p.2 - p.1)
      let mid := midpointRoot (F p.2 - F p.1) (p.2 - p.1)
      (lo ≤ mid ∧ mid ≤ hi) ∧ ENNReal.ofReal ((hi - lo) ^ 2) ≤ 6 * (a p.1 + b p.2) := by
    filter_upwards [stripe_ae_gap, hBounds, hBounds'] with p hp h₁ h₂
    have hd : 0 < p.2 - p.1 := lt_of_lt_of_le (by norm_num) hp
    obtain ⟨hl, hh, hw⟩ := middle_midpoint_bracket h₁.1 h₁.2 h₂.1 h₂.2
      (hF (sub_pos.mp hd).le) hd
    refine ⟨⟨hl, hh⟩, ?_⟩
    let x := ut p.1 - lt p.1
    let y := uu p.2 - lu p.2
    have hwidth : (x + y) ^ 2 / (p.2 - p.1) ≤ 6 * (x ^ 2 + y ^ 2) := by
      apply (div_le_iff₀ hd).2
      have hh := mul_le_mul_of_nonneg_left hp
        (show 0 ≤ 6 * (x ^ 2 + y ^ 2) by positivity)
      nlinarith [sq_nonneg (x - y)]
    have hw' := ENNReal.ofReal_le_ofReal ((hw.trans (min_le_right _ _)).trans hwidth)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at hw'
    simpa [a, b, x, y] using hw'
  refine ⟨hlocal.mono (fun _ h => h.1), ?_⟩
  change _ ≤ 6 * ((∫⁻ t, a t ∂explicitStripe.map Prod.fst) +
    ∫⁻ u, b u ∂explicitStripe.map Prod.snd)
  rw [lintegral_map ha measurable_fst, lintegral_map hb measurable_snd,
    ← lintegral_add_left (f := fun p : ℝ × ℝ => a p.1) (ha.comp measurable_fst),
    ← lintegral_const_mul (f := fun p : ℝ × ℝ => a p.1 + b p.2) _
      ((ha.comp measurable_fst).add (hb.comp measurable_snd))]
  exact lintegral_mono_ae (hlocal.mono fun _ h => h.2)

/-- Integrating the small-gap and large-gap slice estimates yields the logarithmic
factor for the baseline component. The bracket construction and coordinate
change are independent of this integration step. -/
theorem middle_gap_integral_le (H : ℝ → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hH : IntervalIntegrable H volume 0 1)
    (hsmall : ∀ d ∈ Icc 0 ε, H d ≤ 2 * ε)
    (hlarge : ∀ d ∈ Icc ε 1, H d ≤ 4 * ε ^ 2 * d⁻¹) :
    (∫ d in (0 : ℝ)..1, H d) ≤ ε ^ 2 * (2 + 4 * Real.log (1 / ε)) := by
  have hInt₀ := hH.mono_set (by
    rw [uIcc_of_le hε.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_right hε₁)
  have hInt₁ := hH.mono_set (by
    rw [uIcc_of_le hε₁, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_left hε.le)
  have hInv : ContinuousOn (fun d : ℝ => d⁻¹) (uIcc ε 1) := by
    apply continuousOn_id.inv₀
    rw [uIcc_of_le hε₁]
    exact fun d hd => (hε.trans_le hd.1).ne'
  have hs := intervalIntegral.integral_mono_on hε.le hInt₀
    (intervalIntegrable_const (c := 2 * ε)) hsmall
  have hl := intervalIntegral.integral_mono_on hε₁ hInt₁
    (hInv.intervalIntegrable.const_mul (4 * ε ^ 2)) hlarge
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε (by norm_num :
    (0 : ℝ) < 1)] at hl
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt₀ hInt₁]
  calc
    _ ≤ (∫ d in (0 : ℝ)..ε, (2 * ε : ℝ)) + 4 * ε ^ 2 * Real.log (1 / ε) := add_le_add hs hl
    _ = _ := by simp [intervalIntegral.integral_const]; ring

private theorem endpoints_slice_integral_le (f : ℝ → ℝ) {d : ℝ}
    (hd : d ∈ Icc 0 1) (hf : IntervalIntegrable f volume 0 1)
    (hn : ∀ t ∈ Icc 0 1, 0 ≤ f t) :
    (∫ t in (0 : ℝ)..(1 - d), f t) + (∫ t in (0 : ℝ)..(1 - d), f (t + d)) ≤
      2 * ∫ t in (0 : ℝ)..1, f t := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact hn t ⟨ht.1.le, ht.2⟩
  have ha := intervalIntegral.integral_mono_interval (μ := volume) le_rfl
    (show 0 ≤ 1 - d by linarith [hd.2]) (show 1 - d ≤ 1 by linarith [hd.1]) hnonneg hf
  rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
  have hb := intervalIntegral.integral_mono_interval (μ := volume) hd.1 hd.2 le_rfl hnonneg hf
  linarith

/-- The baseline midpoint-root width in gap coordinates, from first and
second marginal moments of the endpoint bracket width. -/
theorem base_middle_gap_width_le (W : ℝ → ℝ → ℝ) (Δ : ℝ → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hΔ : ∀ t ∈ Icc 0 1, 0 ≤ Δ t)
    (hD₁ : IntervalIntegrable Δ volume 0 1)
    (hD₂ : IntervalIntegrable (fun t => Δ t ^ 2) volume 0 1)
    (hL₁ : (∫ t in (0 : ℝ)..1, Δ t) ≤ ε) (hL₂ : (∫ t in (0 : ℝ)..1, Δ t ^ 2) ≤ ε ^ 2)
    (hInt : ∀ d ∈ Icc 0 1, IntervalIntegrable (W d) volume 0 (1 - d))
    (hOuter : IntervalIntegrable (fun d => ∫ t in (0 : ℝ)..(1 - d), W d t) volume 0 1)
    (hlinear : ∀ d ∈ Icc 0 1, ∀ t ∈ Icc 0 (1 - d), W d t ≤ Δ t + Δ (t + d))
    (hquadratic : ∀ d ∈ Ioc 0 1, ∀ t ∈ Icc 0 (1 - d),
      W d t ≤ (Δ t + Δ (t + d)) ^ 2 / d) :
    (∫ d in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - d), W d t) ≤ ε ^ 2 * (2 + 4 * Real.log (1 / ε)) := by
  have hoffset (f : ℝ → ℝ) {d : ℝ} (hd : d ∈ Icc 0 1)
      (hf : IntervalIntegrable f volume 0 1) :
      IntervalIntegrable f volume 0 (1 - d) ∧
        IntervalIntegrable (fun t => f (t + d)) volume 0 (1 - d) := by
    have h : 0 ≤ 1 - d := sub_nonneg.mpr hd.2
    constructor
    · apply hf.mono_set
      rw [uIcc_of_le h, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right (by linarith [hd.1])
    · have hsub : IntervalIntegrable f volume d 1 := hf.mono_set (by
        rw [uIcc_of_le hd.2, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_left hd.1)
      simpa only [sub_self] using hsub.comp_add_right d
  apply middle_gap_integral_le _ hε hε₁ hOuter
  · intro d hd
    have hd' : d ∈ Icc (0 : ℝ) 1 := ⟨hd.1, hd.2.trans hε₁⟩
    obtain ⟨ha, hb⟩ := hoffset Δ hd' hD₁
    calc
      _ ≤ ∫ t in (0 : ℝ)..(1 - d), (Δ t + Δ (t + d)) :=
        intervalIntegral.integral_mono_on (sub_nonneg.mpr hd'.2) (hInt d hd')
          (ha.add hb) (hlinear d hd')
      _ ≤ 2 * ε := by
        rw [intervalIntegral.integral_add ha hb]
        linarith [endpoints_slice_integral_le Δ hd' hD₁ hΔ]
  · intro d hd
    have hd₀ : 0 < d := hε.trans_le hd.1
    have hd' : d ∈ Icc (0 : ℝ) 1 := ⟨hd₀.le, hd.2⟩
    obtain ⟨ha, hb⟩ := hoffset (fun t => Δ t ^ 2) hd' hD₂
    calc
      _ ≤ ∫ t in (0 : ℝ)..(1 - d), (2 * d⁻¹) * (Δ t ^ 2 + Δ (t + d) ^ 2) := by
        apply intervalIntegral.integral_mono_on (sub_nonneg.mpr hd.2) (hInt d hd')
          ((ha.add hb).const_mul _)
        intro t ht
        refine (hquadratic d ⟨hd₀, hd.2⟩ t ht).trans ?_
        rw [div_eq_mul_inv]
        calc
          _ ≤ (2 * (Δ t ^ 2 + Δ (t + d) ^ 2)) * d⁻¹ :=
            mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Δ t - Δ (t + d))])
              (inv_nonneg.mpr hd₀.le)
          _ = _ := by ring
      _ ≤ 4 * ε ^ 2 * d⁻¹ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ha hb]
        have h := endpoints_slice_integral_le (fun t => Δ t ^ 2) hd' hD₂
          (fun t _ => sq_nonneg (Δ t))
        calc
          _ ≤ (2 * d⁻¹) * (2 * ε ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring

/-- The baseline ordered triangle becomes an integral over the gap followed
by location. This connects the sliced width calculation to the baseline law. -/
theorem triangle_integral_in_gap_coordinates (f : ℝ × ℝ → ℝ)
    (hf : Integrable f triangleMeasure) :
    (∫ p, f p ∂triangleMeasure) =
      ∫ d in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - d), f (t, t + d) := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).trans (MeasurableEquiv.shearAddRight ℝ)
  have he : ∀ z, e z = (z.2, z.2 + z.1) := fun _ => rfl
  have hp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_add_swap volume volume
  have hs : MeasurableSet triangle :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  let g := triangle.indicator f ∘ e
  have hg : Integrable g (volume.prod volume) :=
    (hp.integrable_comp_emb e.measurableEmbedding).2 ((integrable_indicator_iff hs).2 hf)
  have hsection : ∀ d : ℝ,
      (fun t => g (d, t)) =
        (Ioo 0 1).indicator (fun d => (Ioo 0 (1 - d)).indicator
          (fun t => f (t, t + d))) d := by
    intro d
    funext t
    have hmem : e (d, t) ∈ triangle ↔ d ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo 0 (1 - d) := by
      rw [he]
      change (0 < t ∧ t < t + d ∧ t + d < 1) ↔ (0 < d ∧ d < 1) ∧ (0 < t ∧ t < 1 - d)
      constructor
      · rintro ⟨ht, hd, hu⟩
        exact ⟨⟨by linarith, by linarith⟩, ht, by linarith⟩
      · rintro ⟨⟨hd, _⟩, ht, hu⟩
        exact ⟨ht, by linarith, by linarith⟩
    rw [he] at hmem
    by_cases hd : d ∈ Ioo (0 : ℝ) 1 <;> by_cases ht : t ∈ Ioo 0 (1 - d) <;>
      simp [g, hmem, hd, ht, he]
  have hrewrite (d : ℝ) :
      (∫ t, g (d, t)) =
        (Ioo 0 1).indicator (fun d => ∫ t in (0 : ℝ)..(1 - d), f (t, t + d)) d := by
    rw [hsection]
    by_cases hd : d ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hd, indicator_of_mem hd, integral_indicator measurableSet_Ioo,
        intervalIntegral.integral_of_le (sub_nonneg.mpr hd.2.le), integral_Ioc_eq_integral_Ioo]
    · rw [indicator_of_not_mem hd, indicator_of_not_mem hd]
      exact integral_zero _ _
  rw [triangleMeasure, ← integral_indicator hs, ← hp.integral_comp' _,
    show (fun p => triangle.indicator f (e p)) = g by rfl, integral_prod _ hg]
  simp_rw [hrewrite]
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]

#print axioms stripe_middle_l2_bracket
#print axioms middle_gap_integral_le
#print axioms base_middle_gap_width_le
#print axioms triangle_integral_in_gap_coordinates

end GW.LEANI3
