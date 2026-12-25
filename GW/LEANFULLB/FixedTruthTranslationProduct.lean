import GW.LEANFULLB.FixedTruthProductHellinger
import GW.LEANFULLB.FixedTruthTranslationHellinger

/-! The sample event bound for the forward translation in S15.4. -/

open Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace GW.LEANFULLB

open LEANMIX (Cell Design cellBase cellMass reduced_mass_univ validCDF_id)

private theorem measurable_nonnegative_version {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {p : X → ℝ} (hp : AEMeasurable p ν) (hp₀ : ∀ᵐ x ∂ν, 0 ≤ p x) :
    ∃ f : X → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ p =ᵐ[ν] f := by
  refine ⟨fun x => max 0 (hp.mk p x), measurable_const.max hp.measurable_mk,
    fun _ => le_max_left _ _, ?_⟩
  filter_upwards [hp.ae_eq_mk, hp₀] with x hx hx₀
  rw [← hx, max_eq_right hx₀]

private theorem sample_translation_inverse {n : ℕ} (ψ : ℝ ≃o ℝ) :
    (fun row : Rows Cell n => mapOccupiedCoords ψ ∘ row) ∘
      (fun row : Rows Cell n => mapOccupiedCoords ψ.symm ∘ row) = id := by
  funext row i
  change mapOccupiedCoords ψ (mapOccupiedCoords ψ.symm (row i)) = row i
  rcases row i with x | ⟨p | x⟩
  · simp [mapOccupiedCoords]
  · obtain ⟨x, y⟩ := p
    simp [mapOccupiedCoords]
  · simp [mapOccupiedCoords]

/-- There is one forward coordinate shift for each sufficiently small
displacement. On every measurable sample event its probability differs
from the original by at most a constant times `√n * |σ|`. -/
theorem fixed_truth_translation_forward_events {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y) :
    ∃ r > 0, ∃ ε > 0, ∃ C > 0, ∀ σ : ℝ, |σ| ≤ ε →
      ∃ ψ : ℝ ≃o ℝ, ψ 0 = 0 ∧ ψ 1 = 1 ∧ (∀ x, dist x y ≤ r → ψ x = x + σ) ∧
        ∀ (n : ℕ) (S : Set (Rows Cell n)), MeasurableSet S →
          |(mixedSamples μ n).real S -
            ((mixedSamples μ n).map (fun row => mapOccupiedCoords ψ ∘ row)).real S| ≤
            C * √(n : ℝ) * |σ| := by
  obtain ⟨r, hr, ε, hε, K, hK, hrow⟩ := fixed_truth_translation_one_row_hellinger hμ hy h₀ h₁
  refine ⟨r, hr, ε, hε, 2 * √K, by positivity, fun σ hσ => ?_⟩
  obtain ⟨ψ, hz, hone, hshift, p, q, hp, hq, hnn, hRp, hRq, hH⟩ := hrow σ hσ
  let R := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  let ν := fixedTruthMarkedVolume
  letI : IsFiniteMeasure ν := ⟨fixed_truth_marked_volume_le.trans_lt (by norm_num)⟩
  letI : IsProbabilityMeasure R := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  have hb := measurable_mapOccupiedCoords ψ.symm.continuous.measurable
  have hf := measurable_mapOccupiedCoords ψ.continuous.measurable
  letI : IsProbabilityMeasure (R.map (mapOccupiedCoords ψ.symm)) :=
    isProbabilityMeasure_map hb.aemeasurable
  obtain ⟨p', hp', hpn, hpp⟩ := measurable_nonnegative_version hp (hnn.mono fun _ h => h.1)
  obtain ⟨q', hq', hqn, hqq⟩ := measurable_nonnegative_version hq (hnn.mono fun _ h => h.2)
  have hP : R = ν.withDensity (ENNReal.ofReal ∘ p') :=
    hRp.trans (withDensity_congr_ae (hpp.mono fun _ h => congrArg ENNReal.ofReal h))
  have hQ : R.map (mapOccupiedCoords ψ.symm) = ν.withDensity (ENNReal.ofReal ∘ q') :=
    hRq.trans (withDensity_congr_ae (hqq.mono fun _ h => congrArg ENNReal.ofReal h))
  letI : IsProbabilityMeasure (ν.withDensity (ENNReal.ofReal ∘ p')) := hP ▸ inferInstance
  letI : IsProbabilityMeasure (ν.withDensity (ENNReal.ofReal ∘ q')) := hQ ▸ inferInstance
  have hL : (∫ x, (√(p' x) - √(q' x)) ^ 2 ∂ν) ≤ K * σ ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((hp'.sqrt.sub hq'.sqrt).pow_const _).aestronglyMeasurable]
    have hcongr :
        (∫⁻ x, ENNReal.ofReal ((√(p' x) - √(q' x)) ^ 2) ∂ν) =
          ∫⁻ x, ENNReal.ofReal ((√(p x) - √(q x)) ^ 2) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hpp, hqq] with x hpx hqx
      rw [← hpx, ← hqx]
    rw [hcongr, ← ENNReal.toReal_ofReal (show 0 ≤ K * σ ^ 2 by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (by simpa [ENNReal.toReal_ofReal] using hH)
  refine ⟨ψ, hz, hone, hshift, fun n S hS => ?_⟩
  let A := mixedSamples μ n
  let forward := fun row : Rows Cell n => mapOccupiedCoords ψ ∘ row
  let back := fun row : Rows Cell n => mapOccupiedCoords ψ.symm ∘ row
  let νn := Measure.pi fun _ : Fin n => ν
  let P := fun row : Rows Cell n => ∏ i, p' (row i)
  let Q := fun row : Rows Cell n => ∏ i, q' (row i)
  have hforward : Measurable forward := measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  have hback := measurePreserving_pi (fun _ : Fin n => R) (fun _ => R.map (mapOccupiedCoords ψ.symm))
    (fun _ => ⟨hb, rfl⟩ : ∀ _ : Fin n, MeasurePreserving (mapOccupiedCoords ψ.symm) R
      (R.map (mapOccupiedCoords ψ.symm)))
  have hmap : A.map back = Measure.pi fun _ : Fin n => R.map (mapOccupiedCoords ψ.symm) := hback.map_eq
  have hback_meas : Measurable back := hback.measurable
  have hinv : (A.map back).map forward = A := by
    rw [Measure.map_map hforward hback_meas]
    exact (congrArg (fun f => A.map f) (sample_translation_inverse ψ)).trans Measure.map_id
  obtain ⟨hPn, hQn, hHn⟩ := fixed_truth_product_hellinger ν hp' hq' hpn hqn n
  have hAn : A = νn.withDensity (ENNReal.ofReal ∘ P) := by
    change (Measure.pi fun _ : Fin n => R) = _
    simp_rw [hP]
    exact hPn
  have hBn : A.map back = νn.withDensity (ENNReal.ofReal ∘ Q) := by
    rw [hmap]
    simp_rw [hQ]
    exact hQn
  letI : Fact ((∑' j, μ j univ) = 1) := ⟨hμ.1⟩
  letI : IsProbabilityMeasure A := mixedSamples_probability μ n
  letI : IsProbabilityMeasure (A.map back) := isProbabilityMeasure_map hback.measurable.aemeasurable
  letI : IsProbabilityMeasure (νn.withDensity (ENNReal.ofReal ∘ P)) := hAn ▸ inferInstance
  letI : IsProbabilityMeasure (νn.withDensity (ENNReal.ofReal ∘ Q)) := hBn ▸ inferInstance
  have hPm : Measurable P := Finset.measurable_prod _ fun i _ => hp'.comp (measurable_pi_apply i)
  have hQm : Measurable Q := Finset.measurable_prod _ fun i _ => hq'.comp (measurable_pi_apply i)
  have hE := fixed_truth_hellinger_event_bound νn hPm hQm
    (fun row => Finset.prod_nonneg fun i _ => hpn (row i))
    (fun row => Finset.prod_nonneg fun i _ => hqn (row i)) (hforward hS)
  rw [← hAn, ← hBn] at hE
  have hpush : (A.map forward).real S = A.real (forward ⁻¹' S) := by
    rw [measureReal_def, Measure.map_apply hforward hS, measureReal_def]
  have hpull : A.real S = (A.map back).real (forward ⁻¹' S) := calc
    _ = ((A.map back).map forward).real S := congrArg (fun P : Measure _ => P.real S) hinv.symm
    _ = _ := by rw [measureReal_def, Measure.map_apply hforward hS, measureReal_def]
  change |A.real S - (A.map forward).real S| ≤ _
  rw [hpush, hpull, abs_sub_comm]
  refine hE.trans ?_
  have hR : (∫ x, (√(P x) - √(Q x)) ^ 2 ∂νn) ≤ n * (K * σ ^ 2) :=
    hHn.trans (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _))
  calc
    _ ≤ 2 * √((n : ℝ) * (K * σ ^ 2)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR) (by norm_num)
    _ = _ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul hK.le, Real.sqrt_sq_eq_abs]
      ring

#print axioms fixed_truth_translation_forward_events

end GW.LEANFULLB
