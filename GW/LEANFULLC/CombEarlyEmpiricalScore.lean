import GW.LEANFULLC.CombEarlyRectangles
import GW.LEANFULLC.CombEarlyScoreDiscrepancy

/-! Comparison of the weighted early score with its population value. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private empirical empirical_integral from GW.LEANC3.Score
open private measurable_combEarlyTagged from GW.LEANFULLC.CombEarlyRectangles

noncomputable section

def combEarlyMark (D : CombDesign) (j : ℕ) (i : Fin 3) : Set Observation :=
  {o | o.2 = i ∧ (visitPair o.1).2 ∈ combCurrentEarly D j}

theorem measurableSet_combEarlyMark (D : CombDesign) (j : ℕ) (i : Fin 3) :
    MeasurableSet (combEarlyMark D j i) := by
  have h := (measurable_combEarlyTagged D j).fst (measurableSet_singleton (combEarlyStageTag i))
  exact h.congr (Set.ext fun o => by simpa only [mem_preimage, mem_singleton_iff] using
    (comb_early_stage_tag_iff D j o i))

def combEarlyWeightedScore (D : CombDesign) (j : ℕ) (F : ℝ → ℝ) (o : Observation) : ℝ :=
  (combEarlyMark D j 1).indicator
    (fun o => (1-F (visitPair o.1).2)/(F (visitPair o.1).2-F (visitPair o.1).1)) o -
  (combEarlyMark D j 2).indicator (fun _ => 1) o

private theorem earlyEmpirical_ae {n : ℕ} (w : Sample n) {p : Observation → Prop}
    (h : ∀ i, p (w i)) : ∀ᵐ o ∂empirical w, p o := by
  rw [empirical, ae_iff]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
  have hz (i : Fin n) : Measure.dirac (w i) {o | ¬p o} = 0 :=
    measure_mono_null (fun o ho => show o ∈ {(w i)}ᶜ from
      fun he => ho (mem_singleton_iff.1 he ▸ h i)) (by
        rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
        simp)
  simp [hz]

set_option maxHeartbeats 600000 in
theorem comb_early_weighted_empirical_discrepancy :
    ∃ C > (0:ℝ), ∀ (D : CombDesign) (j : ℕ)
      (ν : Measure Observation) [IsFiniteMeasure ν] {n : ℕ} {w : Sample n}
      {F : ℝ → ℝ} (_ : ValidCDF F) (_ : 0 < n) {B : ℝ} (_ : 0 ≤ B),
      let tag := combEarlyTagged D j
      let E := combEarlyMark D j 1
      let X (o : Observation) := F (visitPair o.1).1
      let Y (o : Observation) := F (visitPair o.1).2
      (∀ i, w i ∈ E → X (w i) ≤ 1/2 ∧ 3/4 ≤ Y (w i)) →
      (∀ᵐ o ∂ν, o ∈ E → X o ≤ 1/2 ∧ 3/4 ≤ Y o) →
      (∀ R : LEANEMP2.TaggedRectangle 6,
        |(∑ i, R.event.indicator (fun _ => (1:ℝ)) (tag (w i))) -
          n*(ν.map tag).real R.event| ≤ n*B) →
      |(∑ i, combEarlyWeightedScore D j F (w i))/n -
        ∫ o, combEarlyWeightedScore D j F o ∂ν| ≤ C*B := by
  classical
  obtain ⟨A,hA,hdisc⟩ := comb_early_score_discrepancy
  refine ⟨A+1,by positivity,?_⟩
  intro D j ν _ n w F hF hn B hB tag E X Y hs hν hcount
  let η := empirical w
  let G := combEarlyMark D j 2
  have hE : MeasurableSet E := measurableSet_combEarlyMark D j 1
  have hG : MeasurableSet G := measurableSet_combEarlyMark D j 2
  have hη : ∀ᵐ o ∂η, o ∈ E → X o ≤ 1/2 ∧ 3/4 ≤ Y o := earlyEmpirical_ae w hs
  have ht := measurable_combEarlyTagged D j
  have hv : Measurable (fun o : Observation => visitPair o.1) :=
    visitPair_embedding.measurable.comp measurable_fst
  have hX : Measurable X := hF.1.measurable.comp hv.fst
  have hY : Measurable Y := hF.1.measurable.comp hv.snd
  have hX01 (o : Observation) : X o ∈ Icc 0 1 := hF.2 _ (o.1.property.2 0)
  have hY01 (o : Observation) : Y o ∈ Icc 0 1 := hF.2 _ (o.1.property.2 1)
  have hr (R : LEANEMP2.TaggedRectangle 6) :
      |η.real (tag ⁻¹' R.event)-ν.real (tag ⁻¹' R.event)| ≤ B := by
    have hR : MeasurableSet R.event := (measurableSet_singleton _).prod R.measurable_region
    let S := tag ⁻¹' R.event
    have hs' : MeasurableSet S := ht hR
    have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
    have hpop : (ν.map tag).real R.event = ν.real S := by
      simp only [Measure.real, Measure.map_apply (show Measurable tag from ht) hR, S]
    have hη' : η.real S = (∑ i, S.indicator (fun _ => (1:ℝ)) (w i))/n := by
      rw [← empirical_integral, integral_indicator hs', setIntegral_const, smul_eq_mul, mul_one]
    change |η.real S-ν.real S| ≤ B
    rw [hη', ← hpop, div_sub' hn'.ne', abs_div, abs_of_pos hn']
    apply (div_le_iff₀ hn').2
    simpa only [S, Set.indicator, mem_preimage, mul_comm B] using hcount R
  have hthreshold (i : Fin 3) (t u : ℝ) :
      let S := {o | t ≤ X o ∧ u ≤ Y o}
      |(η.restrict (combEarlyMark D j i)).real S -
        (ν.restrict (combEarlyMark D j i)).real S| ≤ B := by
    intro S
    have hS : MeasurableSet S :=
      (measurableSet_le measurable_const hX).inter (measurableSet_le measurable_const hY)
    obtain ⟨R,hR⟩ := comb_early_fitted_threshold_rectangle D j i hF.1 t u
    have he : tag ⁻¹' R.event = S ∩ combEarlyMark D j i := by
      ext o
      exact (hR o).trans and_comm
    simpa only [Measure.real, Measure.restrict_apply hS, he] using hr R
  have hsη : ∀ᵐ o ∂η.restrict E, X o ≤ 1/2 ∧ 3/4 ≤ Y o := (ae_restrict_iff' hE).2 hη
  have hsν : ∀ᵐ o ∂ν.restrict E, X o ≤ 1/2 ∧ 3/4 ≤ Y o := (ae_restrict_iff' hE).2 hν
  let f (o : Observation) := (1-Y o)/(Y o-X o)
  have hf : Measurable f := (measurable_const.sub hY).div (hY.sub hX)
  have hI (κ : Measure Observation) [IsFiniteMeasure κ]
      (hsep : ∀ᵐ o ∂κ, X o ≤ 1/2 ∧ 3/4 ≤ Y o) : Integrable f κ := by
    refine (integrable_const (4:ℝ)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [hsep] with o ho
    have hd : 0 < Y o-X o := by linarith only [ho.1,ho.2]
    have hp : 0 ≤ 1-Y o := sub_nonneg.2 (hY01 o).2
    rw [Real.norm_eq_abs,show f o = (1-Y o)/(Y o-X o) from rfl,
      abs_of_nonneg (div_nonneg hp hd.le), (div_le_iff₀ hd)]
    linarith only [ho.1,ho.2,(hY01 o).1]
  have hmiddle := hdisc (η.restrict E) (ν.restrict E) hX hY hX01 hY01 hsη hsν hB (hthreshold 1)
  have hright : |η.real G-ν.real G| ≤ B := by
    have he : {o | (0:ℝ) ≤ X o ∧ 0 ≤ Y o} = univ := by
      ext o
      simp [(hX01 o).1,(hY01 o).1]
    simpa only [he,Measure.real,Measure.restrict_apply_univ] using hthreshold 2 0 0
  have hconvert (κ : Measure Observation) [IsFiniteMeasure κ]
      (hsep : ∀ᵐ o ∂κ.restrict E, X o ≤ 1/2 ∧ 3/4 ≤ Y o) :
      (∫ o, combEarlyWeightedScore D j F o ∂κ) = (∫ o in E, f o ∂κ)-κ.real G := by
    change (∫ o, E.indicator f o-G.indicator (fun _ => 1) o ∂κ) = _
    rw [integral_sub ((integrable_indicator_iff hE).2 (hI _ hsep))
      ((integrable_const _).indicator hG), integral_indicator hE,
      integral_indicator hG, setIntegral_const, smul_eq_mul, mul_one]
  rw [← empirical_integral, hconvert η hsη, hconvert ν hsν,
    show (∫ o in E, f o ∂η)-η.real G-((∫ o in E, f o ∂ν)-ν.real G) =
      ((∫ o in E, f o ∂η)-(∫ o in E, f o ∂ν))-(η.real G-ν.real G) by ring]
  exact (abs_sub _ _).trans ((add_le_add hmiddle hright).trans_eq (by ring))

#print axioms comb_early_weighted_empirical_discrepancy

end

end GW.LEANFULLC
