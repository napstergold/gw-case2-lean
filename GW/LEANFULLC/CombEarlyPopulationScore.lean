import GW.LEANFULLC.CombEarlyEmpiricalScore
import GW.LEANFULLC.CombEarlyVisitLaw
import GW.LEANFULLC.CombEarlyExpansion
import GW.LEANFULLC.CombReturnMiddleMeasure

/-! Integrate the early-score expansion against the visit law. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private measurableSet_combCurrentEarly from GW.LEANFULLC.CombEarlyRectangles

noncomputable section

theorem comb_early_pair_ae {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    ∀ᵐ p ∂(combEarlyPeakLaw D).prod (combEarlyStripLaw D j),
      p.1 ∈ Icc (345/1000 : ℝ) (355/1000) ∧
      p.2 ∈ Icc (4/5 : ℝ) (69/80) := by
  let P := combEarlyPeakLaw D
  let Q := combEarlyStripLaw D j
  letI : IsProbabilityMeasure P := ⟨comb_early_peak_law_mass hD⟩
  letI : IsFiniteMeasure Q := ⟨by
    dsimp only [Q]
    rw [comb_early_strip_law_mass hD j]
    exact ENNReal.ofReal_lt_top⟩
  have h₁ : ∀ᵐ x ∂P, x ∈ Icc (345/1000 : ℝ) (355/1000) := by
    have hcopy := hD
    obtain ⟨_,_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,hc,_,_,_⟩ := hcopy
    have hm : Measurable (ENNReal.ofReal ∘ D.peakAt 1) :=
      (hc.continuous.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
    dsimp only [P, combEarlyPeakLaw]
    rw [ae_withDensity_iff hm]
    refine ae_of_all _ fun x hx => ?_
    have hs := comb_peak_interval_contains hD (1:Fin 3) (x := x) (fun h => by
      exact hx (by simp [Function.comp_apply,h]))
    change coreStart 1+1/20-D.peakWidth/2 ≤ x ∧
      x ≤ coreStart 1+1/20+D.peakWidth/2 at hs
    norm_num [coreStart] at hs
    exact ⟨by linarith only [hs.1, hw],by linarith only [hs.2, hw]⟩
  have h₂ : ∀ᵐ u ∂Q, u ∈ Icc (4/5 : ℝ) (69/80) :=
    (ae_restrict_mem (measurableSet_combCurrentEarly D j)).mono
      (fun _ hu => comb_current_early_range hD j hu)
  exact (Measure.ae_prod_iff_ae_ae ((measurable_fst measurableSet_Icc).inter
    (measurable_snd measurableSet_Icc))).2 (h₁.mono fun _ hx => h₂.mono fun _ hu => ⟨hx,hu⟩)

def combEarlyLinearScore (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (-(1-p.1)*(F p.2-p.2)+(1-p.2)*(F p.1-p.1))/(p.2-p.1)

private theorem early_mark_box_ae {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) (hμ : μ.map visitPair = D.visitLaw) (j : ℕ) (i : Fin 3) :
    ∀ᵐ o ∂(observationLaw μ id).restrict (combEarlyMark D j i),
      (visitPair o.1).1 ∈ Icc (345/1000 : ℝ) (355/1000) ∧
      (visitPair o.1).2 ∈ Icc (4/5 : ℝ) (69/80) := by
  let π (o : Observation) := visitPair o.1
  let R := Icc (345/1000 : ℝ) (355/1000) ×ˢ Icc (4/5 : ℝ) (69/80)
  let η := (observationLaw μ id).restrict (combEarlyMark D j i)
  have hπ : Measurable π := visitPair_embedding.measurable.comp measurable_fst
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hm : η.map π =
      ((combEarlyPeakLaw D).prod (combEarlyStripLaw D j)).withDensity
        (ENNReal.ofReal ∘ combEarlyMarkWeight i) := comb_early_marked_pair_law hD μ hμ j i
  have h : ∀ᵐ p ∂η.map π, p ∈ R := by
    rw [hm]
    exact (withDensity_absolutelyContinuous _ _).ae_le (comb_early_pair_ae hD j)
  exact (ae_map_iff hπ.aemeasurable hR).1 h

private theorem early_gap_bounds {x u Fx Fu b : ℝ} (hx : x ∈ Icc (345/1000 : ℝ) (355/1000))
    (hu : u ∈ Icc (4/5 : ℝ) (69/80)) (hb : b ≤ 1/1000)
    (hFx : |Fx-x| ≤ b) (hFu : |Fu-u| ≤ b) :
    Fx ≤ 1/2 ∧ 3/4 ≤ Fu ∧ (43/100:ℝ) ≤ u-x ∧ (43/100:ℝ) ≤ Fu-Fx := by
  have h₁ := (abs_le.1 hFx).2
  have h₂ := (abs_le.1 hFu).1
  exact ⟨by linarith only [h₁,hx.2,hb],by linarith only [h₂,hu.1,hb],
    by linarith only [hx.2,hu.1],by linarith only [h₁,h₂,hx.2,hu.1,hb]⟩

set_option maxHeartbeats 1000000 in
theorem comb_early_population_score {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (j : ℕ) {F : ℝ → ℝ} (hF : ValidCDF F) {b : ℝ} (hb : b ≤ 1/1000)
    (hfit : ∀ x ∈ Icc (1/10 : ℝ) (9/10), |F x-x| ≤ b) :
    |(∫ o, combEarlyWeightedScore D j F o ∂observationLaw μ id) -
      (∫ p, combEarlyLinearScore F p ∂(combEarlyPeakLaw D).prod (combEarlyStripLaw D j))| ≤
      22*b^2*(D.a j/2) := by
  let ν := observationLaw μ id
  letI : IsProbabilityMeasure ν := observationLaw_probability μ validCDF_id
  let P := combEarlyPeakLaw D
  let Q := combEarlyStripLaw D j
  let M := P.prod Q
  letI : IsProbabilityMeasure P := ⟨comb_early_peak_law_mass hD⟩
  letI : IsFiniteMeasure Q := ⟨by
    dsimp only [Q]
    rw [comb_early_strip_law_mass hD j]
    exact ENNReal.ofReal_lt_top⟩
  let π (o : Observation) := visitPair o.1
  let W (p : ℝ × ℝ) := (1-F p.2)/(F p.2-F p.1)
  let A (p : ℝ × ℝ) := (p.2-p.1)*W p
  let B (p : ℝ × ℝ) := 1-p.2
  let E := combEarlyMark D j 1
  let G := combEarlyMark D j 2
  have hπ : Measurable π := visitPair_embedding.measurable.comp measurable_fst
  have hE : MeasurableSet E := measurableSet_combEarlyMark D j 1
  have hG : MeasurableSet G := measurableSet_combEarlyMark D j 2
  have hW : Measurable W := (measurable_const.sub (hF.1.measurable.comp measurable_snd)).div
    ((hF.1.measurable.comp measurable_snd).sub (hF.1.measurable.comp measurable_fst))
  have hA : Measurable A := (measurable_snd.sub measurable_fst).mul hW
  have hB : Measurable B := measurable_const.sub measurable_snd
  have hgaps {p : ℝ × ℝ} (hx : p.1 ∈ Icc (345/1000 : ℝ) (355/1000))
      (hu : p.2 ∈ Icc (4/5 : ℝ) (69/80)) :
      F p.1 ≤ 1/2 ∧ 3/4 ≤ F p.2 ∧ (43/100:ℝ) ≤ p.2-p.1 ∧
        (43/100:ℝ) ≤ F p.2-F p.1 :=
    early_gap_bounds hx hu hb (hfit _ (Icc_subset_Icc (by norm_num) (by norm_num) hx))
      (hfit _ (Icc_subset_Icc (by norm_num) (by norm_num) hu))
  have hbox {p : ℝ × ℝ} (hx : p.1 ∈ Icc (345/1000 : ℝ) (355/1000))
      (hu : p.2 ∈ Icc (4/5 : ℝ) (69/80)) : 0 ≤ W p ∧ W p ≤ 4 := by
    have h := (hgaps hx hu).2.2.2
    have hd : 0 < F p.2-F p.1 := by linarith only [h]
    have hu' := hF.2 p.2 (Icc_subset_Ioo (by norm_num) (by norm_num) hu)
    refine ⟨div_nonneg (sub_nonneg.2 hu'.2) hd.le, (div_le_iff₀ hd).2 ?_⟩
    linarith only [h,hu'.1]
  have hwI : Integrable (W ∘ π) (ν.restrict E) := by
    refine (integrable_const (4:ℝ)).mono' (hW.comp hπ).aestronglyMeasurable ?_
    filter_upwards [early_mark_box_ae hD μ hμ j 1] with o ho
    exact (abs_of_nonneg (hbox ho.1 ho.2).1).trans_le (hbox ho.1 ho.2).2
  have hAI : Integrable A M := by
    refine (integrable_const (4:ℝ)).mono' hA.aestronglyMeasurable ?_
    filter_upwards [comb_early_pair_ae hD j] with p hp
    have hgap : p.2-p.1 ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith only [hp.1.2,hp.2.1],by linarith only [hp.1.1,hp.2.2]⟩
    have hW' := hbox hp.1 hp.2
    simpa only [Real.norm_eq_abs, A, abs_of_nonneg (mul_nonneg hgap.1 hW'.1)] using
      (mul_le_of_le_one_left hW'.1 hgap.2).trans hW'.2
  have hBI : Integrable B M := by
    refine (integrable_const (1:ℝ)).mono' hB.aestronglyMeasurable ?_
    filter_upwards [comb_early_pair_ae hD j] with p hp
    change |1-p.2| ≤ 1
    rw [abs_of_nonneg (by linarith only [hp.2.2])]
    linarith only [hp.2.1]

  have hpop :
      (∫ o, combEarlyWeightedScore D j F o ∂ν) = (∫ p, A p-B p ∂M) := by
    have hmap₁ : (ν.restrict E).map π = M.withDensity (ENNReal.ofReal ∘ combEarlyMarkWeight 1) :=
      comb_early_marked_pair_law hD μ hμ j 1
    have hmap₂ : (ν.restrict G).map π = M.withDensity (ENNReal.ofReal ∘ combEarlyMarkWeight 2) :=
      comb_early_marked_pair_law hD μ hμ j 2
    have hmiddle : (∫ o in E, W (π o) ∂ν) = ∫ p, A p ∂M := by
      rw [← integral_map hπ.aemeasurable hW.aestronglyMeasurable, hmap₁,
        integral_withDensity_eq_integral_toReal_smul
          (show Measurable (ENNReal.ofReal ∘ combEarlyMarkWeight 1) from
            (measurable_combEarlyMarkWeight 1).ennreal_ofReal)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) W]
      apply integral_congr_ae
      filter_upwards [comb_early_pair_ae hD j] with p hp
      simp only [Function.comp_apply, combEarlyMarkWeight, show (1:Fin 3) ≠ 0 by decide,
        if_false, if_true, ENNReal.toReal_ofReal (by linarith only [hp.1.2,hp.2.1] :
          0 ≤ p.2-p.1), smul_eq_mul, A]
    have hright : (∫ _o in G, (1:ℝ) ∂ν) = ∫ p, B p ∂M := by
      rw [← integral_map hπ.aemeasurable (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ × ℝ => (1:ℝ)) _), hmap₂,
        integral_withDensity_eq_integral_toReal_smul
          (show Measurable (ENNReal.ofReal ∘ combEarlyMarkWeight 2) from
            (measurable_combEarlyMarkWeight 2).ennreal_ofReal)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun _ => (1:ℝ))]
      apply integral_congr_ae
      filter_upwards [comb_early_pair_ae hD j] with p hp
      simp only [Function.comp_apply, combEarlyMarkWeight, show (2:Fin 3) ≠ 0 by decide,
        show (2:Fin 3) ≠ 1 by decide, if_false, ENNReal.toReal_ofReal (by
          linarith only [hp.2.2] : 0 ≤ 1-p.2), smul_eq_mul, mul_one, B]
    change (∫ o, E.indicator (W ∘ π) o-G.indicator (fun _ => 1) o ∂ν) = _
    rw [integral_sub ((integrable_indicator_iff hE).2 hwI)
      ((integrable_const _).indicator hG), integral_indicator hE, integral_indicator hG]
    change (∫ o in E, W (π o) ∂ν) - (∫ _o in G, (1:ℝ) ∂ν) = _
    rw [hmiddle, hright, integral_sub hAI hBI]
  have hrem : ∀ᵐ p ∂M, |A p-B p-combEarlyLinearScore F p| ≤ 22*b^2 := by
    filter_upwards [comb_early_pair_ae hD j] with p hp
    have h := hgaps hp.1 hp.2
    have h₁ := Icc_subset_Icc (by norm_num : (1/10:ℝ) ≤ 345/1000)
      (by norm_num : (355/1000:ℝ) ≤ 9/10) hp.1
    have h₂ := Icc_subset_Icc (by norm_num : (1/10:ℝ) ≤ 4/5)
      (by norm_num : (69/80:ℝ) ≤ 9/10) hp.2
    exact comb_early_weighted_population_expansion (by linarith only [hp.1.1])
      (by linarith only [hp.1.2]) (by linarith only [hp.2.2]) h.2.2.1 h.2.2.2 (hfit _ h₁) (hfit _ h₂)
  have hAB : Integrable (fun p => A p-B p) M := hAI.sub hBI
  have hL : Measurable (combEarlyLinearScore F) := by
    have hx := hF.1.measurable.comp (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
    have hu := hF.1.measurable.comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
    have hx' : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
    have hu' : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
    exact ((((measurable_const.sub hx').neg.mul (hu.sub hu')).add
      ((measurable_const.sub hu').mul (hx.sub hx'))).div (hu'.sub hx'))
  have hI : Integrable (fun p => A p-B p-combEarlyLinearScore F p) M := by
    refine (integrable_const (22*b^2)).mono' ((hA.sub hB).sub hL).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using hrem
  have hLI : Integrable (combEarlyLinearScore F) M := by
    convert hAB.sub hI using 1
    ext p
    simp only [Pi.sub_apply]
    ring
  rw [hpop, ← integral_sub hAB hLI]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _p, 22*b^2 ∂M := integral_mono_ae hI.abs (integrable_const _) hrem
    _ = 22*b^2*(D.a j/2) := by
      have ha := (comb_stage_positive hD j).1
      rw [integral_const, smul_eq_mul, mul_comm]
      change 22*b^2*(M univ).toReal = _
      rw [show M univ = P univ*Q univ by rw [← univ_prod_univ, Measure.prod_prod],
        show P univ = 1 from measure_univ, show Q univ = _ from comb_early_strip_law_mass hD j,
        one_mul, ENNReal.toReal_ofReal (by positivity)]

#print axioms comb_early_pair_ae
#print axioms comb_early_population_score

end

end GW.LEANFULLC
