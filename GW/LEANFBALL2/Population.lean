import GW.LEANFBALL.OracleMesh
import GW.LEANFBALL2.Information
import GW.LEANJ2.SecondMoment

/-! Moving preliminary oracle mean and moment on the marked compact design. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFBALL2

open LEANG1 LEANMIX LEANH2 LEANJ1 LEANFBALL

noncomputable section

open private leftScore rightScore pairWeight weight_measurable score_bound signed_density_bias
  from GW.LEANJ1.Drift
open private mass_eq from GW.LEANH2.Oracle

/-- Use the same signed density as a fixed-level cell, evaluated at the level
of the active visit. Both halves use the exact occupied-cell masses. -/
theorem moving_cell_mean (μ : Measure (Schedule 1)) [IsFiniteMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M y b : ℝ} (hM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hb : 0 < b) (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y)
    {S : Set ℝ} (hS : MeasurableSet S) (hSI : S ⊆ Ioo (0 : ℝ) 1)
    (hSt : ∀ t ∈ S, |t-y| ≤ b/2)
    {w : ℝ → ℝ} (hw : Measurable w) (hwS : ∀ t ∈ S, |w t-y| ≤ b/2) :
    (∫ o : Observation, movingOracle y b S w (visitPair o.1) o.2 ∂observationLaw μ id) =
      (∫ t in S, signedDensity J y b 1 (w t) t) ∧
      IntegrableOn (fun t => signedDensity J y b 1 (w t) t) S := by
  classical
  let T := orderedTriangle (0 : ℝ) 1
  let I := Ioo (0 : ℝ) 1
  let ν : Measure ℝ := volume.restrict I
  let w' := S.indicator (fun t => w t-y) + fun _ => y
  have hw' : Measurable w' := ((hw.sub measurable_const).indicator hS).add measurable_const
  have heq (t : ℝ) (ht : t ∈ S) : w' t = w t := by simp [w', ht]
  have hw'b (t : ℝ) : |w' t-y| ≤ b/2 := by
    by_cases ht : t ∈ S
    · rw [heq t ht]; exact hwS t ht
    · simpa [w', ht] using (half_pos hb).le
  let L (p : ℝ × ℝ) := leftScore J y b 1 (w' p.1) p.1 p.2
  let U (p : ℝ × ℝ) := rightScore J y b 1 (w' p.2) p.2 p.1
  let A := {p : ℝ × ℝ | p.1 ∈ S}
  let D := {p : ℝ × ℝ | p.2 ∈ S}
  have hA : MeasurableSet A := measurable_fst hS
  have hD : MeasurableSet D := measurable_snd hS
  have hL : Measurable L := by
    unfold L leftScore lowerKernel
    simp only [id_eq]
    exact (weight_measurable hJ).mul ((measurable_fst.mul
      (measurable_const.div (hw'.comp measurable_fst))).add
      (((measurable_snd.sub measurable_fst).mul
        (measurable_const.div ((hw'.comp measurable_fst).sub measurable_snd))).ite
        (measurableSet_le measurable_const measurable_snd) measurable_const))
  have hU : Measurable U := by
    unfold U rightScore upperKernel
    simp only [id_eq]
    exact (weight_measurable hJ).mul (((measurable_const.sub measurable_snd).mul
      (measurable_const.div ((hw'.comp measurable_snd).sub measurable_const))).add
      (((measurable_snd.sub measurable_fst).mul
        (measurable_const.div ((hw'.comp measurable_snd).sub measurable_fst))).ite
        (measurableSet_le measurable_fst measurable_const) measurable_const))
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  haveI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  haveI : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict T) := ⟨by
    rw [Measure.restrict_apply_univ]
    refine (measure_mono (t := I ×ˢ I) (fun _ hp => ⟨hp.1,hp.2.1⟩)).trans_lt ?_
    change (volume : Measure ℝ).prod volume (I ×ˢ I) < ∞
    rw [Measure.prod_prod]
    simp [I]⟩
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans
    (hM (1/4,3/4) (by norm_num [orderedTriangle, mem_Ioo]))
  have hi {H : ℝ × ℝ → ℝ} (hH : Measurable H) (hB : ∀ p, |H p| ≤ M*(4/b))
      {B : Set (ℝ × ℝ)} (hB' : MeasurableSet B) :
      Integrable (B.indicator H) (ν.prod ν) := by
    refine (integrable_const (M*(4/b))).mono' (hH.indicator hB').aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp]; exact hB p
    · rw [indicator_of_not_mem hp, abs_zero]; positivity
  have hiL := hi hL (fun p => by
    simpa only [mul_one, L] using (score_bound hM zero_le_one hb (hw'b p.1) hy₀ hy₁ p.1 p.2).1) hA
  have hiU := hi hU (fun p => by
    simpa only [mul_one, U] using (score_bound hM zero_le_one hb (hw'b p.2) hy₀ hy₁ p.2 p.1).2) hD
  let m (i : Fin 3) (p : ℝ × ℝ) :=
    if i = 0 then p.1 else if i = 1 then p.2-p.1 else 1-p.2
  let k (p : ℝ × ℝ) : ℝ := Real.toNNReal (J p)
  let f (i : Fin 3) (p : ℝ × ℝ) := k p * (m i p * movingOracle y b S w p i)
  have hg (i : Fin 3) : Measurable (fun p : ℝ × ℝ => movingOracle y b S w p i) := by
    unfold movingOracle
    split_ifs
    · exact (measurable_const.div (hw.comp measurable_fst)).ite (measurable_fst hS) measurable_const
    · exact (measurable_const.div ((hw.comp measurable_fst).sub measurable_snd)).ite
        ((measurable_fst hS).inter (measurableSet_le measurable_const measurable_snd))
        ((measurable_const.div ((hw.comp measurable_snd).sub measurable_fst)).ite
          ((measurable_snd hS).inter (measurableSet_le measurable_fst measurable_const))
          measurable_const)
    · exact (measurable_const.div ((hw.comp measurable_snd).sub measurable_const)).ite
        (measurable_snd hS) measurable_const
  have hm (i : Fin 3) : Measurable (m i) := by
    unfold m
    split_ifs
    · exact measurable_fst
    · exact measurable_snd.sub measurable_fst
    · exact measurable_const.sub measurable_snd
  have hf (i : Fin 3) : Measurable (f i) :=
    hJ.real_toNNReal.coe_nnreal_real.mul ((hm i).mul (hg i))
  have hfi (i : Fin 3) : Integrable (f i) (volume.restrict T) := by
    refine (integrable_const (M*(2/b))).mono' (hf i).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hT] with p hp
    have hmp : |m i p| ≤ 1 := by
      have hl := hp.1
      have hu := hp.2.1
      have hlu := hp.2.2
      unfold m
      split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [hl.1,hl.2,hu.1,hu.2]
    have hk : |k p| ≤ M := by
      rw [abs_of_nonneg (NNReal.coe_nonneg _),
        Real.coe_toNNReal' _]
      exact max_le ((le_abs_self _).trans (hM p hp)) hM₀
    rw [Real.norm_eq_abs, show f i p = k p * (m i p * movingOracle y b S w p i) by rfl,
      abs_mul, abs_mul]
    exact mul_le_mul hk
      ((mul_le_mul hmp (abs_movingOracle_le hb hy₀ hy₁ hwS p i)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      (by positivity) hM₀
  have hrestrict : (ν.prod ν).restrict T = (volume : Measure (ℝ × ℝ)).restrict T := by
    unfold ν
    rw [Measure.prod_restrict, Measure.restrict_restrict hT,
      inter_eq_left.mpr (show T ⊆ I ×ˢ I from fun _ hp => ⟨hp.1,hp.2.1⟩)]
    rfl
  have hobs : (∫ o : Observation, movingOracle y b S w (visitPair o.1) o.2
      ∂observationLaw μ id) = ∫ p in T, ∑ i : Fin 3, f i p := by
    rw [integral_observation μ (measurable_movingOracle hS hw y b)
      (fun o => abs_movingOracle_le hb hy₀ hy₁ hwS (visitPair o.1) o.2),
      integral_finset_sum _ (fun i _ => hfi i)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mass_eq]
    change (∫ v, (m i (visitPair v) * movingOracle y b S w (visitPair v) i) ∂μ) = _
    rw [← integral_map visitPair_embedding.measurable.aemeasurable
      ((hm i).mul (hg i)).aestronglyMeasurable, hμ, originalDesign]
    exact integral_withDensity_eq_integral_smul hJ.real_toNNReal _
  have hν : ν.restrict S = volume.restrict S := by
    dsimp only [ν]
    rw [Measure.restrict_restrict hS, inter_eq_left.mpr hSI]
  have hl : IntegrableOn (fun t => ∫ v, L (t,v) ∂ν) S ν := by
    apply hiL.integral_prod_left.integrableOn.congr_fun _ hS
    intro t ht
    simp [indicator_apply, A, ht]
  have hu : IntegrableOn (fun t => ∫ v, U (v,t) ∂ν) S ν := by
    apply hiU.integral_prod_right.integrableOn.congr_fun _ hS
    intro t ht
    simp [indicator_apply, D, ht]
  have hpoint : EqOn (fun t => (∫ v, L (t,v) ∂ν) + ∫ v, U (v,t) ∂ν)
      (fun t => signedDensity J y b 1 (w t) t) S := by
    intro t ht
    simp [signedDensity, L, U, ν, I, heq t ht]
  have hi' := IntegrableOn.congr_fun (hl.add hu) hpoint hS
  unfold IntegrableOn at hi'
  rw [hν] at hi'
  refine ⟨?_, hi'⟩
  calc
    _ = ∫ p, A.indicator L p + D.indicator U p ∂ν.prod ν := by
      rw [hobs, ← hrestrict, ← integral_indicator hT]
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ T
      · rw [indicator_of_mem hp]
        by_cases ha : p.1 ∈ S <;> by_cases hd : p.2 ∈ S
        · have hna : ¬ p.1 ≤ y-b := by linarith [(abs_le.mp (hSt p.1 ha)).1]
          have hnd : ¬ y+b ≤ p.2 := by linarith [(abs_le.mp (hSt p.2 hd)).2]
          simp [Fin.sum_univ_three, f, m, L, U, leftScore, rightScore, lowerKernel,
            upperKernel, pairWeight, k, hp, T, indicator_apply, A, D, ha, hd,
            hna, hnd, heq _ ha, heq _ hd, movingOracle]
        · by_cases hv : y+b ≤ p.2 <;>
            simp [Fin.sum_univ_three, f, m, L, U, leftScore, rightScore, lowerKernel,
              pairWeight, k, hp, T, indicator_apply, A, D, ha, hd, hv, heq _ ha,
              movingOracle, mul_add]
        · by_cases hv : p.1 ≤ y-b <;>
            simp [Fin.sum_univ_three, f, m, L, U, rightScore, upperKernel,
              pairWeight, k, hp, T, indicator_apply, A, D, ha, hd, hv, heq _ hd,
              movingOracle, mul_add, add_comm]
        · simp [Fin.sum_univ_three, f, m, k, indicator_apply, A, D, ha, hd, movingOracle]
      · simp [hp, L, U, leftScore, rightScore, pairWeight, T, indicator_apply]
    _ = (∫ t in S, ∫ v, L (t,v) ∂ν ∂ν) + (∫ t in S, ∫ v, U (v,t) ∂ν ∂ν) := by
      rw [integral_add hiL hiU, integral_prod _ hiL, integral_prod_symm _ hiU,
        ← integral_indicator hS, ← integral_indicator hS]
      congr 1 <;> apply integral_congr_ae <;> filter_upwards with t <;>
        by_cases ht : t ∈ S <;> simp [indicator_apply, A, D, ht]
    _ = _ := by
      rw [← integral_add hl hu]
      change (∫ t, _ ∂ν.restrict S) = _
      rw [hν]
      exact setIntegral_congr_fun hS hpoint

#print axioms moving_cell_mean

end
end GW.LEANFBALL2
