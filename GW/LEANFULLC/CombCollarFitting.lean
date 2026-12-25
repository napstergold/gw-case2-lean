import GW.LEANFULLC.CombCollarScore
import GW.LEANFBALL.FittingBalls

/-! Put the score bound on the weighted fitting ball for the
ordinary two-visit likelihood. -/

open Set MeasureTheory
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A LEANFBALL
open private measurable_sqError from GW.LEANMIX.Hellinger

private theorem visit_pair_fitting_error (μ : Measure (Schedule 1)) (η : Measure (ℝ × ℝ))
    (hμ : μ.map visitPair = η) {F : ℝ → ℝ} (hF : ValidCDF F) :
    weightedErrorSq (twoVisitDesign μ) F =
      2 * ∫⁻ z, ENNReal.ofReal ((F z.1-z.1)^2+(F z.2-z.2)^2) ∂η := by
  let g := sqError F id
  have hg : Measurable g := measurable_sqError hF.1.measurable measurable_id
  unfold weightedErrorSq
  rw [rowMeasure_eq,lintegral_smul_measure,smul_eq_mul,lintegral_visitMeasure _ hg,
    tsum_eq_single 1 (fun i hi => by simp [twoVisitDesign_at_other μ hi]),twoVisitDesign_at_one]
  apply congrArg (fun x : ℝ≥0∞ => 2*x)
  change (∫⁻ v : Schedule 1, ∑ i : Fin 2, g (v.val i) ∂μ) = _
  simp only [Fin.sum_univ_two]
  rw [← hμ, lintegral_map (by
    exact (((hF.1.measurable.comp measurable_fst).sub measurable_fst).pow_const 2 |>.add
      (((hF.1.measurable.comp measurable_snd).sub measurable_snd).pow_const 2)).ennreal_ofReal)
    visitPair_embedding.measurable]
  apply lintegral_congr
  intro v
  exact (ENNReal.ofReal_add (sq_nonneg (F (v.val 0)-v.val 0)) (sq_nonneg (F (v.val 1)-v.val 1))).symm

/-- The averaged two-endpoint energy in the collar estimate is
controlled by the same fitting-event radius as (R3). -/
theorem comb_collar_score_of_fitting {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ K > (0:ℝ), ∀ (μ : Measure (Schedule 1)), μ.map visitPair = D.visitLaw →
      ∀ {ε V E : ℝ}, ε ≤ 1/100 → ∀ {A : Set ℝ}, A ⊆ combCollarRegion i ε →
      MeasurableSet A → ∀ {F φ : ℝ → ℝ}, ValidCDF F → Measurable φ →
      (∀ x, |φ x| ≤ V) → (∀ x ∉ A, φ x = 0) → weightedError (twoVisitDesign μ) F ≤ E →
      Integrable (combVisitScore (fun x => F x-x) φ) D.visitLaw ∧
        |∫ z, combVisitScore (fun x => F x-x) φ z ∂D.visitLaw| ≤
          K*V*Real.sqrt (volume.real A)*E := by
  obtain ⟨K,hK,hScore⟩ := comb_collar_score_le h i
  refine ⟨K,hK,?_⟩
  intro μ hμ ε V E hε A hA hm F φ hF hφM hφ hs hE
  haveI : IsProbabilityMeasure D.visitLaw := comb_probability_design h
  let e := fun x => F x-x
  have he : Measurable e := hF.1.measurable.sub measurable_id
  have heB (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ‖e x‖ ≤ 1 := by
    have hb := hF.2 _ hx
    rw [Real.norm_eq_abs,abs_le]
    dsimp only [e]
    exact ⟨by linarith only [hx.2,hb.1],by linarith only [hx.1,hb.2]⟩
  have htri := comb_collar_pair_gap h i hε |>.mono (fun _ h => h.1)
  have h₁ : MemLp (fun z : ℝ × ℝ => e z.1) 2 D.visitLaw :=
    MemLp.of_bound (he.comp measurable_fst).aestronglyMeasurable 1
      (htri.mono fun z hz => heB z.1 hz.1)
  have h₂ : MemLp (fun z : ℝ × ℝ => e z.2) 2 D.visitLaw :=
    MemLp.of_bound (he.comp measurable_snd).aestronglyMeasurable 1
      (htri.mono fun z hz => heB z.2 hz.2.1)
  have hi : Integrable (fun z : ℝ × ℝ => (e z.1)^2+(e z.2)^2) D.visitLaw :=
    ((memLp_two_iff_integrable_sq h₁.aestronglyMeasurable).mp h₁).add
    ((memLp_two_iff_integrable_sq h₂.aestronglyMeasurable).mp h₂)
  let U := ∫ z : ℝ × ℝ, (e z.1)^2+(e z.2)^2 ∂D.visitLaw
  have hU : 0 ≤ U := integral_nonneg fun _ => by positivity
  have hweighted : weightedError (twoVisitDesign μ) F = Real.sqrt (2*U) := by
    unfold weightedError
    rw [visit_pair_fitting_error μ D.visitLaw hμ hF]
    change Real.sqrt (2 * ∫⁻ z, ENNReal.ofReal ((e z.1)^2+(e z.2)^2) ∂D.visitLaw).toReal = _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal hU]
  have hnorm : Real.sqrt U ≤ E :=
    (Real.sqrt_le_sqrt (by linarith only [hU] : U ≤ 2*U)).trans (hweighted ▸ hE)
  have hV : 0 ≤ V := (abs_nonneg _).trans (hφ 0)
  obtain ⟨hsI,hsB⟩ := hScore hε hA hm he hφM hφ hs h₁ h₂
  exact ⟨hsI,hsB.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))⟩

#print axioms comb_collar_score_of_fitting

end GW.LEANFULLC
