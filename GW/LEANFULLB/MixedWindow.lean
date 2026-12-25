import GW.LEANFULLB.MarkedIntensity
import GW.LEANFULLB.MarkedLaw

/-! Retained-window scores under the mixed observed-cell law. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)

noncomputable def retainedCellWeight (a h b D : ℝ) : Cell → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (retainedWeight a h b D) (fun _ => 0))

theorem measurable_retainedCellWeight (a h b D : ℝ) : Measurable (retainedCellWeight a h b D) :=
  measurable_const.sumElim ((measurable_retainedWeight a h b D).sumElim measurable_const)

private theorem marked_triangle_extension {J : ℝ × ℝ → ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1)) :
    ∃ J' : ℝ × ℝ → ℝ, Measurable J' ∧ EqOn J' J (orderedTriangle 0 1) ∧
      (∀ p ∉ orderedTriangle 0 1, J' p = 0) ∧
      (volume.restrict (orderedTriangle 0 1)).withDensity
        (fun p : ℝ × ℝ => ENNReal.ofReal (J p * (p.2 - p.1))) =
      (volume.restrict (orderedTriangle 0 1)).withDensity
        (fun p : ℝ × ℝ => ENNReal.ofReal (J' p * (p.2 - p.1))) := by
  classical
  let T := orderedTriangle (0 : ℝ) 1
  let J' := T.piecewise J (fun _ => 0)
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hsub : T ⊆ closedTriangle 0 1 :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  have heq : EqOn J' J T := fun _ hp => piecewise_eq_of_mem _ _ _ hp
  refine ⟨J', (hJ.mono hsub).measurable_piecewise continuousOn_const hT, heq,
    fun _ hp => piecewise_eq_of_not_mem _ _ _ hp, ?_⟩
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hT] with p hp
  rw [heq hp]

/-- The second moment of the selected inverse-gap weight under the true
one-record law. The cap on `J` is needed only on the inspection triangle. -/
theorem mixed_retained_square_budget {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {a h b D C : ℝ}
    (hb : 0 < b) (hbD : b ≤ D) (hC : 0 ≤ C)
    (hcap : ∀ p ∈ orderedTriangle 0 1, p ∈ retainedWindow a h b D → J p ≤ C) :
    (∫⁻ c, ENNReal.ofReal (retainedCellWeight a h b D c ^ 2)
      ∂(cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))) ≤
      2 * (ENNReal.ofReal (4*h) * ENNReal.ofReal (C * Real.log (D/b))) := by
  let T := orderedTriangle (0 : ℝ) 1
  obtain ⟨J', hJ', heq, hzero, hden⟩ := marked_triangle_extension hμ.2.2.2.2.2.1.continuousOn
  have hcap' : ∀ p ∈ retainedWindow a h b D, J' p ≤ C := by
    intro p hp
    by_cases ht : p ∈ T
    · rw [heq ht]
      exact hcap p ht hp
    · rw [hzero p ht]
      exact hC
  let f (p : ℝ × ℝ) := ENNReal.ofReal (retainedWeight a h b D p ^ 2)
  have hf : Measurable f := ((measurable_retainedWeight a h b D).pow_const 2).ennreal_ofReal
  have hscore (c : Cell) : ENNReal.ofReal (retainedCellWeight a h b D c ^ 2) =
      Sum.elim (fun _ => 0) (Sum.elim f (fun _ => 0)) c := by
    rcases c with x | p | x <;> simp [retainedCellWeight, f]
  simp_rw [hscore]
  rw [mixed_middle_lintegral hμ hf, hden]
  exact retained_middle_square_budget hJ' hcap' hb hbD hC T

/-- The mean score gained by tilting a retained window, under the same
one-record law used for its second-moment bound. -/
theorem mixed_retained_tilt_drift {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {a h b D c : ℝ} {F : ℝ → ℝ} (hF : Measurable F)
    (hh : 0 < h) (hhb : h ≤ b) (hbD : b ≤ D) (hc : 0 ≤ c)
    (hrect : ∀ p : ℝ × ℝ, p.1 ∈ Ioc (a-h/8) (a+h/8) → p.2-p.1 ∈ Icc b D →
      p ∈ orderedTriangle 0 1 ∧ c ≤ J p)
    (hclose : ∀ t ∈ Ioc (a-h/8) (a+h/8), |F t - t| ≤ h/8) :
    let e := retainedEndpoint a h
    let w := retainedWeight a h b D
    ENNReal.ofReal (h/4) * ENNReal.ofReal ((c*h^2/32) * Real.log (D/b)) ≤
      ∫⁻ x, Sum.elim (fun _ => 0) (Sum.elim (fun p =>
        ENNReal.ofReal (windowBump a h (F (e p)) * w p *
          (Real.exp (w p * windowBump a h (e p)) - 1))) (fun _ => 0)) x
        ∂(cellBase μ).withDensity (fun x => ENNReal.ofReal (cellMass id x)) := by
  dsimp only
  obtain ⟨J', hJ', heq, _, hden⟩ := marked_triangle_extension hμ.2.2.2.2.2.1.continuousOn
  have hrect' (p : ℝ × ℝ) (hx : p.1 ∈ Ioc (a-h/8) (a+h/8)) (hd : p.2-p.1 ∈ Icc b D) :
      p ∈ orderedTriangle 0 1 ∧ c ≤ J' p := by
    obtain ⟨hp, hlocal⟩ := hrect p hx hd
    exact ⟨hp, (heq hp).symm ▸ hlocal⟩
  have he := measurable_retainedEndpoint a h
  have hw := measurable_retainedWeight a h b D
  have hB := (windowBump_lipschitz a h).continuous.measurable
  let f (p : ℝ × ℝ) := ENNReal.ofReal (windowBump a h (F (retainedEndpoint a h p)) *
    retainedWeight a h b D p *
    (Real.exp (retainedWeight a h b D p * windowBump a h (retainedEndpoint a h p)) - 1))
  have hf : Measurable f := (((hB.comp (hF.comp he)).mul hw).mul
    ((Real.continuous_exp.measurable.comp (hw.mul (hB.comp he))).sub_const 1)).ennreal_ofReal
  change _ ≤ ∫⁻ x, Sum.elim (fun _ => 0) (Sum.elim f (fun _ => 0)) x ∂_
  rw [mixed_middle_lintegral hμ hf, hden]
  exact retained_middle_tilt_drift hJ' hF hh hhb hbD hc _ hrect' hclose

#print axioms measurable_retainedCellWeight
#print axioms mixed_retained_square_budget
#print axioms mixed_retained_tilt_drift

end GW.LEANFULLB
