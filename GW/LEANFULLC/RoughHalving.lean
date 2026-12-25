import GW.LEANFULLC.RoughMargins

/-! Deterministic dyadic iteration on the common rough-design event. -/

open Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace GW.LEANFULLC

open LEANFBALL LEANFBALL2 LEANG1 LEANG3 LEANJ4A LEANMIX

open private eventual_halving_parameters lattice_bracket from GW.LEANJ4A.Halving
open private measurable_sqError from GW.LEANMIX.Hellinger

private theorem rough_weightedErrorSq_finite (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF : ValidCDF F) : weightedErrorSq (twoVisitDesign μ) F ≠ ⊤ := by
  unfold weightedErrorSq
  rw [rowMeasure_eq,lintegral_smul_measure,smul_eq_mul,
    lintegral_visitMeasure _ (measurable_sqError hF.1.measurable measurable_id),
    tsum_eq_single 1 (fun i hi => by simp [twoVisitDesign_at_other μ hi]), twoVisitDesign_at_one]
  apply ENNReal.mul_ne_top (by norm_num)
  suffices h : (∫⁻ v : Schedule 1, ∑ i, sqError F id (v.val i) ∂μ) ≤ 2 from
    ne_top_of_le_ne_top (by norm_num) h
  calc
    _ ≤ ∫⁻ _ : Schedule 1, (2 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro v
      change (∑ i, sqError F id (v.val i)) ≤ 2
      rw [Fin.sum_univ_two]
      have hbound (i : Fin 2) : sqError F id (v.val i) ≤ 1 := by
        have ht := v.property.2 i
        have hf := hF.2 _ ht
        rw [sqError, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        change (F (v.val i) - v.val i)^2 ≤ 1
        have ha : 0 ≤ 1+(F (v.val i)-v.val i) := by linarith [ht.2,hf.1]
        have hb : 0 ≤ 1-(F (v.val i)-v.val i) := by linarith [ht.1,hf.2]
        nlinarith only [mul_nonneg ha hb]
      exact (add_le_add (hbound 0) (hbound 1)).trans_eq (by norm_num)
    _ = _ := by simp

/-- A fitting-ball event and a margin event with the same exception budget
can be used directly in the dyadic halving argument. -/
theorem rough_fitting_balls_of_joint_margins (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {t r Q : ℝ} (hr : 0 < r) (hQ : 0 < Q)
    (hmargins : ∀ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        (∀ F ∈ fits row, weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n ∧
          LeanHalv.fitsOn F t r (coarseRadius n)) ∧
        HalvingMargins (twoVisitDesign μ) t r B Q row)) :
    ∀ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) t (r/8) B (2*Q) n F) := by
  intro ε hε
  obtain ⟨B,hB,hevent⟩ := hmargins ε hε
  refine ⟨B,hB,?_⟩
  filter_upwards [hevent,eventual_halving_parameters hr hQ] with n hevent hp
  obtain ⟨hH,hD,hμ,hbuf,hmb,hmf,hbud,hsteps⟩ := hp
  refine hevent.mono le_rfl fun row hw F hF => ?_
  obtain ⟨hweight,hcoarse⟩ := hw.1 F hF
  have hroot : Real.sqrt (weightedErrorSq (twoVisitDesign μ) F).toReal ≤ preliminaryRadius B n := hweight
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
  rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
  have hsq' : weightedErrorSq (twoVisitDesign μ) F ≤ ENNReal.ofReal (preliminaryRadius B n ^ 2) := by
    rw [← ENNReal.ofReal_toReal (rough_weightedErrorSq_finite μ hF.1)]
    exact ENNReal.ofReal_le_ofReal hsq
  have hwide : weightedErrorSq (twoVisitDesign μ) F ≤ 128*ENNReal.ofReal (preliminaryRadius B n ^ 2) :=
    hsq'.trans (le_mul_of_one_le_left' (by norm_num))
  have hlocal := LeanHalv.cube_root_halving hF.1.1 hH hD hbuf hmb hmf hbud hsteps
    (fun x _ => lattice_bracket hμ x) (fun k hk s hs hsy hsfit => by
      obtain ⟨⟨right⟩,⟨left⟩⟩ := hw.2 F hF hwide hcoarse k hk s hs hsy hsfit
      exact (single_scale_of_prefix_margins hF right left).le)
    (fun x hx => hcoarse x ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  exact ⟨hweight,by simpa only [show r/4/2 = r/8 by ring,fittingFloor,mul_assoc] using hlocal⟩

set_option maxHeartbeats 400000 in
/-- The probability-clock hypotheses of S6.3 give the preliminary
cube-root fitting ball for every ordinary maximizing interpolation. -/
theorem eventual_rough_local_fitting
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (obs : Observation)
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hJ₀ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, 0 ≤ J p)
    (hsym : ∀ x u, J (x,u) = J (u,x)) {t width v K H M : ℝ} {A γ : ℝ≥0}
    (ht : t ∈ Ioo 0 1) (hj : 0 < J (t,t)) (hwidth : 0 < width) (hv : 0 < v)
    (hK : 0 ≤ K) (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, J p ≤ K)
    (hreg : HolderOnWith A γ J (diagonalStrip width)) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hshift : ∀ s : ℝ, 0 < s → s < 1 →
      (∫ x in Icc 0 (1-s), visitRowIncrement J (x+s,x)) ≤ M*s^(γ : ℝ))
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
      x ∈ Icc (t-v) (t+v) → RowIntegralBound J x H) :
    ∃ d > 0, ∃ Q > 0, ∀ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) t d B Q n F) := by
  obtain ⟨r,hr,Q,hQ,hmargins⟩ := eventual_rough_halving_margins μ obs hJ hμ hJ₀ hsym
    ht hj hwidth hv hK hcap hreg hγ₀ hγ₁ hshift hR2
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  exact ⟨r/8,by positivity,2*Q,by positivity,rough_fitting_balls_of_joint_margins μ hr hQ₀ hmargins⟩

#print axioms rough_fitting_balls_of_joint_margins
#print axioms eventual_rough_local_fitting

end GW.LEANFULLC
