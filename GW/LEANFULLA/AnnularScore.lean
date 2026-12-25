import GW.LEANFULLA.InformationPairing
import GW.LEANTILT2.Annular

/-! The signed population score for the fitted annular bump. -/

open Filter Function MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANK1B
open LEANG1 (orderedTriangle originalDesign)

open private dividedDifference_measurable from GW.LEANK1B.WeakScore
open private integral_tailDensity measurableSet_triangle integrable_of_abs_le
  from GW.LEANFULLA.InformationPairing

private theorem score_eq_dividedDifference (ψ : ℝ → ℝ) (u v : ℝ) :
    LEANTILT2.score ψ u v = dividedDifference ψ u v := by
  rw [LEANTILT2.score, dividedDifference, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]

private theorem annularScore_measurable {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Measurable (fun p : ℝ × ℝ => LEANTILT2.score ψ p.1 p.2) := by
  simpa only [score_eq_dividedDifference] using dividedDifference_measurable hψ

private theorem annularScore_bound {ψ : ℝ → ℝ} {K : ℝ} (hψ : ∀ x, |ψ x| ≤ K) (u v : ℝ) :
    |LEANTILT2.score ψ u v| ≤ K :=
  (LEANL6.near_weight_envelopes (D := fun _ => 0) (DD := fun _ => 0) hψ
    (fun _ => abs_zero.le) (fun _ => abs_zero.le)).1

/-- The fitted score splits into the actual two tail integrals and an integral
on the ordered triangle. This step keeps the three intensities separate. -/
theorem mixed_annular_population_score (μ : Design) [IsFiniteMeasure (cellBase μ)]
    [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hs₀ : Measurable s₀) (hs₁ : Measurable s₁) (hJ : Measurable J)
    (hs₀_nonneg : ∀ x ∈ Ioo 0 1, 0 ≤ s₀ x) (hs₁_nonneg : ∀ x ∈ Ioo 0 1, 0 ≤ s₁ x)
    (hJ_nonneg : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    {F φ ψ : ℝ → ℝ} (hF : ValidCDF F) (hder : ∀ x, HasDerivAt φ (ψ x) x)
    (hψ : Continuous ψ) (h₀ : φ 0 = 0) (h₁ : φ 1 = 0)
    {K : ℝ} (hbound : ∀ x, |ψ x| ≤ K) :
    let S := LEANTILT2.score ψ
    let e (x : ℝ) := F x - x;
    -(∫ c, weakScore S F c ∂cellLaw μ) =
      (∫ x in Icc (0 : ℝ) 1, s₀ x * (e x * S 0 (F x))) -
      (∫ x in Icc (0 : ℝ) 1, s₁ x * (e x * S (F x) 1)) +
      (∫ p in orderedTriangle 0 1, J p * (e p.2 - e p.1) * S (F p.1) (F p.2)) := by
  let S := LEANTILT2.score ψ
  let e (x : ℝ) := F x - x
  dsimp only
  have hm : Measurable (fun p : ℝ × ℝ => S p.1 p.2) := annularScore_measurable hψ
  have hb (u : ℝ) (_ : u ∈ Icc (0 : ℝ) 1) (v : ℝ) (_ : v ∈ Icc (0 : ℝ) 1) :
      |S u v| ≤ K :=
    annularScore_bound hbound u v
  have hsec (u : ℝ) (_ : u ∈ Icc (0 : ℝ) 1) (v : ℝ) (_ : v ∈ Icc (0 : ℝ) 1) :
      φ v - φ u = (v-u)*S u v := (LEANTILT2.gap_mul_score hder hψ u v).symm
  change -(∫ c, weakScore S F c ∂cellLaw μ) = _
  rw [mixed_population_score_identity μ hF h₀ h₁ hsec hm hb,
    mixed_signed_cell_pairing μ hbase hF hF hm hb,
    integral_tailDensity hs₀ hs₀_nonneg, integral_tailDensity hs₁ hs₁_nonneg]
  have hmid : (∫ p, (e p.2-e p.1) * S (F p.1) (F p.2) ∂originalDesign 0 1 J) =
      ∫ p in orderedTriangle 0 1, J p * (e p.2-e p.1) * S (F p.1) (F p.2) := by
    have hmJ : Measurable (ENNReal.ofReal ∘ J) := hJ.ennreal_ofReal
    rw [originalDesign, integral_withDensity_eq_integral_toReal_smul hmJ
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_triangle] with p hp
    rw [Function.comp_apply, ENNReal.toReal_ofReal (hJ_nonneg p hp), smul_eq_mul, mul_assoc]
  have hlast : (∫ x in Icc (0 : ℝ) 1, s₁ x * (-e x * S (F x) 1)) =
      -(∫ x in Icc (0 : ℝ) 1, s₁ x * (e x * S (F x) 1)) := by
    simp only [neg_mul, mul_neg, integral_neg]
  rw [hmid, hlast]
  ring

/-- The signed middle term can be split into partner charts under the
bounded model intensity and a bounded derivative of the test bump. -/
theorem mixed_annular_middle_integrable {J : ℝ × ℝ → ℝ} {F ψ : ℝ → ℝ}
    (hJ : Measurable J) (hF : ValidCDF F) (hψ : Continuous ψ) {C K : ℝ}
    (hC : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ C) (hK : ∀ x, |ψ x| ≤ K) :
    IntegrableOn (fun p => J p * ((F p.2-p.2) - (F p.1-p.1)) *
      LEANTILT2.score ψ (F p.1) (F p.2)) (orderedTriangle 0 1) := by
  let T := orderedTriangle 0 1
  let I := Icc (0 : ℝ) 1
  let e (t : ℝ) := F t - t
  have hT : T ⊆ I ×ˢ I := fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1⟩
  letI : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict T) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hT).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have he : Measurable e := hF.1.measurable.sub measurable_id
  have hb (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : |e t| ≤ 1 := by
    have hf := hF.2 t ht
    exact abs_le.mpr ⟨by dsimp [e]; linarith [hf.1, ht.2], by dsimp [e]; linarith [hf.2, ht.1]⟩
  apply integrable_of_abs_le (M := C*2*K)
  · exact (hJ.mul ((he.comp measurable_snd).sub (he.comp measurable_fst))).mul
      ((annularScore_measurable hψ).comp
        ((hF.1.measurable.comp measurable_fst).prodMk (hF.1.measurable.comp measurable_snd)))
  · filter_upwards [ae_restrict_mem measurableSet_triangle] with p hp
    have htri : |e p.2 - e p.1| ≤ |e p.2| + |e p.1| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (e p.2) 0 (e p.1)
    have hdiff := htri.trans (add_le_add (hb p.2 hp.2.1) (hb p.1 hp.1))
    have hC₀ := (abs_nonneg _).trans (hC p hp)
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hC p hp) (hdiff.trans_eq (by norm_num)) (abs_nonneg _) hC₀)
      (annularScore_bound hK _ _) (abs_nonneg _) (by positivity)

/-- A tail score supported on the local window has a population contribution
proportional to its width and the error of the fit within the window. -/
theorem mixed_annular_tail_bound {s e D : ℝ → ℝ} {a b C Δ B : ℝ}
    (hab : a ≤ b) (hW : Icc a b ⊆ Icc (0 : ℝ) 1)
    (hC : 0 ≤ C) (hΔ : 0 ≤ Δ)
    (hsc : ∀ x ∈ Icc a b, |s x| ≤ C) (hec : ∀ x ∈ Icc a b, |e x| ≤ Δ)
    (hDc : ∀ x ∈ Icc a b, |D x| ≤ B) (hD₀ : ∀ x ∉ Icc a b, D x = 0) :
    |∫ x in Icc (0 : ℝ) 1, s x * (e x * D x)| ≤ (b-a)*(C*Δ*B) := by
  let W := Icc a b
  let f (x : ℝ) := s x * (e x * D x)
  have hzero : W.indicator f = f := by
    ext x
    by_cases hx : x ∈ W
    · exact indicator_of_mem hx f
    · rw [indicator_of_not_mem hx, show f x = 0 by simp [f, hD₀ x hx]]
  have hcut : (∫ x in Icc (0 : ℝ) 1, f x) = ∫ x in W, f x := by
    calc
      _ = ∫ x in Icc (0 : ℝ) 1, W.indicator f x := by rw [hzero]
      _ = _ := by rw [setIntegral_indicator (show MeasurableSet W from measurableSet_Icc),
        inter_eq_right.mpr hW]
  have hnorm : ∀ᵐ x ∂volume.restrict W, ‖f x‖ ≤ C*Δ*B := by
    filter_upwards [ae_restrict_mem (show MeasurableSet W from measurableSet_Icc)] with x hx
    rw [Real.norm_eq_abs, show f x = s x * e x * D x by dsimp [f]; ring, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hsc x hx) (hec x hx) (abs_nonneg _) hC)
      (hDc x hx) (abs_nonneg _) (mul_nonneg hC hΔ)
  change |∫ x in Icc (0 : ℝ) 1, f x| ≤ _
  rw [hcut, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (C*Δ*B)) hnorm).trans_eq ?_
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
    measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

#print axioms mixed_annular_population_score
#print axioms mixed_annular_middle_integrable
#print axioms mixed_annular_tail_bound

end GW.LEANFULLA
