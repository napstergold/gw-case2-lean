import GW.LEANFULLA.RowRegularity

/-! A positive diagonal supplies a nonzero finite adjacent-pair mass. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANG1
open private measurableSet_triangle from GW.LEANG1.Design
open private weighted_integral_le from GW.LEANFULLA.Brackets
open private isCompact_closedTriangle from GW.LEANFULLA.Marginals

/-- Continuity and diagonal positivity give a rectangle of positive
mass inside the ordered triangle. Boundedness gives finite total mass. -/
theorem mixed_adjacent_pair_mass {J : ℝ × ℝ → ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1)) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hpos : 0 < J (y,y)) :
    originalDesign 0 1 J univ ≠ 0 ∧ originalDesign 0 1 J univ ≠ ⊤ := by
  let T := orderedTriangle (0:ℝ) 1
  let P := originalDesign 0 1 J
  have hT : MeasurableSet T := measurableSet_triangle 0 1
  obtain ⟨D,hD,k,hk,hlo,hhi,hsq⟩ := mixed_positive_square hJ hy hpos zero_lt_one
  simp only [one_mul] at hlo hhi hsq
  let R := Ioo (y-D) y ×ˢ Ioo y (y+D)
  have hR : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : R ⊆ T := by
    intro p hp
    have h₀ := hp.1
    have h₁ := hp.2
    exact ⟨⟨hlo.trans h₀.1, h₀.2.trans hy.2⟩,
      ⟨hy.1.trans h₁.1, h₁.2.trans hhi⟩, h₀.2.trans h₁.1⟩
  have hJmin (p : ℝ × ℝ) (hp : p ∈ R) : k ≤ J p := by
    have h₀ : p.1 ∈ Ioo (y-D) y := hp.1
    have h₁ : p.2 ∈ Ioo y (y+D) := hp.2
    have hlt := h₀.2.trans h₁.1
    have hm := hsq p.1 p.2 (abs_le.mpr ⟨by linarith [h₀.1],by linarith [h₀.2]⟩)
      (abs_le.mpr ⟨by linarith [h₁.1],by linarith [h₁.2]⟩)
    simpa only [LEANQR.symmetricRow, min_eq_left hlt.le, max_eq_right hlt.le, Prod.eta] using hm
  have hvol : (volume : Measure (ℝ × ℝ)) R = ENNReal.ofReal D * ENNReal.ofReal D := by
    dsimp only [R]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    congr 1 <;> congr 1 <;> ring
  have hRpos : 0 < P R := by
    refine (show 0 < ENNReal.ofReal k * (volume : Measure (ℝ × ℝ)) R by
      rw [hvol]
      exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr hk,
        ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr hD, ENNReal.ofReal_pos.mpr hD⟩⟩).trans_le ?_
    change _ ≤ ((volume.restrict T).withDensity (ENNReal.ofReal ∘ J)) R
    rw [withDensity_apply _ hR, Measure.restrict_restrict hR, inter_eq_left.mpr hsub,
      ← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) hR] with p hp
    exact ENNReal.ofReal_le_ofReal (hJmin p hp)
  have hclosed : T ⊆ closedTriangle 0 1 := fun _ h =>
    ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1, h.2.2.le⟩
  obtain ⟨M,hM⟩ := isCompact_closedTriangle.exists_bound_of_continuousOn hJ
  have hbound := weighted_integral_le hT volume (hJ.mono hclosed)
    (fun p hp => (le_abs_self (J p)).trans (by simpa [Real.norm_eq_abs] using hM p (hclosed hp)))
    (measurable_const : Measurable (fun _ : ℝ × ℝ => (1:ℝ≥0∞)))
  rw [lintegral_const, one_mul, lintegral_const, one_mul, Measure.restrict_apply_univ] at hbound
  have hvolT : (volume : Measure (ℝ × ℝ)) T ≤ 1 := by
    calc
      _ ≤ (volume : Measure (ℝ × ℝ)) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
        measure_mono fun _ hp => ⟨hp.1,hp.2.1⟩
      _ = 1 := by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; norm_num
  exact ⟨ne_of_gt (hRpos.trans_le (measure_mono (subset_univ _))),
    ne_of_lt ((hbound.trans (mul_le_of_le_one_right' hvolT)).trans_lt ENNReal.ofReal_lt_top)⟩

#print axioms mixed_adjacent_pair_mass

end GW.LEANFULLA
