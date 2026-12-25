import GW.LEANFULLC.AnnularStrip
import GW.LEANFULLC.DirectionalEnergy
import GW.LEANFULLC.Preliminary

/-! A positive diagonal in the regular strip provides a local marginal
floor in all three cases of Theorem 9. -/

open MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

open LEANUNIF

set_option maxHeartbeats 400000 in
/-- Each row in a positive square contains the same interval of partners. -/
theorem visitWeight_floor_of_positive_square {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x v, J (x,v) = J (v,x)) {K c l u : ℝ}
    (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, J p ∈ Icc 0 K)
    (hl : 0 ≤ l) (hu : u ≤ 1) (hlu : l ≤ u)
    (hsq : ∀ p ∈ Icc l u ×ˢ Icc l u, c ≤ J p) :
    ∀ v ∈ Icc l u, c * (u-l) ≤ visitWeight J v := by
  intro v hv
  let I := Icc (0 : ℝ) 1
  let U := Icc l u
  have hsubset : U ⊆ I := Icc_subset_Icc hl hu
  have hvI := hsubset hv
  have hf : Measurable (fun x => J (x,v)) := hJ.comp (measurable_id.prodMk measurable_const)
  have hi : IntegrableOn (fun x => J (x,v)) I := by
    have hiK : IntegrableOn (fun _ : ℝ => K) I volume :=
      integrableOn_const.2 (Or.inr (measure_Icc_lt_top (μ := volume)))
    refine hiK.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with x hx
    have hx₀ : 0 ≤ J (x,v) := (hcap (x,v) ⟨hx,hvI⟩).1
    rw [Real.norm_of_nonneg hx₀]
    exact (hcap (x,v) ⟨hx,hvI⟩).2
  have hp : c * (u-l) ≤ ∫ x in U, J (x,v) := by
    simpa only [U, Real.volume_real_Icc_of_le hlu] using
      (setIntegral_ge_of_const_le (μ := volume) measurableSet_Icc measure_Icc_lt_top.ne
        (fun x hx => hsq (x,v) ⟨hx,hv⟩) (hi.mono_set hsubset))
  have hmono := setIntegral_mono_set hi
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => (hcap (x,v) ⟨hx,hvI⟩).1)
    (Filter.Eventually.of_forall hsubset)
  have heq := pooledRowMass_eq_two_visitWeight hsym (fun p hp => (hcap p hp).1) hvI
  change 2 * (∫ x in I, J (x,v)) = 2 * visitWeight J v at heq
  linarith only [hp.trans hmono, heq]

/-- Choose the full square of half-width `6*D` used in S6.3. The
regularity and the marginal floor then hold on every smaller square
centred within distance `D` of the target. -/
theorem positive_annular_neighborhood {J : ℝ × ℝ → ℝ} {C γ : ℝ≥0} {y width K : ℝ}
    (hy : y ∈ Ioo 0 1) (hwidth : 0 < width) (hγ : 0 < γ)
    (hreg : HolderOnWith C γ J (diagonalStrip width)) (hdiag : 0 < J (y,y))
    (hJ : Measurable J) (hsym : ∀ x v, J (x,v) = J (v,x))
    (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, J p ∈ Icc 0 K) :
    ∃ D > 0, ∃ c > 0,
      0 < y-6*D ∧ y+6*D < 1 ∧ 12*D ≤ width ∧
      (∀ x ∈ Icc (y-6*D) (y+6*D), c ≤ visitWeight J x) ∧
      (∀ x ∈ Icc (y-D) (y+D), HolderOnWith C γ J (Icc (x-D) (x+D) ×ˢ Icc (x-D) (x+D))) := by
  have hcont := continuousAt_holder_diagonal hy hwidth hγ hreg
  obtain ⟨ρ, hρ, hnear⟩ := Metric.continuousAt_iff.mp hcont (J (y,y)/2) (by linarith)
  let D := min (min y (1-y)) (min width ρ) / 16
  have hD : 0 < D := div_pos (lt_min (lt_min hy.1 (by linarith [hy.2])) (lt_min hwidth hρ)) (by norm_num)
  have hDy : 16*D ≤ y := by dsimp [D]; linarith [min_le_left (min y (1-y)) (min width ρ), min_le_left y (1-y)]
  have hD₁ : 16*D ≤ 1-y := by dsimp [D]; linarith [min_le_left (min y (1-y)) (min width ρ), min_le_right y (1-y)]
  have hDw : 16*D ≤ width := by dsimp [D]; linarith [min_le_right (min y (1-y)) (min width ρ), min_le_left width ρ]
  have hDρ : 16*D ≤ ρ := by dsimp [D]; linarith [min_le_right (min y (1-y)) (min width ρ), min_le_right width ρ]
  have hpos (p : ℝ × ℝ) (hp : p ∈ Icc (y-6*D) (y+6*D) ×ˢ Icc (y-6*D) (y+6*D)) :
      J (y,y)/2 ≤ J p := by
    have hd : dist p (y,y) ≤ 6*D := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hh := hnear (hd.trans_lt (show 6*D < ρ by linarith))
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).1]
  refine ⟨D,hD,J (y,y)/2*((y+6*D)-(y-6*D)),mul_pos (half_pos hdiag) (by linarith),
    by linarith,by linarith,by linarith,?_ ,?_⟩
  · exact visitWeight_floor_of_positive_square hJ hsym hcap (by linarith) (by linarith)
      (by linarith) hpos
  · intro x hx
    exact hreg.mono (annular_square_in_diagonal_strip
      (by linarith [hx.1]) (by linarith [hx.2]) (by linarith))

#print axioms visitWeight_floor_of_positive_square
#print axioms positive_annular_neighborhood

end GW.LEANFULLC
