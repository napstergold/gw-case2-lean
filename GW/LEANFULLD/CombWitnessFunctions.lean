import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter Function MeasureTheory Set
open scoped ContDiff

namespace GW.LEANFULLD

noncomputable section

private def plateau (l u w : ℝ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((x - l) / w) * Real.smoothTransition ((u - x) / w)

private theorem plateau_smooth (l u w : ℝ) : ContDiff ℝ ∞ (plateau l u w) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const w)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const w))

private theorem plateau_range (l u w x : ℝ) : 0 ≤ plateau l u w x ∧ plateau l u w x ≤ 1 := by
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)

private theorem plateau_support {l u w : ℝ} (hw : 0 < w) :
    tsupport (plateau l u w) ⊆ Icc l u := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra h
  apply hx
  simp only [mem_Icc, not_and_or, not_le] at h
  rcases h with h | h
  · simp [plateau, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hw.le)]
  · simp [plateau, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hw.le)]

private theorem plateau_one {l u w x : ℝ} (hw : 0 < w)
    (hx : x ∈ Icc (l + w) (u - w)) : plateau l u w x = 1 := by
  have hl : 1 ≤ (x - l) / w := (le_div_iff₀ hw).mpr (by linarith [hx.1])
  have hu : 1 ≤ (u - x) / w := (le_div_iff₀ hw).mpr (by linarith [hx.2])
  simp [plateau, Real.smoothTransition.one_of_one_le hl, Real.smoothTransition.one_of_one_le hu]

def witnessBump : ℝ → ℝ := plateau (1 / 100) (9 / 100) (1 / 100)

theorem witnessBump_properties :
    ContDiff ℝ ∞ witnessBump ∧ tsupport witnessBump ⊆ Ioo 0 (1 / 10 : ℝ) ∧
      (∀ x, 0 ≤ witnessBump x ∧ witnessBump x ≤ 1) ∧
      (∀ x ∈ Icc (1 / 40 : ℝ) (3 / 40), witnessBump x = 1) := by
  refine ⟨plateau_smooth .., (plateau_support (by norm_num)).trans ?_, (fun x => plateau_range _ _ _ x), ?_⟩
  · exact Icc_subset_Ioo (by norm_num) (by norm_num)
  · intro x hx
    exact plateau_one (by norm_num) ⟨by linarith [hx.1], by linarith [hx.2]⟩

private def peakProfile (d : ℝ) : ℝ → ℝ :=
  plateau (1 / 20 - d / 2) (1 / 20 + d / 2) (d / 8)

def witnessPeak (d : ℝ) (x : ℝ) : ℝ :=
  (∫ y, peakProfile d y)⁻¹ * peakProfile d x

theorem witnessPeak_properties {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ ∞ (witnessPeak d) ∧
      tsupport (witnessPeak d) ⊆ Icc (1 / 20 - d / 2) (1 / 20 + d / 2) ∧
      (∀ x, 0 ≤ witnessPeak d x ∧ witnessPeak d x ≤ 2 / d) ∧
      (∫ x, witnessPeak d x) = 1 := by
  let l : ℝ := 1 / 20 - d / 2
  let u : ℝ := 1 / 20 + d / 2
  let w : ℝ := d / 8
  have hw : 0 < w := by dsimp [w]; positivity
  have hsupport : tsupport (peakProfile d) ⊆ Icc l u := plateau_support hw
  have hsmooth : ContDiff ℝ ∞ (peakProfile d) := plateau_smooth ..
  have hrange : ∀ x, 0 ≤ peakProfile d x ∧ peakProfile d x ≤ 1 := fun x => plateau_range _ _ _ x
  have hcompact : HasCompactSupport (peakProfile d) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hsupport
  have hint : Integrable (peakProfile d) := hsmooth.continuous.integrable_of_hasCompactSupport hcompact
  let s := Icc (l + w) (u - w)
  have hsub : (s.indicator (fun _ => (1 : ℝ))) ≤ peakProfile d := by
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, show peakProfile d x = 1 from plateau_one hw hx]
    · rw [indicator_of_not_mem hx]
      exact (hrange x).1
  have hmass : 3 * d / 4 ≤ ∫ x, peakProfile d x := by
    calc
      _ = ∫ x, s.indicator (fun _ => (1 : ℝ)) x := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
          Real.volume_Icc, ENNReal.toReal_ofReal (by dsimp [l, u, w]; linarith)]
        simp only [smul_eq_mul, mul_one]
        dsimp [l, u, w]
        ring
      _ ≤ _ := integral_mono_of_nonneg
        (Eventually.of_forall (fun x => indicator_nonneg (fun _ _ => zero_le_one) _))
        hint (Eventually.of_forall hsub)
  have hpos : 0 < ∫ x, peakProfile d x := (by linarith : 0 < 3 * d / 4).trans_le hmass
  refine ⟨contDiff_const.mul hsmooth, ?_, ?_, ?_⟩
  · apply (closure_mono _).trans hsupport
    intro x hx
    exact (mul_ne_zero_iff.mp hx).2
  · intro x
    refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (hrange x).1, ?_⟩
    calc
      witnessPeak d x ≤ (∫ y, peakProfile d y)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (hrange x).2 (inv_nonneg.mpr hpos.le)
      _ ≤ 2 / d := by
        rw [mul_one, inv_eq_one_div, div_le_div_iff₀ hpos hd]
        linarith
  · unfold witnessPeak
    rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

#print axioms witnessBump_properties
#print axioms witnessPeak_properties

end
end GW.LEANFULLD
