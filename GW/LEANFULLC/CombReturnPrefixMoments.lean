import GW.LEANFULLC.CombReturnPrefixHorizon
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Tail integration for the maxima used in (S10.10). -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The common crossing estimate at each positive integer horizon. -/
def CombReturnPrefixTail (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (n : ℕ) : Prop :=
  ∀ (H : ℕ), 0 < H → ∀ (v : ℝ), 0 ≤ v →
    μ {w | ∃ m : Fin (min n H + 1), v ≤ Z m w} ≤
      30 * ENNReal.ofReal (Real.exp (-(v^2/(1800*(H : ℝ)))))

/-- The largest positive excess over the linear penalty, including the empty prefix. -/
def combReturnPrefixMax (Z : ℕ → Ω → ℝ) (k : ℕ) (d : ℝ) (w : Ω) : ℝ :=
  ⨆ m : Fin (k+1), max (Z m w - (m.val : ℝ)*d) 0

theorem measurable_combReturnPrefixMax {Z : ℕ → Ω → ℝ} (hZ : ∀ m, Measurable (Z m))
    (k : ℕ) (d : ℝ) : Measurable (combReturnPrefixMax Z k d) :=
  Measurable.iSup fun m => ((hZ m).sub_const _).max measurable_const

omit [MeasurableSpace Ω] in
theorem combReturnPrefixMax_nonneg (Z : ℕ → Ω → ℝ) (k : ℕ) (d : ℝ) (w : Ω) :
    0 ≤ combReturnPrefixMax Z k d w := by
  obtain ⟨m, hm⟩ := exists_eq_ciSup_of_finite
    (f := fun m : Fin (k+1) => max (Z m w - (m.val : ℝ)*d) 0)
  rw [combReturnPrefixMax, ← hm]
  exact le_max_right _ _

omit [MeasurableSpace Ω] in
theorem combReturnPrefixMax_pos_iff {Z : ℕ → Ω → ℝ} {k : ℕ} {d : ℝ} {w : Ω}
    {v : ℝ} (hv : 0 < v) :
    v ≤ combReturnPrefixMax Z k d w ↔
      ∃ m : Fin (k+1), v + (m.val : ℝ)*d ≤ Z m w := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_eq_ciSup_of_finite
      (f := fun m : Fin (k+1) => max (Z m w - (m.val : ℝ)*d) 0)
    rw [combReturnPrefixMax, ← hm, le_max_iff] at h
    exact ⟨m, le_sub_iff_add_le.mp (h.resolve_right (not_le_of_gt hv))⟩
  · rintro ⟨m, hm⟩
    apply le_trans ((le_sub_iff_add_le.mpr hm).trans (le_max_left _ _))
    exact le_ciSup (f := fun j : Fin (k+1) => max (Z j w - (j.val : ℝ)*d) 0)
      (Finite.bddAbove_range _) m

theorem comb_return_conditional_has_prefix_tail {D : CombDesign} (h : D.allowed) {n : ℕ}
    (which : Option (Fin 3)) (label : Fin n → Fin 3) (u : Fin n → ℝ)
    (hu : ∀ j, u j ∈ combCheckpointBand) :
    CombReturnPrefixTail (Measure.pi fun j => combReturnRowKernel D (label j) (u j))
      (combReturnPrefixProcess D which label u) n :=
  fun _ hH _ hv => comb_return_conditional_prefix_tail h which label u hu hH hv

/-- The squared maximum has mean at most `54000 H`. Apply the tail
bound at `sqrt v` for the event that the square exceeds `v`. -/
theorem comb_return_prefix_second_moment {μ : Measure Ω} {Z : ℕ → Ω → ℝ} {n : ℕ}
    (hZ : ∀ m, Measurable (Z m)) (htail : CombReturnPrefixTail μ Z n)
    {H : ℕ} (hH : 0 < H) {d : ℝ} (hd : 0 ≤ d) :
    Integrable (fun w => combReturnPrefixMax Z (min n H) d w ^ 2) μ ∧
    (∫ w, combReturnPrefixMax Z (min n H) d w ^ 2 ∂μ) ≤ 54000*(H : ℝ) := by
  let M := combReturnPrefixMax Z (min n H) d
  let f (w : Ω) := M w ^ 2
  let a : ℝ := -(1/(1800*(H : ℝ)))
  have ha : a < 0 := by
    have : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    exact neg_neg_of_pos (by positivity)
  have hf : Measurable f := (measurable_combReturnPrefixMax hZ _ _).pow_const 2
  have hnn : ∀ w, 0 ≤ f w := fun _ => sq_nonneg _
  have hle (v : ℝ) (hv : 0 < v) :
      μ {w | v ≤ f w} ≤ ENNReal.ofReal (30*Real.exp (a*v)) := by
    have hincl : {w | v ≤ f w} ⊆ {w | ∃ m : Fin (min n H+1), Real.sqrt v ≤ Z m w} := by
      intro w hw
      have hs : Real.sqrt v ≤ M w := by
        rw [← Real.sqrt_sq (show 0 ≤ M w from combReturnPrefixMax_nonneg Z _ _ w)]
        exact Real.sqrt_le_sqrt hw
      obtain ⟨m, hm⟩ := (combReturnPrefixMax_pos_iff (Real.sqrt_pos.2 hv)).1 hs
      exact ⟨m, le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd)) hm⟩
    refine (measure_mono hincl).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 30), show ENNReal.ofReal 30 = 30 by norm_num]
    simpa only [Real.sq_sqrt hv.le, show -(v/(1800*(H : ℝ))) = a*v by dsimp [a]; ring] using htail H hH (Real.sqrt v) (Real.sqrt_nonneg _)
  have hg : IntegrableOn (fun v : ℝ => 30*Real.exp (a*v)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul _
  have hlin : (∫⁻ w, ENNReal.ofReal (f w) ∂μ) ≤ ENNReal.ofReal (54000*(H : ℝ)) := by
    rw [lintegral_eq_lintegral_meas_le μ (ae_of_all _ hnn) hf.aemeasurable]
    calc
      _ ≤ ∫⁻ v in Ioi 0, ENNReal.ofReal (30*Real.exp (a*v)) :=
        lintegral_mono_ae (ae_restrict_mem measurableSet_Ioi |>.mono hle)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun _ => by positivity),
          integral_const_mul, integral_exp_mul_Ioi ha]
        congr 1
        simp [a, div_eq_mul_inv]
        ring
  have hI : Integrable f μ :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).2
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hnn)]

#print axioms comb_return_conditional_has_prefix_tail
#print axioms comb_return_prefix_second_moment

end

end GW.LEANFULLC
