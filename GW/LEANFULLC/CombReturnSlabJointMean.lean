import GW.LEANFULLC.CombReturnSlabMean
import GW.LEANFULLC.CombReturnRetainedMass

/-! One integrated sample event controls all three retained measures. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX

noncomputable def combReturnSlabSum {n : ℕ} (D : CombDesign) (j : ℕ)
    (h R : ℝ) (w : Sample n) : ℝ≥0∞ :=
  ∑ i : Fin 3, combReturnSlabIntegral D
    ((D.profileLink i).restrict (Icc (D.start j) (combReturnEnd D))) h R w

theorem comb_return_slab_sum_exception {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ (j : ℕ) {h R : ℝ},
      0 < h → R ≤ 1 → (n:ℝ)*h^3 = 1 →
      (∀ u ∈ Icc (D.start j) (combReturnEnd D), ∀ x ∈ Ioc h R,
        Ioc (u-x/2) (u+x/2) ⊆ combCheckpointBand) →
      LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
        combReturnSlabSum D j h R w ≤ ENNReal.ofReal (M*D.a j*h)) := by
  let C := max D.filler (8/D.theta)
  let c := (11/51840000:ℝ)*D.filler
  have hf : 0 < D.filler := hD.2.2.2.2.2.2.2.2.1
  have hC : 0 ≤ C := hf.le.trans (le_max_left _ _)
  have hc : 0 < c := mul_pos (by norm_num) hf
  let M := (3*C*(484/c)+1)/ε
  have hM : 0 < M := div_pos (by positivity) hε
  refine ⟨M,hM,?_⟩
  intro n hn j h R hh hR hscale hband
  let V := Icc (D.start j) (combReturnEnd D)
  let Q := sampleLaw μ id n
  let I (i : Fin 3) := combReturnSlabIntegral (n := n) D ((D.profileLink i).restrict V) h R
  let X := combReturnSlabSum (n := n) D j h R
  have hI i : Measurable (I i) := by
    letI := comb_profile_finite hD i
    exact measurable_combReturnSlabIntegral hD ((D.profileLink i).restrict V) h R
  have hX : Measurable X := Finset.measurable_sum _ fun i _ => hI i
  have ha := (comb_stage_positive hD j).1
  have hmean i : (∫⁻ w, I i w ∂Q) ≤ ENNReal.ofReal (C*D.a j*(484*h/c)) := by
    letI := comb_profile_finite hD i
    rw [ENNReal.ofReal_mul (mul_nonneg hC ha.le)]
    exact (comb_return_slab_integral_mean hD μ hμ (D.profileLink i) measurableSet_Icc
      hn hh hR hscale hband).trans (mul_le_mul_right' (comb_return_retained_mass hD j i) _)
  have hmeanX : (∫⁻ w, X w ∂Q) ≤ ENNReal.ofReal (3*C*(484/c)*D.a j*h) := by
    change (∫⁻ w, ∑ i : Fin 3, I i w ∂Q) ≤ _
    rw [lintegral_finset_sum _ fun i _ => hI i]
    refine (Finset.sum_le_sum fun i _ => hmean i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Fin.sum_univ_three]
    ring_nf
    exact le_rfl
  let t := ENNReal.ofReal (M*D.a j*h)
  have ht : t ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hbound : Q {w | t ≤ X w} ≤ ENNReal.ofReal ε := by
    refine (meas_ge_le_lintegral_div hX.aemeasurable ht ENNReal.ofReal_ne_top).trans ?_
    apply (ENNReal.div_le_iff ht ENNReal.ofReal_ne_top).2
    rw [← ENNReal.ofReal_mul hε.le]
    refine hmeanX.trans (ENNReal.ofReal_le_ofReal ?_)
    have hEq : ε*M = 3*C*(484/c)+1 := by dsimp [M]; field_simp [hε.ne',hc.ne']; ring
    rw [← mul_assoc, ← mul_assoc, hEq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le) hh.le
  exact ⟨{w | t ≤ X w}, measurableSet_le measurable_const hX,
    fun _ hw => le_of_lt (lt_of_not_ge hw), hbound⟩

#print axioms comb_return_slab_sum_exception

end GW.LEANFULLC
