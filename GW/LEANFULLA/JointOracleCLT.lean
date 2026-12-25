import GW.LEANFULLA.JointOracleCovariance
import GW.LEANFULLA.FixedOracleFourier

/-! Joint finite-dimensional convergence of increments at distinct targets. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANI1 (cutoff eventually_cutoff_geometry)
open private scale_pos from GW.LEANJ2.SecondMoment
open private tendsto_mixed_trace_of_incrementLaw from GW.LEANFULLA.FixedOracleFourier

/-- Sample increments indexed by a finite list of cuts, each assigned to a target. -/
def mixedJointIncrementSum {d m : ℕ} (y z : Fin d → ℝ) (α : ℝ)
    (target : Fin m → Fin d) (s t : Fin m → ℝ) (n : ℕ) (w : CellSample n) (j : Fin m) : ℝ :=
  ∑ i, mixedOracleIncrement (y (target j)) α (z (target j)) (s j) (t j) n (w i)

theorem measurable_mixedJointIncrementSum {d m : ℕ} (y z : Fin d → ℝ) (α : ℝ)
    (target : Fin m → Fin d) (s t : Fin m → ℝ) (n : ℕ) :
    Measurable (mixedJointIncrementSum y z α target s t n) :=
  measurable_pi_lambda _ fun j => Finset.measurable_sum _ fun i _ =>
    (measurable_mixedOracleIncrement (y (target j)) α (z (target j)) (s j) (t j) n).comp
      (measurable_pi_apply i)

/-- The row covariance has a diagonal limit whenever the cuts at a common
target are disjoint. Across distinct targets it uses the joining-cell bound. -/
theorem tendsto_mixed_joint_row_covariance {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {d m : ℕ} {y z : Fin d → ℝ}
    (hy : ∀ j, y j ∈ Ioo 0 1) (hyinj : Injective y) {α : ℝ} (hα : 1/3 < α) (hα' : α < 1)
    {target : Fin m → Fin d} {s t : Fin m → ℝ} (hst : ∀ j, s j ≤ t j)
    (hsep : ∀ j l, j ≠ l → target j = target l → t j ≤ s l ∨ t l ≤ s j)
    (j l : Fin m) :
    let g := fun n j => mixedOracleIncrement (y (target j)) α (z (target j)) (s j) (t j) n
    Tendsto (fun n : ℕ => (n : ℝ) * ((∫ c, g n j c * g n l c ∂cellLaw μ) -
      (∫ c, g n j c ∂cellLaw μ) * (∫ c, g n l c ∂cellLaw μ))) atTop
      (𝓝 (if j = l then (2*J (y (target j), y (target j))/3)*(t j-s j) else 0)) := by
  intro g
  have hswap (n : ℕ) :
      ((∫ c, g n j c * g n l c ∂cellLaw μ) -
        (∫ c, g n j c ∂cellLaw μ) * (∫ c, g n l c ∂cellLaw μ)) =
      ((∫ c, g n l c * g n j c ∂cellLaw μ) -
        (∫ c, g n l c ∂cellLaw μ) * (∫ c, g n j c ∂cellLaw μ)) := by
    simp only [mul_comm]
  by_cases hjl : j = l
  · subst l
    have hsecond := tendsto_mixed_retained_oracle_second hμ (hy (target j)) hα (hst j) (z (target j))
    have hfirst : Tendsto (fun n : ℕ => (n : ℝ)*∫ c, g n j c ∂cellLaw μ)
        atTop (𝓝 ((2*J (y (target j),y (target j))/3)/2*
          ((t j-z (target j))^2-(s j-z (target j))^2))) := by
      simpa only [g,mixedOracleIncrement,integral_const_mul,mul_assoc] using
        tendsto_mixed_retained_oracle_mean hμ (hy (target j)) hα hα' (hst j) (z (target j))
    have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hcen := (hfirst.mul hfirst).mul hinv
    rw [mul_zero] at hcen
    have hcenter : Tendsto (fun n : ℕ => (n : ℝ) *
        ((∫ c, g n j c ∂cellLaw μ)*(∫ c, g n j c ∂cellLaw μ))) atTop (𝓝 0) := by
      refine hcen.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn₀]
      ring
    have hraw : Tendsto (fun n : ℕ => (n : ℝ)*∫ c, g n j c ^ 2 ∂cellLaw μ) atTop
        (𝓝 ((2*J (y (target j), y (target j))/3)*(t j-s j))) := by
      simpa only [g, mixedOracleIncrement, mul_pow, integral_const_mul] using hsecond
    simpa only [if_pos rfl, mul_sub, sub_zero, pow_two] using hraw.sub hcenter
  · rw [if_neg hjl]
    by_cases htgt : target j = target l
    · rcases hsep j l hjl htgt with hj | hl
      · simpa only [g, ← htgt] using tendsto_mixed_retained_oracle_cross_covariance hμ
          (hy (target j)) hα hα' (hst j) hj (hst l) (z (target j))
      · simp_rw [hswap]
        simpa only [g, htgt] using tendsto_mixed_retained_oracle_cross_covariance hμ
          (hy (target l)) hα hα' (hst l) hl (hst j) (z (target l))
    · rcases lt_or_gt_of_ne (hyinj.ne htgt) with hj | hl
      · exact tendsto_mixed_distinct_window_covariance hμ (hy (target j)) (hy (target l))
          hj hα hα' (hst j) (hst l) (z (target j)) (z (target l))
      · simp_rw [hswap]
        exact tendsto_mixed_distinct_window_covariance hμ (hy (target l)) (hy (target j))
          hl hα hα' (hst l) (hst j) (z (target l)) (z (target j))

set_option maxHeartbeats 600000 in
/-- A common sample gives the joint Gaussian increments once the comparison
law has the indicated diagonal Gaussian characteristic function. -/
theorem tendsto_mixed_joint_oracle_increments_of_gaussian {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {d m : ℕ}
    {y z : Fin d → ℝ} (hy : ∀ j, y j ∈ Ioo 0 1) (hyinj : Injective y)
    {α : ℝ} (hα : 1/3 < α) (hα' : α < 1)
    {target : Fin m → Fin d} {s t : Fin m → ℝ} (hst : ∀ j, s j ≤ t j)
    (hsep : ∀ j l, j ≠ l → target j = target l → t j ≤ s l ∨ t l ≤ s j)
    {Θ : Type} [MeasurableSpace Θ] (Q : ProbabilityMeasure Θ)
    {B : Fin m → Θ → ℝ} (hB : ∀ j, Measurable (B j))
    (hGaussian : ∀ a : Fin m → ℝ,
      charFun ((Q : Measure Θ).map (fun w => ∑ j, a j * B j w)) 1 =
        Complex.exp (-(↑(∑ j, a j ^ 2 * ((2*J (y (target j),y (target j))/3)*(t j-s j)) : ℝ) : ℂ) / 2)) :
    let D := fun j => (2*J (y (target j),y (target j))/3)/2*
      ((t j-z (target j))^2-(s j-z (target j))^2)
    Tendsto (fun n => (mixedOracleSampleProbability hμ n).map
      (measurable_mixedJointIncrementSum y z α target s t n).aemeasurable) atTop
      (𝓝 (Q.map (measurable_pi_lambda _ (fun j => (hB j).add_const (D j))).aemeasurable)) := by
  classical
  intro D
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  let g n j := mixedOracleIncrement (y (target j)) α (z (target j)) (s j) (t j) n
  let Good (n : ℕ) : Prop := 1 < (n : ℝ) ∧ 0 < cutoff α n ∧
    ∀ j, cutoff α n ≤ y j ∧ cutoff α n ≤ 1-y j ∧
      |y j+LEANI1.scale n*z j-y j| ≤ cutoff α n/2
  have hα₀ : 0 < α := by linarith
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hgood : ∀ᶠ n in atTop, Good n := by
    have hwin (j : Fin d) := eventually_cutoff_geometry (z := z j) (R := 0)
      (hy j).1 (hy j).2 hα₀
    filter_upwards [hN.eventually_gt_atTop 1, eventually_all.mpr hwin] with n hn hwin
    exact ⟨hn, mul_pos (scale_pos hn) (Real.rpow_pos_of_pos (Real.log_pos hn) α), fun j => ⟨(hwin j).2.1, (hwin j).2.2.1, (hwin j).2.2.2.1⟩⟩
  let C n (c : Cell) (j : Fin m) := if Good n then g n j c else 0
  have hC n j : Measurable (fun c => C n c j) := by
    by_cases h : Good n
    · simpa only [C, if_pos h] using
        measurable_mixedOracleIncrement (y (target j)) α (z (target j)) (s j) (t j) n
    · simp only [C, if_neg h, measurable_const]
  let ζ n := if Good n then 2*LEANI1.scale n/cutoff α n else 0
  have hζ n : 0 ≤ ζ n := by
    by_cases h : Good n
    · rw [show ζ n = _ from if_pos h]
      exact div_nonneg (mul_nonneg (by norm_num) (scale_pos h.1).le) h.2.1.le
    · simp [ζ,h]
  have hζ₀ : Tendsto ζ atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_neg_atTop hα₀).comp (Real.tendsto_log_atTop.comp hN)).const_mul 2
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hgood] with n h
    have hl := Real.log_pos h.1
    change 2*Real.log n ^ (-α) = ζ n
    simp only [ζ,if_pos h,cutoff,Real.rpow_neg hl.le]
    field_simp [(scale_pos h.1).ne',(Real.rpow_pos_of_pos hl α).ne']
    ring
  have hcap n c j : |C n c j| ≤ ζ n := by
    by_cases h : Good n
    · obtain ⟨hlo, hhi, hz⟩ := h.2.2 (target j)
      simp only [C, if_pos h, ζ]
      change |LEANI1.scale n * mixedMovingOracle (y (target j)) (cutoff α n) _
        (fun _ => y (target j)+LEANI1.scale n*z (target j)) c| ≤ _
      rw [abs_mul, abs_of_pos (scale_pos h.1),
        show 2*LEANI1.scale n/cutoff α n = LEANI1.scale n*(2/cutoff α n) by ring]
      exact mul_le_mul_of_nonneg_left
        (abs_mixedMovingOracle_le h.2.1 hlo hhi (fun _ _ => hz) c) (scale_pos h.1).le
    · simp [C,ζ,h]
  let mean n j := ∫ c, C n c j ∂cellLaw μ
  let Xcell n (c : Cell) (j : Fin m) := C n c j - mean n j
  let X n (i : Fin n) (w : CellSample n) := Xcell n (w i)
  have hcm n j : Measurable (fun c => Xcell n c j) := (hC n j).sub measurable_const
  have hm n : Measurable (Xcell n) := measurable_pi_lambda _ (hcm n)
  let P := cellSampleLaw μ
  have hint n (i : Fin n) (f : Cell → ℝ) (hf : Measurable f) :
      (∫ w : CellSample n, f (w i) ∂P n) = ∫ c, f c ∂cellLaw μ := by
    rw [← (cell_sample_iid μ n).2 i,
      integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]
  have hInt n j : Integrable (fun c => C n c j) (cellLaw μ) :=
    ⟨(hC n j).aestronglyMeasurable, hasFiniteIntegral_of_bounded
      (ae_of_all _ fun c => by simpa only [Real.norm_eq_abs] using hcap n c j)⟩
  have hzero n i j : ∫ w, X n i w j ∂P n = 0 := by
    rw [show (fun w => X n i w j) = (fun w => Xcell n (w i) j) from rfl,
      hint n i _ (hcm n j)]
    change (∫ c, C n c j - mean n j ∂cellLaw μ) = 0
    rw [integral_sub (hInt n j) (integrable_const _)]
    simp [mean]
  have hX n i j : ∀ᵐ w ∂P n, |X n i w j| ≤ 2*ζ n := by
    have hmean : |mean n j| ≤ ζ n := by
      rw [← Real.norm_eq_abs]
      have hb : ∀ᵐ c ∂cellLaw μ, ‖C n c j‖ ≤ ζ n :=
        ae_of_all _ fun c => by simpa only [Real.norm_eq_abs] using hcap n c j
      simpa [mean] using norm_integral_le_of_norm_le (integrable_const (ζ n)) hb
    refine ae_of_all _ fun w => ?_
    change |C n (w i) j - mean n j| ≤ 2*ζ n
    exact (abs_sub _ _).trans (by linarith [hcap n (w i) j])
  let v (j : Fin m) := Real.toNNReal ((2*J (y (target j),y (target j))/3)*(t j-s j))
  have hv j : (v j : ℝ) = (2*J (y (target j),y (target j))/3)*(t j-s j) := by
    have hj := hμ.2.2.2.2.2.2.1 (y (target j),y (target j))
      ⟨Ioo_subset_Icc_self (hy _),Ioo_subset_Icc_self (hy _),le_rfl⟩
    exact Real.coe_toNNReal _ (mul_nonneg (by positivity) (sub_nonneg.mpr (hst j)))
  have hcov j l : Tendsto (fun n => ∑ i, ∫ w, X n i w j * X n i w l ∂P n)
      atTop (𝓝 (if j = l then (v j : ℝ) else 0)) := by
    simp only [hv]
    refine (tendsto_mixed_joint_row_covariance hμ (z := z) hy hyinj hα hα' hst hsep j l).congr' ?_
    filter_upwards [hgood] with n hn
    have he (i : Fin n) : (∫ w, X n i w j * X n i w l ∂P n) =
        (∫ c, C n c j * C n c l ∂cellLaw μ) - mean n j * mean n l := by
      rw [show (fun w => X n i w j * X n i w l) =
        (fun w => Xcell n (w i) j * Xcell n (w i) l) from rfl,
        hint n i _ ((hcm n j).mul (hcm n l))]
      apply LEANFCLT.integral_centered_mul (hInt n j) (hInt n l)
      exact ⟨((hC n j).mul (hC n l)).aestronglyMeasurable,
        hasFiniteIntegral_of_bounded (C := ζ n * ζ n) (ae_of_all _ fun c => by
          simpa only [Real.norm_eq_abs, abs_mul] using
            mul_le_mul (hcap n c j) (hcap n c l) (abs_nonneg _) (hζ n))⟩
    simp only [he, mean, C, if_pos hn, g, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  let targetVec (w : Θ) := (WithLp.equiv 2 (Fin m → ℝ)).symm (fun j => B j w)
  have htarget : Measurable targetVec :=
    (PiLp.continuous_equiv_symm 2 _).measurable.comp (measurable_pi_lambda _ hB)
  have hchar := LEANFCLT3.charFun_of_diagonal_gaussian_kernel Q v hB (by
    simpa only [hv] using hGaussian)
  obtain ⟨hmSum,hweak⟩ := LEANFCLT2.tendsto_incrementLaw_bounded_array
    (Ω := CellSample) P X (fun n i => (hm n).comp (measurable_pi_apply i))
    (fun n => (cell_sample_iid μ n).1.comp (fun _ => Xcell n) (fun _ => hm n)) hzero
    (fun n => mul_nonneg (by norm_num) (hζ n))
    (by simpa only [mul_zero] using hζ₀.const_mul 2) hX v hcov
    (Q.map htarget.aemeasurable) hchar
  let drift (n : ℕ) j := (n : ℝ)*∫ c, g n j c ∂cellLaw μ
  have hdrift j : Tendsto (fun n => drift n j) atTop (𝓝 (D j)) := by
    simpa only [drift,D,g,mixedOracleIncrement,integral_const_mul,mul_assoc] using
      tendsto_mixed_retained_oracle_mean hμ (hy (target j)) hα hα' (hst j) (z (target j))
  have hlim := tendsto_mixed_trace_of_incrementLaw (mixedOracleSampleProbability hμ) Q
    hmSum htarget hweak (WithLp.equiv 2 _) (PiLp.continuous_equiv 2 _) hdrift
  refine hlim.congr' ?_
  filter_upwards [hgood] with n hn
  apply Subtype.ext
  change Measure.map _ (P n) = Measure.map _ (P n)
  apply Measure.map_congr
  refine ae_of_all _ fun w => ?_
  funext j
  change (∑ i, (C n (w i) j - mean n j)) + drift n j = _
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mean, C, if_pos hn, drift, sub_add_cancel, mixedJointIncrementSum, g]

#print axioms tendsto_mixed_joint_row_covariance
#print axioms tendsto_mixed_joint_oracle_increments_of_gaussian

end GW.LEANFULLA
