import GW.LEANFULLB.FixedTruthCurvatureMoments
import Mathlib.Probability.Variance

/-! The curvature failure bound for one deterministic half-window. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX

noncomputable section

/-- Apply Chebyshev to the independent coordinate evaluations. -/
private theorem iid_curvature_upper_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    {M m v t : ℝ} (hM : ∀ a, ‖f a‖ ≤ M) (hm : (∫ a, f a ∂P) ≤ m)
    (hv : (∫ a, f a ^ 2 ∂P) ≤ v) (ht : 0 < t) (n : ℕ) :
    (Measure.pi fun _ : Fin n => P)
      {s | (n : ℝ)*m+t < ∑ i, f (s i)} ≤ ENNReal.ofReal ((n : ℝ)*v/t^2) := by
  let Q := Measure.pi fun _ : Fin n => P
  let X : Fin n → Rows Ω n → ℝ := fun i s => f (s i)
  let Z : Rows Ω n → ℝ := ∑ i, X i
  have hX (i : Fin n) : Measurable (X i) := hf.comp (measurable_pi_apply i)
  have hLp (i : Fin n) : MemLp (X i) 2 Q :=
    MemLp.of_bound (hX i).aestronglyMeasurable M (ae_of_all _ fun s => hM (s i))
  have hZ : MemLp Z 2 Q := memLp_finset_sum' _ (fun i _ => hLp i)
  have heval (i : Fin n) {g : Ω → ℝ} (hg : Measurable g) :
      (∫ s : Rows Ω n, g (s i) ∂Q) = ∫ a, g a ∂P := by
    have he := (measurable_pi_apply i : Measurable (fun s : Rows Ω n => s i))
    have hmapi := GW.BT3L_GAUSS.map_eval_pi (fun _ : Fin n => P) i
    calc
      _ = ∫ a, g a ∂(Q.map fun s => s i) :=
        (integral_map he.aemeasurable hg.aestronglyMeasurable).symm
      _ = _ := by rw [show Q.map (fun s => s i) = P from hmapi]
  have hmean : (∫ s, Z s ∂Q) ≤ (n : ℝ)*m := by
    simp only [Z, Finset.sum_apply]
    rw [integral_finset_sum _ fun i _ => (hLp i).integrable one_le_two]
    calc
      _ ≤ ∑ _i : Fin n, m := Finset.sum_le_sum fun i _ => (heval i hf).le.trans hm
      _ = _ := by simp
  have hvar : variance Z Q ≤ (n : ℝ)*v := by
    unfold Z
    rw [IndepFun.variance_sum (fun i _ => hLp i)]
    · calc
        _ ≤ ∑ _i : Fin n, v := by
          refine Finset.sum_le_sum fun i _ => (variance_le_expectation_sq (hX i).aestronglyMeasurable).trans ?_
          exact (heval i (hf.pow_const 2)).le.trans hv
        _ = _ := by simp
    · intro i _ j _ hij
      exact ((GW.BT3L_GAUSS.iIndepFun_eval_pi (fun _ : Fin n => P)).indepFun hij).comp hf hf
  refine (measure_mono ?_).trans ((meas_ge_le_variance_div_sq hZ ht).trans ?_)
  · intro s hs
    have hs' : (n : ℝ)*m+t < Z s := by
      simpa only [mem_setOf_eq, Z, Finset.sum_apply, X] using hs
    change t ≤ |Z s-(∫ s, Z s ∂Q)|
    linarith only [hs', hmean, le_abs_self (Z s-(∫ s, Z s ∂Q))]
  · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar (sq_nonneg t))

/-- A short gap is the only place where the truncated and full
inverse-square weights can differ. Both weights use the model's
maximum possible gap of one. -/
private theorem curvature_truncation_eq {y α γ : ℝ} {right : Bool} {c : Cell}
    (hγ : 0 < γ)
    (h : c ∉ (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell)) ''
      fixedTruthCurvaturePairs y α right (Icc 0 γ)) :
    fixedTruthCurvatureWeight y α right (Ioc 0 1) (fun d => ENNReal.ofReal (d⁻¹ ^ 2)) c =
    fixedTruthCurvatureWeight y α right (Icc γ 1) (fun d => ENNReal.ofReal (d⁻¹ ^ 2)) c := by
  classical
  rcases c with x | p | x
  · rfl
  · have he : p ∈ fixedTruthCurvaturePairs y α right (Ioc 0 1) ↔
        p ∈ fixedTruthCurvaturePairs y α right (Icc γ 1) := by
      constructor
      · intro hp
        have hgap : p.2-p.1 ∈ Ioc 0 1 := hp.1
        refine ⟨⟨?_, hgap.2⟩, hp.2⟩
        by_contra! hsmall
        exact h ⟨p, ⟨⟨hgap.1.le, hsmall.le⟩, hp.2⟩, rfl⟩
      · intro hp
        have hgap : p.2-p.1 ∈ Icc γ 1 := hp.1
        exact ⟨⟨hγ.trans_le hgap.1, hgap.2⟩, hp.2⟩
    simp only [fixedTruthCurvatureWeight, Sum.elim_inr, Sum.elim_inl]
    by_cases hp : p ∈ fixedTruthCurvaturePairs y α right (Icc γ 1) <;> simp [he, hp]
  · rfl

/-- The finite-sample failure bound for one half-window whenever
`γ² n α = 1` and the logarithmic term in the mean is bounded by
one. The bound includes the probability of discarding any row. -/
theorem fixed_truth_curvature_half_failure {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Icc 0 1)
    (hzero : J (y,y) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (right : Bool) (n : ℕ) {α γ : ℝ}, 0 < α → 0 < γ →
      γ ≤ 1 → (n : ℝ)*α*γ^2 = 1 → α*Real.log (1/γ) ≤ 1 →
      mixedSamples μ n
        {row | (4*K+1)*((n : ℝ)*α) <
          ∑ i, (fixedTruthCurvatureWeight y α right (Ioc 0 1)
            (fun d => ENNReal.ofReal (d⁻¹ ^ 2)) (row i)).toReal} ≤
          ENNReal.ofReal (4*K*(α+γ)) := by
  obtain ⟨K, hK, hmoment⟩ := fixed_truth_curvature_model_moments hμ hy hzero
  refine ⟨K, hK, fun right n α γ hα hγ hγ₁ hscale hlog => ?_⟩
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  let Q := Measure.pi fun _ : Fin n => P
  let x := (n : ℝ)*α
  let v := 2*K*α*(α*γ⁻¹ ^ 2+γ⁻¹)
  let A := (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell)) ''
    fixedTruthCurvaturePairs y α right (Icc 0 γ)
  let Z : Cell → ℝ≥0∞ := fixedTruthCurvatureWeight y α right (Icc γ 1)
    (fun d => ENNReal.ofReal (d⁻¹ ^ 2))
  let X : Cell → ℝ := fun c => (Z c).toReal
  have hA : MeasurableSet A := by
    rw [show A = Sum.inr '' (Sum.inl '' fixedTruthCurvaturePairs y α right (Icc 0 γ))
      from (image_image ..).symm]
    exact measurableSet_inr_image.mpr (measurableSet_inl_image.mpr
      (measurableSet_fixedTruthCurvaturePairs measurableSet_Icc))
  have hZ : Measurable Z :=
    measurable_fixedTruthCurvatureWeight measurableSet_Icc (measurable_id.inv.pow_const 2).ennreal_ofReal
  have hX : Measurable X := hZ.ennreal_toReal
  have hfinite (c : Cell) : Z c < ⊤ := by
    classical
    rcases c with x | p | x
    · simp [Z, fixedTruthCurvatureWeight]
    · by_cases h : p ∈ fixedTruthCurvaturePairs y α right (Icc γ 1) <;>
        simp [Z, fixedTruthCurvatureWeight, h]
    · simp [Z, fixedTruthCurvatureWeight]
  have hcap (c : Cell) : ‖X c‖ ≤ γ⁻¹ ^ 2 := by
    classical
    rcases c with x | p | x
    · simp [X, Z, fixedTruthCurvatureWeight, sq_nonneg]
    · by_cases hp : p ∈ fixedTruthCurvaturePairs y α right (Icc γ 1)
      · have hg : γ ≤ p.2-p.1 := hp.1.1
        have hd := hγ.trans_le hg
        simp only [X, Z, fixedTruthCurvatureWeight, Sum.elim_inr, Sum.elim_inl, indicator_of_mem hp,
          Real.norm_eq_abs, ENNReal.toReal_ofReal (sq_nonneg (p.2-p.1)⁻¹),
          abs_of_nonneg (sq_nonneg (p.2-p.1)⁻¹)]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hd.le) (inv_anti₀ hγ hg) 2
      · simp [X, Z, fixedTruthCurvatureWeight, hp, sq_nonneg]
    · simp [X, Z, fixedTruthCurvatureWeight, sq_nonneg]
  obtain ⟨hshort, hmean, hvar⟩ := hmoment right hα.le hγ hγ₁
  have hE : (∫ c, X c ∂P) ≤ 4*K*α := by
    change (∫ c, (Z c).toReal ∂P) ≤ _
    rw [integral_toReal hZ.aemeasurable (ae_of_all _ hfinite)]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmean).trans ?_
    rw [ENNReal.toReal_ofReal]
    · nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*K*α by positivity)]
    · have hlog₀ : 0 ≤ Real.log (1/γ) :=
        Real.log_nonneg ((le_div_iff₀ hγ).mpr (by simpa using hγ₁))
      positivity
  have hv₀ : 0 ≤ v := by dsimp [v]; positivity
  have hV : (∫ c, X c ^ 2 ∂P) ≤ v := by
    simp only [X, ← ENNReal.toReal_pow]
    rw [integral_toReal (hZ.pow_const 2).aemeasurable
      (ae_of_all _ fun c => ENNReal.pow_lt_top (hfinite c))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar).trans_eq
      (ENNReal.toReal_ofReal hv₀)
  have hscale' : x*γ^2 = 1 := hscale
  have hx : 0 < x :=
    pos_of_mul_pos_left (hscale'.symm ▸ zero_lt_one) (sq_nonneg γ)
  have hxi : x*γ = γ⁻¹ := by
    rw [← one_div, eq_div_iff hγ.ne']
    linear_combination hscale'
  have hinv : γ⁻¹ ^ 2 = x := by
    calc
      _ = (x*γ)*γ⁻¹ := by rw [hxi, pow_two]
      _ = x := by rw [mul_assoc, mul_inv_cancel₀ hγ.ne', mul_one]
  have hshort' : Q {row | ∃ i, row i ∈ A} ≤ ENNReal.ofReal (2*K*(α+γ)) := by
    have he : {row : Rows Cell n | ∃ i, row i ∈ A} = ⋃ i, (fun row : Rows Cell n => row i) ⁻¹' A := by
      ext row
      simp
    rw [he]
    calc
      _ ≤ ∑ i : Fin n, Q ((fun row : Rows Cell n => row i) ⁻¹' A) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin n, ENNReal.ofReal (2*K*α*(α+γ)*γ^2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Measure.map_apply (measurable_pi_apply i) hA,
          show Q.map (fun row => row i) = P from GW.BT3L_GAUSS.map_eval_pi (fun _ : Fin n => P) i]
        exact hshort
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        dsimp only [x] at hscale'
        linear_combination (2*K*(α+γ))*hscale'
  have ht : Q {row | (4*K+1)*x < ∑ i, X (row i)} ≤ ENNReal.ofReal (2*K*(α+γ)) := by
    rw [show (4*K+1)*x = (n : ℝ)*(4*K*α)+x by dsimp [x]; ring]
    refine (iid_curvature_upper_tail hX hcap hE hV hx n).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (sq_pos_of_ne_zero hx.ne')).mpr
    dsimp only [v]
    rw [hinv, ← hxi]
    exact le_of_eq (by dsimp [x]; ring)
  change Q {row | (4*K+1)*x < _} ≤ _
  refine (measure_mono (t := {row | ∃ i, row i ∈ A} ∪
    {row | (4*K+1)*x < ∑ i, X (row i)}) ?_).trans ((measure_union_le _ _).trans ?_)
  · intro row hrow
    by_cases he : ∃ i, row i ∈ A
    · exact Or.inl he
    · refine Or.inr ?_
      change (4*K+1)*x < ∑ i, X (row i)
      have heq (i : Fin n) := curvature_truncation_eq hγ (not_exists.mp he i)
      simpa only [X, Z, ← heq] using hrow
  · refine (add_le_add hshort' ht).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end
end GW.LEANFULLB
