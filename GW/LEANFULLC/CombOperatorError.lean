import GW.LEANFULLC.CombJumpError

/-! Uniform approximation of the core operator in S10.2. -/

open MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

noncomputable section

open private actual_schur_measurable actual_schur_upper from GW.LEANFULLC.CombRegularized
open private core_value_bound from GW.LEANFULLC.CombRegularizedBounds

private theorem comb_schur_row_mul_integrable {D : CombDesign} (h : D.allowed)
    (i : Fin 3) (removed : Set ℝ) {x M V : ℝ} (hx : x ∈ core i)
    (hM : ∀ y ∈ core i, combEliminatedKernel D i removed x y ≤ M)
    {v : ℝ → ℝ} (hv : Measurable v) (hvB : ∀ y ∈ core i, |v y| ≤ V) :
    Integrable (fun y => combEliminatedKernel D i removed x y * v y) (combCoreLaw i) ∧
    |∫ y, combEliminatedKernel D i removed x y * v y ∂combCoreLaw i| ≤
      M*V*(combCoreLaw i).real univ := by
  have hkm : Measurable (combEliminatedKernel D i removed x) :=
    (actual_schur_measurable h i removed).comp (measurable_const.prodMk measurable_id)
  have hb : ∀ᵐ y ∂combCoreLaw i, ‖combEliminatedKernel D i removed x y * v y‖ ≤ M*V := by
    filter_upwards [comb_core_ae i] with y hy
    have hn := (by norm_num : (0:ℝ) ≤ 1/105).trans (comb_actual_core_kernel_floor h i removed hx hy)
    rw [norm_mul, Real.norm_of_nonneg hn, Real.norm_eq_abs]
    exact mul_le_mul (hM _ hy) (hvB _ hy) (abs_nonneg _) (hn.trans (hM _ hy))
  refine ⟨(integrable_const _).mono' (hkm.mul hv).aestronglyMeasurable hb, ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const hb

/-- The two core operators differ by at most the smoothing and
denominator error, uniformly over the eliminated set. -/
theorem comb_core_operator_error {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ C ≥ (0:ℝ), ∀ (removed : Set ℝ) {u v : ℝ → ℝ} {ε : ℝ} {L : ℝ≥0},
      0 < ε → ε ≤ 1/10 → Measurable u → Continuous v →
      LipschitzOnWith L u (core i) → LipschitzOnWith L v (core i) →
      (∀ x ∈ core i, |u x-v x| ≤ (L:ℝ)*ε) →
      ∀ x ∈ core i,
        |combUnregularizedApply D i removed u x - combRegularizedApply D i removed ε v x| ≤
          C*L*ε*(1+Real.log (1/ε)) := by
  obtain ⟨M,hM⟩ := actual_schur_upper h i
  obtain ⟨P,hP,hPB⟩ := core_value_bound i (comb_core_diagonal_continuous h i)
  let m := (combCoreLaw i).real univ
  have hm : 0 ≤ m := measureReal_nonneg
  have hk := (comb_kappa_pos h).le
  let C := P + (max M 0)*m + 6*D.kappa
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (add_nonneg hP (mul_nonneg (le_max_right _ _) hm)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro removed u v ε L hε hε₁ hum hv huL hvL hclose x hx
  obtain ⟨U,_,hU⟩ := core_value_bound i huL.continuousOn
  obtain ⟨V,_,hV⟩ := core_value_bound i hvL.continuousOn
  have hK (y) (hy : y ∈ core i) :
      combEliminatedKernel D i removed x y ≤ max M 0 :=
    (hM removed x y hx hy).trans (le_max_left _ _)
  let S := combEliminatedKernel D i removed x
  let I := fun (a : ℝ → ℝ) => ∫ y, S y * a y ∂combCoreLaw i
  have hu := (comb_schur_row_mul_integrable h i removed hx hK hum hU).1
  have hvI := (comb_schur_row_mul_integrable h i removed hx hK hv.measurable hV).1
  have hsub : I u - I v = I (u-v) := by
    simp only [I, Pi.sub_apply, mul_sub]
    exact (integral_sub hu hvI).symm
  have hs : |I u-I v| ≤ (max M 0)*m*((L:ℝ)*ε) := by
    rw [hsub]
    have hh := (comb_schur_row_mul_integrable h i removed hx hK
      (hum.sub hv.measurable) hclose).2
    exact hh.trans_eq (by dsimp [m]; ring)
  have hp : |combCoreDiagonal D i x * (u x-v x)| ≤ P*((L:ℝ)*ε) := by
    rw [abs_mul]
    exact mul_le_mul (hPB x hx) (hclose x hx) (abs_nonneg _) hP
  let J := fun (a : ℝ → ℝ) => ∫ y, combInternalComponent D i (x,y) *
    ((a x-a y)/|x-y|) ∂combCoreLaw i
  let K := fun (a : ℝ → ℝ) => ∫ y, combCoreWeight D i x y *
    ((a x-a y)/(|x-y|+ε)) ∂combCoreLaw i
  have hj : |J u-K v| ≤ 6*D.kappa*L*ε*Real.log (1/ε) :=
    comb_core_jump_error h i hε hε₁ huL hvL hclose hx
  have hxform : combUnregularizedApply D i removed u x - combRegularizedApply D i removed ε v x =
      (combCoreDiagonal D i x * (u x-v x) - (I u-I v)) + (J u-K v) := by
    rw [combUnregularizedApply, comb_regularized_row_form h i removed hε hv hx]
    change (combCoreDiagonal D i x * u x - I u + J u) -
      (combCoreDiagonal D i x * v x - I v + K v) = _
    ring
  rw [hxform]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hp hs)) hj) |>.trans ?_
  have hlog : 0 ≤ Real.log (1/ε) :=
    Real.log_nonneg ((le_div_iff₀ hε).2 (by linarith only [hε₁]))
  have h₂ : 0 ≤ 6*D.kappa*(L:ℝ)*ε + (P+(max M 0)*m)*(L:ℝ)*ε*Real.log (1/ε) := by
    have hmax : 0 ≤ max M 0 := le_max_right _ _
    positivity
  dsimp [C]
  nlinarith only [h₂]

#print axioms comb_core_operator_error

open private comb_link_test_bound from GW.LEANFULLC.CombPopulationLink

/-- The same uniform approximation error controls the retained term
in (S10.5) at every separated second visit. -/
theorem comb_core_link_test_error (i : Fin 3)
    {p u v : ℝ → ℝ} (hp : Measurable p) (hu : Measurable u) (hv : Measurable v)
    {P U V E z : ℝ} (hP : 0 ≤ P)
    (hpB : ∀ x ∈ core i, |p x| ≤ P)
    (huB : ∀ x ∈ core i, |u x| ≤ U) (hvB : ∀ x ∈ core i, |v x| ≤ V)
    (hclose : ∀ x ∈ core i, |u x-v x| ≤ E)
    (hz : z ∈ Icc (68/100 : ℝ) (87/100)) :
    |combLinkTest (combCoreLaw i) p u z - combLinkTest (combCoreLaw i) p v z| ≤
      P*E/(2/25)*(combCoreLaw i).real univ := by
  have hui := comb_link_slice_integrable i hp hu hP hpB huB hz
  have hvi := comb_link_slice_integrable i hp hv hP hpB hvB hz
  have hsub : combLinkTest (combCoreLaw i) p u z - combLinkTest (combCoreLaw i) p v z =
      combLinkTest (combCoreLaw i) p (u-v) z := by
    unfold combLinkTest
    rw [← integral_sub hui hvi]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring
  rw [hsub]
  exact comb_link_test_bound i hP hpB hclose hz

#print axioms comb_core_link_test_error

end

end GW.LEANFULLC
