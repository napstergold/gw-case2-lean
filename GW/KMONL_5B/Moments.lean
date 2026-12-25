import GW.KMONL_5B.WindowLaw
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The first two cumulants of the concrete Poisson window score. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.KMONL_5B

variable {α : Type*} [MeasurableSpace α]

/-- A sum over the actual marks in the configuration. -/
def markSum (f : α → ℝ) (w : Configuration α) : ℝ :=
  ∑ i, f (w.2 i)

theorem measurable_markSum {f : α → ℝ} (hf : Measurable f) : Measurable (markSum f) :=
  measurable_configuration_fun fun n => by
    change Measurable (fun x : Fin n → α => ∑ i, f (x i))
    exact Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)

/-- Bounded marks have all exponential moments under the finite intensity. -/
private theorem integrable_markExp (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (t : ℝ) :
    Integrable (fun x => Real.exp (t * f x)) μ := by
  apply Integrable.of_mem_Icc 0 (Real.exp (|t| * B))
    (Real.continuous_exp.measurable.comp (hf.const_mul t)).aemeasurable
  refine ae_of_all _ fun x => ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
  calc
    t * f x ≤ |t * f x| := le_abs_self _
    _ = |t| * |f x| := abs_mul _ _
    _ ≤ |t| * B := mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)

/-- The normalizing exponential series turns the compound score's cumulant
generator into the integral of the single-mark exponential minus one. -/
theorem intensityPoisson_markSum_cgf (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    integrableExpSet (markSum f) (intensityPoisson μ) = univ ∧
      cgf (markSum f) (intensityPoisson μ) = fun t => mgf f μ t - μ.real univ := by
  have hgen (t : ℝ) :
      (∫⁻ w, ENNReal.ofReal (Real.exp (t * markSum f w)) ∂intensityPoisson μ) =
        ENNReal.ofReal (Real.exp (mgf f μ t - μ.real univ)) := by
    let F := fun x => Real.exp (t * f x)
    have hF : Measurable F := Real.continuous_exp.measurable.comp (hf.const_mul t)
    have hFpos : 0 ≤ᵐ[μ] F := ae_of_all _ fun _ => (Real.exp_pos _).le
    have hFint := (integrable_markExp μ hf hB t).2
    have hFinite := (hasFiniteIntegral_iff_ofReal hFpos).mp hFint
    have h := intensityPoisson_generating μ hF.ennreal_ofReal hFinite.ne
    have hfactor (w : Configuration α) :
        ENNReal.ofReal (Real.exp (t * markSum f w)) = ∏ i, ENNReal.ofReal (F (w.2 i)) := by
      rw [markSum, Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    simp_rw [hfactor]
    rwa [← integral_eq_lintegral_of_nonneg_ae hFpos hF.aestronglyMeasurable] at h
  have hMeas (t : ℝ) : Measurable (fun w => Real.exp (t * markSum f w)) :=
    Real.continuous_exp.measurable.comp ((measurable_markSum hf).const_mul t)
  constructor
  · refine Set.eq_univ_of_forall fun t => ?_
    have hpos : 0 ≤ᵐ[intensityPoisson μ] fun w => Real.exp (t * markSum f w) :=
      ae_of_all _ fun _ => (Real.exp_pos _).le
    exact ⟨(hMeas t).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hpos).mpr (by rw [hgen]; exact ENNReal.ofReal_lt_top)⟩
  · funext t
    unfold cgf
    rw [show mgf (markSum f) (intensityPoisson μ) t = _ from
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (hMeas t).aestronglyMeasurable, hgen,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- Under a finite Poisson intensity, the first cumulant is the intensity
integral of the mark and the second is the intensity integral of its square. -/
theorem intensityPoisson_markSum_moments (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    MemLp (markSum f) 2 (intensityPoisson μ) ∧
      (∫ w, markSum f w ∂intensityPoisson μ) = ∫ x, f x ∂μ ∧
      variance (markSum f) (intensityPoisson μ) = ∫ x, f x ^ 2 ∂μ := by
  let X := markSum f
  let Q := intensityPoisson μ
  obtain ⟨ht, hcgf⟩ := intensityPoisson_markSum_cgf μ hf hB
  have hQ : 0 ∈ interior (integrableExpSet X Q) := by
    change 0 ∈ interior (integrableExpSet (markSum f) (intensityPoisson μ))
    simp [ht]
  have hμ : 0 ∈ interior (integrableExpSet f μ) := by
    have : integrableExpSet f μ = univ :=
      Set.eq_univ_of_forall fun t => integrable_markExp μ hf hB t
    simp [this]
  have hLp : MemLp X 2 Q := memLp_of_mem_interior_integrableExpSet hQ 2
  have hd : deriv (cgf X Q) = deriv (mgf f μ) := by
    funext t
    change deriv (cgf (markSum f) (intensityPoisson μ)) t = _
    rw [hcgf, deriv_sub_const]
  have hmean : (∫ w, X w ∂Q) = ∫ x, f x ∂μ := by
    rw [← deriv_mgf_zero hμ, ← hd, deriv_cgf_zero hQ, measureReal_univ_eq_one, div_one]
  have hsecond : iteratedDeriv 2 (cgf X Q) 0 = ∫ x, f x ^ 2 ∂μ := by
    change _ = ∫ x, (f ^ 2) x ∂μ
    rw [← iteratedDeriv_mgf_zero hμ 2]
    have twoDerivs (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [twoDerivs, twoDerivs, hd]
  refine ⟨hLp, hmean, ?_⟩
  rw [← hsecond, iteratedDeriv_two_cgf hQ, deriv_cgf_zero hQ, variance_def' hLp]
  simp [mgf_zero]

/-- The exact log likelihood score, its first two moments under the alternate
window law, and the inverse change of measure used for a lower-tail transfer. -/
theorem intensityPoisson_logLikelihood {original tilted : Measure α}
    [IsFiniteMeasure original] [IsFiniteMeasure tilted]
    {ℓ : α → ℝ} (hℓ : Measurable ℓ) {B : ℝ} (hB : ∀ x, |ℓ x| ≤ B)
    (hintensity : original = tilted.withDensity (fun x => ENNReal.ofReal (Real.exp (-ℓ x)))) :
    let d := tilted.real univ - original.real univ
    let L := fun w => markSum ℓ w - d
    let Q := intensityPoisson tilted
    MemLp L 2 Q ∧ (∫ w, L w ∂Q) = (∫ x, ℓ x ∂tilted) - d ∧
      variance L Q = (∫ x, ℓ x ^ 2 ∂tilted) ∧
      intensityPoisson original = Q.withDensity (fun w => ENNReal.ofReal (Real.exp (-L w))) := by
  dsimp only
  let Q := intensityPoisson tilted
  let d := tilted.real univ - original.real univ
  let X := markSum ℓ
  let L := fun w => X w - d
  obtain ⟨hLp, hmean, hvar⟩ := intensityPoisson_markSum_moments tilted hℓ hB
  change MemLp X 2 Q at hLp
  change (∫ w, X w ∂Q) = _ at hmean
  change variance X Q = _ at hvar
  have hLLp : MemLp L 2 Q := hLp.sub (memLp_const d)
  have hLmean : (∫ w, L w ∂Q) = (∫ w, X w ∂Q) - d := by
    rw [show L = fun w => X w - d from rfl, integral_sub (hLp.integrable one_le_two)
      (integrable_const d), integral_const]
    simp
  refine ⟨hLLp, hLmean.trans (congrArg (· - d) hmean), ?_, ?_⟩
  · rw [← hvar, variance_eq_integral hLLp.aestronglyMeasurable.aemeasurable, variance_eq_integral hLp.aestronglyMeasurable.aemeasurable,
      hLmean]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by dsimp [L]; ring
  · rw [intensityPoisson_reverse_likelihood hℓ hintensity]
    congr 1
    funext w
    apply congrArg (fun t : ℝ => ENNReal.ofReal (Real.exp t))
    dsimp only [L, X, markSum, d]
    ring

/-- The exact original-intensity integrands for the relative tilt in
Proposition 3. -/
theorem intensityPoisson_relative_tilt {original tilted : Measure α}
    [IsFiniteMeasure original] [IsFiniteMeasure tilted] {u : α → ℝ} (hu : Measurable u)
    (hsmall : ∀ x, |u x| ≤ 1 / 2)
    (hTilt : tilted = original.withDensity (fun x => ENNReal.ofReal (1 + u x))) :
    let L := fun w => markSum (fun x => Real.log (1 + u x)) w -
      (tilted.real univ - original.real univ)
    let Q := intensityPoisson tilted
    MemLp L 2 Q ∧
      (∫ w, L w ∂Q) = (∫ x, (1 + u x) * Real.log (1 + u x) - u x ∂original) ∧
      variance L Q = (∫ x, (1 + u x) * Real.log (1 + u x) ^ 2 ∂original) ∧
      intensityPoisson original = Q.withDensity (fun w => ENNReal.ofReal (Real.exp (-L w))) := by
  let ℓ := fun x => Real.log (1 + u x)
  let f := fun x => ENNReal.ofReal (1 + u x)
  have hm : Measurable (fun x => 1 + u x) := measurable_const.add hu
  have hf : Measurable f := hm.ennreal_ofReal
  have hℓ : Measurable ℓ := Real.measurable_log.comp hm
  have hpos (x : α) : 0 < 1 + u x := by linarith [(abs_le.mp (hsmall x)).1]
  have hLog (x : α) : |ℓ x| ≤ 1 := by
    change |Real.log (1 + u x)| ≤ 1
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2)
        (show 1 / 2 ≤ 1 + u x by linarith [(abs_le.mp (hsmall x)).1])
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    · linarith [Real.log_le_sub_one_of_pos (hpos x), (abs_le.mp (hsmall x)).2]
  have hInvDensity :
      original = tilted.withDensity (fun x => ENNReal.ofReal (Real.exp (-ℓ x))) := by
    let g := fun x => ENNReal.ofReal (Real.exp (-ℓ x))
    have hg : Measurable g := (Real.continuous_exp.measurable.comp hℓ.neg).ennreal_ofReal
    rw [hTilt]
    change original = (original.withDensity f).withDensity g
    rw [← withDensity_mul original hf hg]
    conv_lhs => rw [← withDensity_one (μ := original)]
    congr 1
    funext x
    change 1 = ENNReal.ofReal (1 + u x) * ENNReal.ofReal (Real.exp (-Real.log (1 + u x)))
    rw [Real.exp_neg, Real.exp_log (hpos x), ← ENNReal.ofReal_mul (hpos x).le,
      mul_inv_cancel₀ (hpos x).ne', ENNReal.ofReal_one]
  have hIntegral (g : α → ℝ) :
      (∫ x, g x ∂tilted) = ∫ x, (1 + u x) * g x ∂original := by
    rw [hTilt, integral_withDensity_eq_integral_toReal_smul hf
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, f, ENNReal.toReal_ofReal (hpos _).le]
  have huInt : Integrable u original :=
    Integrable.of_mem_Icc (-1 / 2) (1 / 2) hu.aemeasurable
      (ae_of_all _ fun x => ⟨by linarith [(abs_le.mp (hsmall x)).1],
        (abs_le.mp (hsmall x)).2⟩)
  have hMass : tilted.real univ - original.real univ = ∫ x, u x ∂original := by
    have h := hIntegral (fun _ => 1)
    simp only [integral_const, smul_eq_mul, mul_one] at h
    rw [h, integral_add (integrable_const 1) huInt]
    simp
  have hℓInt : Integrable (fun x => (1 + u x) * ℓ x) original := by
    apply Integrable.of_mem_Icc (-2) 2 (hm.mul hℓ).aemeasurable
    refine ae_of_all _ fun x => abs_le.mp ?_
    rw [abs_mul, abs_of_pos (hpos x)]
    exact (mul_le_mul_of_nonneg_left (hLog x) (hpos x).le).trans
      (by linarith [(abs_le.mp (hsmall x)).2])
  obtain ⟨hLp, hmean, hvar, hRN⟩ := intensityPoisson_logLikelihood hℓ hLog hInvDensity
  refine ⟨hLp, ?_, ?_, hRN⟩
  · rw [hmean, hIntegral ℓ, hMass, integral_sub hℓInt huInt]
  · rw [hvar, hIntegral (fun x => ℓ x ^ 2)]

/-- The exact terminal second moment for a compensated window count. -/
theorem intensityPoisson_compensated_count_second (μ : Measure α) [IsFiniteMeasure μ]
    {s : Set α} (hs : MeasurableSet s) :
    (∫ w, (markSum (s.indicator (fun _ => 1)) w - μ.real s) ^ 2 ∂intensityPoisson μ) =
      μ.real s := by
  let f := s.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hs
  have hb (x : α) : |f x| ≤ 1 := by
    by_cases h : x ∈ s <;> simp [f, h]
  have hsq : (fun x => f x ^ 2) = f := by
    funext x
    by_cases h : x ∈ s <;> simp [f, h]
  have hi : (∫ x, f x ∂μ) = μ.real s := by
    rw [show f = s.indicator (fun _ => 1) from rfl, integral_indicator hs]
    simp [Measure.real_def, Measure.restrict_apply_univ]
  obtain ⟨_, hmean, hvar⟩ := intensityPoisson_markSum_moments μ hf hb
  rw [hi] at hmean
  rw [hsq, hi, variance_eq_integral (measurable_markSum hf).aemeasurable, hmean] at hvar
  exact hvar

#print axioms measurable_markSum
#print axioms intensityPoisson_markSum_cgf
#print axioms intensityPoisson_markSum_moments
#print axioms intensityPoisson_logLikelihood
#print axioms intensityPoisson_relative_tilt
#print axioms intensityPoisson_compensated_count_second

end GW.KMONL_5B
