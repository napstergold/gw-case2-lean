import GW.KMONL_5B.Moments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Probability.Independence.Basic

/-! Joint laws of disjointly supported scores of one marked Poisson sample. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal BigOperators

namespace GW.KMONL_5C
open GW.KMONL_5B

variable {α : Type*} [MeasurableSpace α]

/-- The complex generating functional for mark factors of norm at most one. -/
theorem intensityPoisson_complex_generating (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℂ} (hf : Measurable f) (hb : ∀ a, ‖f a‖ ≤ 1) :
    (∫ w : Configuration α, ∏ i, f (w.2 i) ∂intensityPoisson μ) =
      Complex.exp ((∫ a, f a ∂μ) - μ.real univ) := by
  let F : Configuration α → ℂ := fun w => ∏ i, f (w.2 i)
  have hF : Measurable F :=
    measurable_configuration_fun fun n => by
      change Measurable (fun x : Fin n → α => ∏ i, f (x i))
      exact Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
  have hi : Integrable F (intensityPoisson μ) :=
    (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun w => by
        change ‖∏ i, f (w.2 i)‖ ≤ 1
        rw [norm_prod]
        exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hb (w.2 i)))
  change (∫ w, F w ∂intensityPoisson μ) = _
  unfold intensityPoisson at hi ⊢
  rw [integral_sum_measure hi]

  letI : MeasureSpace α := ⟨μ⟩
  have hprod (n : ℕ) :
      (∫ x : Fin n → α, ∏ i, f (x i) ∂Measure.pi (fun _ : Fin n => μ)) =
        (∫ x, f x ∂μ) ^ n := by
    simpa only [volume_pi, Fintype.card_fin] using integral_fintype_prod_eq_pow (Fin n) f
  simp_rw [integral_smul_measure, integral_map (measurable_configuration_mk _).aemeasurable
    hF.aestronglyMeasurable]
  change (∑' n : ℕ, (ENNReal.ofReal (Real.exp (-μ.real univ) / n.factorial)).toReal •
    (∫ x : Fin n → α, ∏ i, f (x i) ∂Measure.pi (fun _ : Fin n => μ))) = _
  have hw (n : ℕ) : 0 ≤ Real.exp (-μ.real univ) / (n.factorial : ℝ) := by positivity
  simp_rw [hprod, ENNReal.toReal_ofReal (hw _),
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_exp,
    Complex.ofReal_neg]
  rw [sub_eq_add_neg, Complex.exp_add, mul_comm]
  have hs := (NormedSpace.expSeries_div_hasSum_exp ℂ (∫ x, f x ∂μ)).mul_left
    (Complex.exp (-(μ.real univ : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ] at hs
  refine (tsum_congr fun n => ?_).trans hs.tsum_eq
  ring

private def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem phase_measurable : Measurable phase := by
  unfold phase
  fun_prop

private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  simp [phase, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

private theorem markSum_phase (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) :
    (∫ w, phase (markSum f w) ∂intensityPoisson μ) =
      Complex.exp (∫ x, phase (f x) - 1 ∂μ) := by
  simp_rw [markSum, phase_sum]
  rw [intensityPoisson_complex_generating μ (f := fun x => phase (f x)) (phase_measurable.comp hf)
    (fun _ => (norm_phase _).le)]
  have hi : Integrable (fun x => phase (f x)) μ :=
    (integrable_const (1 : ℝ)).mono' (phase_measurable.comp hf).aestronglyMeasurable
      (ae_of_all _ fun _ => (norm_phase _).le)
  rw [integral_sub hi (integrable_const _), integral_const, Complex.real_smul, mul_one]

private theorem phase_centered_sum {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (h : ∀ i j, i ≠ j → f i = 0 ∨ f j = 0) :
    phase (∑ i, f i) - 1 = ∑ i, (phase (f i) - 1) := by
  classical
  by_cases hzero : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := hzero
    have hj (j : ι) (hji : j ≠ i) : f j = 0 :=
      (h j i hji).resolve_right hi
    rw [Finset.sum_eq_single i (fun j _ hj' => hj j hj') (by simp)]
    rw [Finset.sum_eq_single i (fun j _ hj' => by simp [hj j hj', phase]) (by simp)]
  · push_neg at hzero
    simp [hzero, phase]

private theorem markSum_phase_factor {ι : Type*} [Fintype ι]
    (μ : Measure α) [IsFiniteMeasure μ] (f : ι → α → ℝ)
    (hf : ∀ i, Measurable (f i))
    (h : ∀ x i j, i ≠ j → f i x = 0 ∨ f j x = 0) :
    (∫ w, phase (∑ i, markSum (f i) w) ∂intensityPoisson μ) =
      ∏ i, ∫ w, phase (markSum (f i) w) ∂intensityPoisson μ := by
  have he (w : Configuration α) :
      (∑ i, markSum (f i) w) = markSum (fun x => ∑ i, f i x) w := by
    unfold markSum
    rw [Finset.sum_comm]
  simp_rw [he, markSum_phase μ (Finset.measurable_sum _ fun i _ => hf i), markSum_phase μ (hf _),
    phase_centered_sum (fun i => f i _) (fun i j hij => h _ i j hij)]
  rw [integral_finset_sum, Complex.exp_sum]
  intro i _
  refine ((integrable_const (1 : ℝ)).mono' (phase_measurable.comp (hf i)).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_phase _).le)).sub (integrable_const _)

private theorem integral_pi_prod {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (M : (i : ι) → Measure (β i))
    [∀ i, SigmaFinite (M i)] (F : (i : ι) → β i → ℂ) :
    (∫ x, ∏ i, F i (x i) ∂Measure.pi M) = ∏ i, ∫ x, F i x ∂M i := by
  letI (i : ι) : MeasureSpace (β i) := ⟨M i⟩
  letI (i : ι) : SigmaFinite (volume : Measure (β i)) :=
    inferInstanceAs (SigmaFinite (M i))
  simpa only [volume_pi] using integral_fintype_prod_eq_prod ι F

set_option maxHeartbeats 1000000 in
/-- All finite vectors of mark sums in pairwise disjoint windows are independent.
Scores within a window may overlap, as happens for prefixes. -/
theorem iIndepFun_window_markSums {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (μ : Measure α) [IsFiniteMeasure μ]
    (f : (i : ι) → κ i → α → ℝ) (hf : ∀ i j, Measurable (f i j))
    {W : ι → Set α} (hW : Pairwise (Disjoint on W))
    (hs : ∀ i j x, x ∉ W i → f i j x = 0) :
    iIndepFun (fun i (w : Configuration α) j => markSum (f i j) w)
      (intensityPoisson μ) := by
  classical
  let Ω := Configuration α
  let P := intensityPoisson μ
  let E := (i : ι) → κ i → ℝ
  let X (i : ι) (w : Ω) (j : κ i) := markSum (f i j) w
  have hX (i : ι) : Measurable (X i) := measurable_pi_lambda _ fun j =>
    measurable_markSum (hf i j)
  change iIndepFun X P
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).2
  let L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun x t => ∑ i, ∑ j, x i j * t i j)
    (fun x y t => by
      change (∑ i, ∑ j, (x i j + y i j) * t i j) = _
      simp [add_mul, Finset.sum_add_distrib])
    (fun c x t => by
      change (∑ i, ∑ j, (c * x i j) * t i j) = c * _
      simp [mul_assoc, Finset.mul_sum])
    (fun x t u => by
      change (∑ i, ∑ j, x i j * (t i j + u i j)) = _
      simp [mul_add, Finset.sum_add_distrib])
    (fun c x t => by
      change (∑ i, ∑ j, x i j * (c * t i j)) = c * _
      simp [mul_left_comm, Finset.mul_sum])
  have hL : Continuous (fun p : E × E => L p.1 p.2) := by
    change Continuous (fun p : E × E => ∑ i, ∑ j, p.1 i j * p.2 i j)
    fun_prop
  have hsep (x : E) (hx : x ≠ 0) : L x ≠ 0 := by
    intro hz
    apply hx
    funext i j
    have hh := LinearMap.congr_fun hz x
    change (∑ l, ∑ u, x l u * x l u) = 0 at hh
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l (_ : l ∈ Finset.univ) => Finset.sum_nonneg fun u _ => mul_self_nonneg (x l u))).mp
      hh i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u (_ : u ∈ Finset.univ) => mul_self_nonneg (x i u))).mp hi j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hj).elim id id
  refine ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one hsep hL ?_
  intro t
  change (∫ x : E, phase (∑ i, ∑ j, x i j * t i j) ∂P.map (fun w i => X i w)) =
    ∫ x : E, phase (∑ i, ∑ j, x i j * t i j) ∂Measure.pi (fun i => P.map (X i))
  have ht : Measurable (fun x : E => phase (∑ i, ∑ j, x i j * t i j)) :=
    phase_measurable.comp (by fun_prop)
  rw [integral_map (measurable_pi_lambda _ hX).aemeasurable ht.aestronglyMeasurable]
  simp_rw [phase_sum]
  letI (i : ι) : IsFiniteMeasure (P.map (X i)) := Measure.isFiniteMeasure_map P (X i)
  rw [integral_pi_prod (fun i => P.map (X i)) (fun i x => ∏ j, phase (x j * t i j))]
  simp_rw [← phase_sum]
  have hmap (i : ι) :
      (∫ x : κ i → ℝ, phase (∑ j, x j * t i j) ∂P.map (X i)) =
        ∫ w, phase (∑ j, X i w j * t i j) ∂P := by
    have hm : Measurable (fun x : κ i → ℝ => phase (∑ j, x j * t i j)) :=
      phase_measurable.comp (by fun_prop)
    exact integral_map (hX i).aemeasurable hm.aestronglyMeasurable
  simp_rw [hmap]
  let g (i : ι) (x : α) := ∑ j, f i j x * t i j
  have hg (i : ι) (w : Ω) : (∑ j, X i w j * t i j) = markSum (g i) w := by
    simp only [X, markSum, g, Finset.sum_mul]
    rw [Finset.sum_comm]
  change (∫ w : Ω, phase (∑ i, ∑ j, X i w j * t i j) ∂P) =
    ∏ i, ∫ w : Ω, phase (∑ j, X i w j * t i j) ∂P
  simp_rw [hg]
  apply markSum_phase_factor μ g (fun i => Finset.measurable_sum _ fun j _ =>
    (hf i j).mul_const _)
  intro x i j hij
  by_cases hxi : x ∈ W i
  · right
    have hxj : x ∉ W j := fun hxj => Set.disjoint_left.mp (hW hij) hxi hxj
    simp [g, hs j _ x hxj]
  · left
    simp [g, hs i _ x hxi]

#print axioms intensityPoisson_complex_generating
#print axioms iIndepFun_window_markSums

end GW.KMONL_5C
