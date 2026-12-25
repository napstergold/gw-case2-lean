import GW.LEANFULLC.CombPopulation

/-! Gather the component integrals into the operator in (S10.4) at zero
regularization. -/

open MeasureTheory Set

namespace GW.LEANFULLC

noncomputable section

open private comb_link_diagonal_integral comb_schur_pairing from GW.LEANFULLC.CombPopulationLink

def combUnregularizedApply (D : CombDesign) (i : Fin 3) (removed : Set ℝ)
    (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  combCoreDiagonal D i x * v x -
    (∫ y, combEliminatedKernel D i removed x y * v y ∂combCoreLaw i) +
    ∫ y, combInternalComponent D i (x,y) * ((v x-v y)/|x-y|) ∂combCoreLaw i

private theorem comb_link_row_pairings_integrable (i : Fin 3) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100 : ℝ) (87/100)) {removed : Set ℝ}
    {p e v : ℝ → ℝ} {P E V : ℝ} (hp : Measurable p) (he : Measurable e) (hv : Measurable v)
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hpB : ∀ x ∈ core i, p x ∈ Icc 0 P)
    (heB : ∀ x ∈ core i, |e x| ≤ E) (hvB : ∀ x ∈ core i, |v x| ≤ V) :
    Integrable (fun x => e x * combLinkRow p μ x * v x) (combCoreLaw i) ∧
    Integrable (fun x => e x * (∫ y, combSchurKernel i p (μ.restrict removed) x y * v y
      ∂combCoreLaw i)) (combCoreLaw i) := by
  have hp₀ (x) (hx : x ∈ core i) := (hpB x hx).1
  have hpabs (x) (hx : x ∈ core i) : |p x| ≤ P := (abs_of_nonneg (hp₀ x hx)).trans_le (hpB x hx).2
  have hDiag := (comb_link_diagonal_integral i hμ hp he hv hP hE hpabs heB hvB).1.integral_prod_left
  have hμs := hμ.filter_mono (ae_mono (Measure.restrict_le_self (s := removed)))
  have hSchur := (comb_link_eliminated_integrable i hμs hp he hv hP hE hV hp₀ hpabs heB hvB).integral_prod_left
  constructor
  · apply hDiag.congr
    filter_upwards with x
    change (∫ u, p x * (1/x+1/(u-x)) * e x * v x ∂μ) = e x * combLinkRow p μ x * v x
    rw [integral_mul_const,integral_mul_const,combLinkRow]
    ring
  · apply hSchur.congr
    filter_upwards [comb_core_ae i] with x hx
    change (∫ u, (p x * e x / (u-x)) *
      (combLinkTest (combCoreLaw i) p v u / combLinkDiagonal i p u) ∂μ.restrict removed) = _
    rw [comb_schur_pairing i hμs hp hv hpB hvB hx,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    ring

private theorem comb_schur_mul_integrable (i : Fin 3) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100 : ℝ) (87/100)) {p v : ℝ → ℝ} {P V x : ℝ}
    (hp : Measurable p) (hv : Measurable v)
    (hpB : ∀ y ∈ core i, p y ∈ Icc 0 P) (hvB : ∀ y ∈ core i, |v y| ≤ V)
    (hx : x ∈ core i) :
    Integrable (fun y => combSchurKernel i p μ x y * v y) (combCoreLaw i) := by
  have hk := (comb_schur_row i hμ hp hpB hx).1
  refine (hk.norm.mul_const V).mono' (hk.aestronglyMeasurable.mul hv.aestronglyMeasurable) ?_
  filter_upwards [comb_core_ae i] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (hvB y hy)) (norm_nonneg _)

/-- Equation (S10.5) for the population visit law at a fixed stage. -/
theorem comb_population_pairing (D : CombDesign) (h : D.allowed) (i : Fin 3)
    {removed : Set ℝ} (hs : MeasurableSet removed)
    {e v : ℝ → ℝ} {E V L : ℝ} (he : Measurable e) (hv : Measurable v)
    (hE : 0 ≤ E) (hV : 0 ≤ V) (hL : 0 ≤ L)
    (heB : ∀ x ∈ Icc (0 : ℝ) 1, |e x| ≤ E)
    (hvB : ∀ x ∈ core i, |v x| ≤ V)
    (hLip : ∀ x ∈ core i, ∀ y ∈ core i, |v x-v y| ≤ L*|x-y|) :
    let f := combVisitScore e (combPopulationTest D i removed v)
    Integrable f D.visitLaw ∧
      (∫ z, f z ∂D.visitLaw) =
        (∫ x, e x * combUnregularizedApply D i removed v x ∂combCoreLaw i) -
        (∫ u, e u * combLinkTest (combCoreLaw i) (D.peakAt i) v u ∂(D.profileLink i).restrict removedᶜ) := by
  intro f
  haveI := comb_profile_finite h i
  have hcopy := h
  obtain ⟨_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,_,hp,_,hpB,_⟩ := hcopy
  have hpM : Measurable (D.peakAt i) :=
    hp.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hpB' (x : ℝ) (_ : x ∈ core i) : D.peakAt i x ∈ Icc 0 (2/D.peakWidth) := hpB _
  have heC (x : ℝ) (hx : x ∈ core i) : |e x| ≤ E :=
    heB x (Icc_subset_Icc (by norm_num) (by norm_num) (comb_core_range hx))
  obtain ⟨_,hφC,_,_⟩ := comb_population_test_values h i hs hv
  have hcore := (comb_population_internal D h i he hv hE hV hL heC hvB hLip
    (fun x hx => by simpa using hφC i x hx)).2.2
  obtain ⟨hr1,hr2⟩ := comb_link_row_pairings_integrable i (comb_rectangle_ae i) (removed := univ)
    (p := fun _ => 10) (P := 10) measurable_const he hv (by norm_num) hE hV (by norm_num) heC hvB
  obtain ⟨hp1,hp2⟩ := comb_link_row_pairings_integrable i (comb_profile_ae h i) (removed := removed)
    hpM he hv (by positivity) hE hV hpB' heC hvB
  have hrect (x) (hx : x ∈ core i) :=
    comb_schur_mul_integrable i (comb_rectangle_ae i) (p := fun _ => 10) (P := 10)
      measurable_const hv (by norm_num) hvB hx
  have hprof (x) (hx : x ∈ core i) := comb_schur_mul_integrable i
    ((comb_profile_ae h i).filter_mono (ae_mono (Measure.restrict_le_self (s := removed))))
    hpM hv hpB' hvB hx
  rw [Measure.restrict_univ] at hr2
  obtain ⟨hInt,hEq⟩ := comb_population_components D h i hs he hv hE hV hL heB hvB hLip
  refine ⟨hInt,?_⟩
  rw [hEq]
  have hsum := integral_add (hcore.add (hr1.sub hr2)) (hp1.sub hp2)
  have hsumR := integral_add hcore (hr1.sub hr2)
  have hrSum := integral_sub hr1 hr2
  have hpSum := integral_sub hp1 hp2
  simp only [Pi.add_apply,Pi.sub_apply] at hsum hsumR
  rw [← add_sub_assoc, ← hpSum, ← hrSum, ← hsumR, ← hsum]
  congr 1
  apply integral_congr_ae
  filter_upwards [comb_core_ae i] with x hx
  simp only [Pi.add_apply,Pi.sub_apply,combUnregularizedApply,combCoreDiagonal,
    combInternalDiagonal, combEliminatedKernel, add_mul]
  rw [integral_add (hprof x hx) (hrect x hx)]
  ring

end

end GW.LEANFULLC
