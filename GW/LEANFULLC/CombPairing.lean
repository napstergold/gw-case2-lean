import GW.LEANFULLC.CombLinkIntegrals

/-! The three marks have probabilities u-x, x and 1-u after the
uniform event clock. Their linearized score gives the one-link identity
in (S10.5). -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

/-- The two first-visit profiles in S10.4 each have unit integral on
their own core. -/
theorem comb_link_profiles_normalized {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    (∫ x, D.peakAt i x ∂combCoreLaw i) = 1 ∧
    (∫ _ : ℝ, (10:ℝ) ∂combCoreLaw i) = 1 := by
  obtain ⟨_,_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,_,hs,_,hint⟩ := h
  constructor
  · have hsupport : Function.support (D.peakAt i) ⊆ core i := by
      intro x hx
      have hx' : x-coreStart i ∈ tsupport D.peak := subset_closure (by exact hx)
      obtain ⟨hlo,hhi⟩ := hs hx'
      exact ⟨by linarith only [hlo,hw],by linarith only [hhi,hw]⟩
    rw [combCoreLaw, ← integral_indicator (show MeasurableSet (core i) from measurableSet_Icc),
      indicator_eq_self.2 hsupport]
    exact (integral_sub_right_eq_self _ _).trans hint
  · rw [integral_const,smul_eq_mul,combCoreLaw, measureReal_def, Measure.restrict_apply_univ,
      ← measureReal_def]
    unfold core
    rw [Real.volume_real_Icc_of_le (by linarith : coreStart i ≤ coreStart i+1/10)]
    ring

def combLinearLinkScore (x u eX eU v z : ℝ) : ℝ :=
  eX*v/x + (eU-eX)*(z-v)/(u-x) + eU*z/(1-u)

private theorem comb_linear_link_expand (x u eX eU v z : ℝ) :
    combLinearLinkScore x u eX eU v z =
      (1/x+1/(u-x))*eX*v - eU*(v/(u-x)) +
        z*((1-u)⁻¹*eU + (eU-eX)/(u-x)) := by
  unfold combLinearLinkScore
  simp only [div_eq_mul_inv, one_mul]
  ring

/-- Integrate the ordinary three-mark pairing over the first visit in
a separated link. This exposes the coefficient of the second error
before choosing the test value there. -/
theorem comb_integrated_link_score (i : Fin 3) {p e v : ℝ → ℝ} {P E V u : ℝ}
    (hp : Measurable p) (he : Measurable e) (hv : Measurable v)
    (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hpB : ∀ x ∈ core i, |p x| ≤ P) (heB : ∀ x ∈ core i, |e x| ≤ E)
    (hvB : ∀ x ∈ core i, |v x| ≤ V)
    (hpunit : (∫ x, p x ∂combCoreLaw i) = 1)
    (hu : u ∈ Icc (68/100:ℝ) (87/100)) (z : ℝ) :
    (∫ x, p x * combLinearLinkScore x u (e x) (e u) (v x) z ∂combCoreLaw i) =
      (∫ x, p x * (1/x+1/(u-x))*e x*v x ∂combCoreLaw i) -
        e u * combLinkTest (combCoreLaw i) p v u +
        z*(combLinkDiagonal i p u * e u - combLinkTest (combCoreLaw i) p e u) := by
  have hintV := comb_link_slice_integrable i hp hv hP hpB hvB hu
  have hintE := comb_link_slice_integrable i hp he hP hpB heB hu
  have hint1 := comb_link_slice_integrable i hp (v := 1) (V := 1)
    measurable_const hP hpB (by simp) hu
  simp only [Pi.one_apply,mul_one] at hint1
  have hpInt : Integrable p (combCoreLaw i) := (integrable_const P).mono' hp.aestronglyMeasurable
    ((comb_core_ae i).mono fun x hx => (Real.norm_eq_abs _).trans_le (hpB x hx))
  have hcore : Integrable (fun x => p x*(1/x+1/(u-x))*e x*v x) (combCoreLaw i) := by
    refine (integrable_const (P*(10+25/2)*E*V)).mono'
      ((((hp.mul ((measurable_const.div measurable_id).add
        (measurable_const.div (measurable_const.sub measurable_id)))).mul he).mul hv).aestronglyMeasurable) ?_
    filter_upwards [comb_core_ae i] with x hx
    have hpos := (comb_core_range hx).1
    have hgap : (2/25 : ℝ) ≤ u-x := by linarith only [(comb_core_range hx).2,hu.1]
    have hd : 1/x+1/(u-x) ≤ 10+25/2 := by
      have hleft := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/10) hpos
      have hright := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2/25) hgap
      norm_num at hleft hright
      simp only [one_div]
      linarith only [hleft,hright]
    have hnon : 0 ≤ 1/x+1/(u-x) := by
      exact add_nonneg (div_nonneg zero_le_one (by linarith only [hpos]))
        (div_nonneg zero_le_one (by linarith only [hgap]))
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg hnon]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hpB x hx) hd hnon hP) (heB x hx)
      (abs_nonneg _) (mul_nonneg hP (by norm_num))) (hvB x hx) (abs_nonneg _)
        (mul_nonneg (mul_nonneg hP (by norm_num)) hE)
  have hsplit : (fun x => p x * combLinearLinkScore x u (e x) (e u) (v x) z) =
      (fun x => (p x*(1/x+1/(u-x))*e x*v x - e u*(p x*v x/(u-x))) +
        z*((1-u)⁻¹*e u*p x + (e u*(p x/(u-x)) - p x*e x/(u-x)))) := by
    funext x
    rw [comb_linear_link_expand]
    simp only [div_eq_mul_inv]
    ring
  have hright := hpInt.const_mul ((1-u)⁻¹ * e u)
  have hmiddle := hint1.const_mul (e u)
  have hfirst := hintV.const_mul (e u)
  have hsum := integral_add (hcore.sub hfirst) ((hright.add (hmiddle.sub hintE)).const_mul z)
  have hsum' := integral_add hright (hmiddle.sub hintE)
  simp only [Pi.sub_apply, Pi.add_apply] at hsum hsum'
  rw [hsplit, hsum, integral_sub hcore hfirst, integral_const_mul (e u),
    integral_const_mul z, hsum', integral_sub hmiddle hintE,
    integral_const_mul ((1-u)⁻¹ * e u), integral_const_mul (e u), hpunit]
  unfold combLinkDiagonal combLinkTest
  simp only [Pi.one_apply,mul_one]
  ring

/-- The eliminated second-visit test cancels the second error for
either type of link. -/
theorem comb_integrated_eliminated_score (i : Fin 3) {p e v : ℝ → ℝ} {P E V u : ℝ}
    (hp : Measurable p) (he : Measurable e) (hv : Measurable v)
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hp₀ : ∀ x ∈ core i, 0 ≤ p x)
    (hpB : ∀ x ∈ core i, |p x| ≤ P) (heB : ∀ x ∈ core i, |e x| ≤ E)
    (hvB : ∀ x ∈ core i, |v x| ≤ V)
    (hpunit : (∫ x, p x ∂combCoreLaw i) = 1)
    (hu : u ∈ Icc (68/100:ℝ) (87/100)) :
    (∫ x, p x * combLinearLinkScore x u (e x) (e u) (v x)
      (combLinkTest (combCoreLaw i) p v u / combLinkDiagonal i p u) ∂combCoreLaw i) =
      (∫ x, p x * (1/x+1/(u-x))*e x*v x ∂combCoreLaw i) -
        combLinkTest (combCoreLaw i) p e u * combLinkTest (combCoreLaw i) p v u /
          combLinkDiagonal i p u := by
  rw [comb_integrated_link_score i hp he hv hP hE hpB heB hvB hpunit hu]
  have hc := comb_eliminated_score (eU := e u) (psiV := combLinkTest (combCoreLaw i) p v u)
    (psiE := combLinkTest (combCoreLaw i) p e u) (comb_link_diagonal_pos i hp₀ hu).ne'
  linarith only [hc]

#print axioms comb_link_profiles_normalized
#print axioms comb_integrated_link_score
#print axioms comb_integrated_eliminated_score

end

end GW.LEANFULLC
