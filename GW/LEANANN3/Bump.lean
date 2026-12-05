import GW.LEANANN3.Variation

open Set MeasureTheory

namespace GW.LEANANN3

/-- Translation and dilation give the normalized bump on the actual local
rectangle. Its annular support also controls the observation sentinels. -/
theorem scaled_bump_normalization {ϕ : ℝ → ℝ} {y s : ℝ}
    (hs : 0 < s) (hϕ : Continuous ϕ) (hpos : ∀ x, 0 ≤ ϕ x)
    (hsupp : ∀ x, 2 < |x| → ϕ x = 0) (hnorm : ∫ x, ϕ x = 1)
    {e : ℝ → ℝ} (he : Measurable e) {Δ : ℝ}
    (herror : ∀ x ∈ Icc (y-3*s) (y+3*s), |e x| ≤ Δ) :
    let W := Icc (y-3*s) (y+3*s)
    let φ := fun x => ϕ ((x-y)/s)
    IntegrableOn φ W ∧ IntegrableOn (fun t => e t * φ t) W ∧ (∫ t in W, φ t) = s ∧
      |(∫ t in W, e t * φ t)/s| ≤ Δ := by
  dsimp only
  let W := Icc (y-3*s) (y+3*s)
  let φ (x : ℝ) := ϕ ((x-y)/s)
  have hc : Continuous φ := hϕ.comp (by fun_prop)
  have hi : IntegrableOn φ W := hc.continuousOn.integrableOn_Icc
  have hφpos (x : ℝ) : 0 ≤ φ x := hpos _
  have hbound : ∀ᵐ x ∂volume.restrict W, ‖e x * φ x‖ ≤ Δ * φ x :=
    (ae_restrict_mem measurableSet_Icc).mono (fun x hx => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφpos x)]
      exact mul_le_mul_of_nonneg_right (herror x hx) (hφpos x))
  have hie : IntegrableOn (fun t => e t * φ t) W :=
    (hi.const_mul Δ).mono' (he.mul hc.measurable).aestronglyMeasurable hbound
  have hinterval : (∫ t in (-3 : ℝ)..3, ϕ t) = 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-3:ℝ) ≤ 3), ← integral_Icc_eq_integral_Ioc]
    have heq := integral_union_eq_left_of_forall (s := Icc (-3 : ℝ) 3)
      (μ := volume) (f := ϕ) measurableSet_Icc.compl (fun t ht =>
        hsupp t (by
          have hnot : t ∉ Icc (-3 : ℝ) 3 := ht
          by_contra! h
          exact hnot ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩))
    rw [union_compl_self, Measure.restrict_univ] at heq
    exact heq.symm.trans hnorm
  have hnorm' : (∫ t in W, φ t) = s := by
    have h : y-3*s ≤ y+3*s := by linarith
    change (∫ t in Icc (y-3*s) (y+3*s), ϕ ((t-y)/s)) = s
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
    have heq : (∫ t in y-3*s..y+3*s, ϕ ((t-y)/s)) =
        ∫ t in (-3*s)..(3*s), ϕ (t/s) := by
      have hh := intervalIntegral.integral_comp_add_right (a := y-3*s) (b := y+3*s)
        (fun t => ϕ (t/s)) (-y)
      simpa only [← sub_eq_add_neg, sub_sub_cancel_left, add_sub_cancel_left, neg_mul] using hh
    rw [heq, intervalIntegral.integral_comp_div _ hs.ne']
    rw [show -3*s/s = (-3:ℝ) by field_simp, show 3*s/s = (3:ℝ) by field_simp,
      hinterval, smul_eq_mul, mul_one]
  refine ⟨hi,hie,hnorm',?_⟩
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  have hh := norm_integral_le_of_norm_le (hi.const_mul Δ) hbound
  rw [Real.norm_eq_abs, integral_const_mul, hnorm'] at hh
  exact hh

/-- The smooth bump scaling gives all three exact derivative costs used in
near and separated certificates. -/
theorem scaled_bump_derivatives {ϕ ϕ₁ ϕ₂ ϕ₃ : ℝ → ℝ} {y s K : ℝ} (hs : 0 < s)
    (h₁ : ∀ x, HasDerivAt ϕ (ϕ₁ x) x) (h₂ : ∀ x, HasDerivAt ϕ₁ (ϕ₂ x) x)
    (h₃ : ∀ x, HasDerivAt ϕ₂ (ϕ₃ x) x)
    (hK₁ : ∀ x, |ϕ₁ x| ≤ K) (hK₂ : ∀ x, |ϕ₂ x| ≤ K) (hK₃ : ∀ x, |ϕ₃ x| ≤ K) :
    let r := fun x => (x-y)/s
    let φ := fun x => ϕ (r x)
    let ψ := fun x => ϕ₁ (r x)/s
    let ψ₁ := fun x => ϕ₂ (r x)/(s*s)
    let ψ₂ := fun x => ϕ₃ (r x)/(s*s^2)
    (∀ x, HasDerivAt φ (ψ x) x) ∧ (∀ x, HasDerivAt ψ (ψ₁ x) x) ∧
    (∀ x, HasDerivAt ψ₁ (ψ₂ x) x) ∧
    (∀ x, |ψ x| ≤ K/s) ∧ (∀ x, |ψ₁ x| ≤ K/(s*s)) ∧ (∀ x, |ψ₂ x| ≤ K/(s*s^2)) := by
  dsimp only
  have hd (f g : ℝ → ℝ) (x : ℝ) (h : HasDerivAt f (g ((x-y)/s)) ((x-y)/s)) :
      HasDerivAt (fun t => f ((t-y)/s)) (g ((x-y)/s)/s) x := by
    simpa only [Function.comp_def, id_eq, one_mul, div_eq_mul_inv] using
      h.comp x (((hasDerivAt_id x).sub_const y).div_const s)
  refine ⟨fun x => hd ϕ ϕ₁ x (h₁ _), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    convert (hd ϕ₁ ϕ₂ x (h₂ _)).div_const s using 1
    rw [div_div]
  · intro x
    convert (hd ϕ₂ ϕ₃ x (h₃ _)).div_const (s*s) using 1
    rw [div_div,pow_two]
  · intro x
    rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (hK₁ _) hs.le
  · intro x
    rw [abs_div, abs_of_pos (mul_pos hs hs)]
    exact div_le_div_of_nonneg_right (hK₂ _) (by positivity)
  · intro x
    rw [abs_div, abs_of_pos (mul_pos hs (pow_pos hs 2))]
    exact div_le_div_of_nonneg_right (hK₃ _) (by positivity)

#print axioms scaled_bump_normalization
#print axioms scaled_bump_derivatives

end GW.LEANANN3
