import GW.LEANFULLA.ProfileRescaling
import GW.LEANFULLA.ProfileWeakLimit
import Mathlib.MeasureTheory.Integral.Prod

/-! Brownian scaling in law for the whole-line minimum gap. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANH3

private def profileTraceMin (A : Set ℝ) (p : (ℝ → ℝ) × ℝ) : ℝ :=
  ⨅ q : {q : ℚ // (q : ℝ) ∈ A}, p.1 q.1 - p.2 * (q.1 : ℝ)

private theorem measurable_profileTraceMin (A : Set ℝ) : Measurable (profileTraceMin A) := by
  apply Measurable.iInf
  intro q
  exact ((measurable_pi_apply (q.1 : ℝ)).comp measurable_fst).sub (measurable_snd.mul_const _)

private theorem profile_traceMin_eq {A : Set ℝ} {f : ℝ → ℝ} {v : ℝ}
    (hf : Continuous f)
    (hA : A ⊆ closure ((↑) '' {q : ℚ | (q : ℝ) ∈ A}))
    (h0 : (0:ℝ) ∈ A) (hb : BddBelow ((fun x => f x-v*x) '' A)) :
    profileTraceMin A (f,v) = sInf ((fun x => f x-v*x) '' A) := by
  let g (x : ℝ) := f x-v*x
  let Q := {q : ℚ // (q : ℝ) ∈ A}
  letI : Nonempty Q := ⟨⟨0,by simpa using h0⟩⟩
  have hg : Continuous g := hf.sub (by fun_prop)
  have hQ : BddBelow (range fun q : Q => g q.1) := by
    apply hb.mono
    rintro _ ⟨q,rfl⟩
    exact mem_image_of_mem g q.2
  change (⨅ q : Q, g q.1) = sInf (g '' A)
  refine le_antisymm (le_csInf ⟨g 0,mem_image_of_mem g h0⟩ ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩
    have hclosed : IsClosed {x | (⨅ q : Q, g q.1) ≤ g x} :=
      isClosed_le continuous_const hg
    apply closure_minimal _ hclosed (hA hx)
    rintro _ ⟨q,hq,rfl⟩
    exact ciInf_le hQ ⟨q,hq⟩
  · exact le_ciInf fun q => csInf_le hb (mem_image_of_mem g q.2)

private theorem profile_rat_half_dense (A : Set ℝ)
    (hA : A = univ ∨ A = Iic 0 ∨ A = Ici 0) :
    A ⊆ closure ((↑) '' {q : ℚ | (q : ℝ) ∈ A}) := by
  have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have hsub (U : Set ℝ) (ho : IsOpen U) (hU : U ⊆ A) :
      U ⊆ closure ((↑) '' {q : ℚ | (q : ℝ) ∈ A}) := by
    apply (hd.open_subset_closure_inter ho).trans
    apply closure_mono
    rintro _ ⟨hu,⟨q,rfl⟩⟩
    exact ⟨q,hU hu,rfl⟩
  rcases hA with rfl | rfl | rfl
  · exact hsub univ isOpen_univ Subset.rfl
  · intro x hx
    rcases lt_or_eq_of_le (mem_Iic.mp hx) with hl | rfl
    · exact hsub (Iio 0) isOpen_Iio Iio_subset_Iic_self hl
    · exact subset_closure ⟨0,by simp,by simp⟩
  · intro x hx
    rcases lt_or_eq_of_le (mem_Ici.mp hx) with hl | he
    · exact hsub (Ioi 0) isOpen_Ioi Ioi_subset_Ici_self hl
    · subst x
      exact subset_closure ⟨0,by simp,by simp⟩

/-- Rational evaluations give a measurable representative on the full
product space of real paths. -/
def profileTraceGapIntegral (f : ℝ → ℝ) : ℝ :=
  2 * ∫ v, (if v < 0 then profileTraceMin (Iic 0) (f,v) else profileTraceMin (Ici 0) (f,v))
    - profileTraceMin univ (f,v)

theorem measurable_profileTraceGapIntegral : Measurable profileTraceGapIntegral := by
  have h : Measurable (fun p : (ℝ → ℝ) × ℝ =>
      (if p.2 < 0 then profileTraceMin (Iic 0) p else profileTraceMin (Ici 0) p) -
        profileTraceMin univ p) := by
    apply Measurable.sub _ (measurable_profileTraceMin univ)
    exact (measurable_profileTraceMin (Iic 0)).ite
      (measurableSet_lt measurable_snd measurable_const) (measurable_profileTraceMin (Ici 0))
  exact h.stronglyMeasurable.integral_prod_right'.measurable.const_mul 2

theorem profileTraceGapIntegral_eq {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ v, BddBelow (range fun x => f x-v*x)) :
    profileTraceGapIntegral f = 2 * ∫ v, profileWholeGap f 1 v := by
  unfold profileTraceGapIntegral
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro v
  have hm (A : Set ℝ) (hA : A = univ ∨ A = Iic 0 ∨ A = Ici 0) (h0 : 0 ∈ A) :=
    profile_traceMin_eq hf (profile_rat_half_dense A hA) h0 ((hb v).mono (image_subset_range _ _))
  dsimp only
  rw [hm univ (Or.inl rfl) (mem_univ _)]
  simp only [profileWholeGap,profileHalfLine,one_mul]
  split
  · rw [hm _ (Or.inr (Or.inl rfl)) (mem_Iic.mpr le_rfl)]
  · rw [hm _ (Or.inr (Or.inr rfl)) (mem_Ici.mpr le_rfl)]

theorem profile_scaled_brownian_path_law {a : ℝ} (ha : 0 < a) :
    let Q : Measure LEANI1.BrownianPair := LEANI1.brownianProbability
    Q.map (profileScaledBrownianPath a) = Q.map (profileScaledBrownianPath 1) := by
  intro Q
  have hW : LEANGAUSS.HasGaussianKernel Q (LEANBM.twoSided continuousDyadic) LEANGAUSS.brownianCov :=
    LEANGAUSS.twoSided_gaussian_kernel_of_increments measurable_continuousDyadic
      continuousDyadic_finiteIndependentIncrements (fun _ _ => continuousDyadic_increment_law)
  have hnorm : (Real.sqrt a)⁻¹ ^ 2 * a = 1 := by
    rw [inv_pow,Real.sq_sqrt ha.le,inv_mul_cancel₀ ha.ne']
  have hscaled := LEANGAUSS.brownian_scaled_kernel hW 0 ha.le hnorm
  change Q.map (fun ω t => (Real.sqrt a)⁻¹ * LEANBM.twoSided continuousDyadic (a*t) ω + t^2) =
    Q.map (fun ω t => (Real.sqrt 1)⁻¹ * LEANBM.twoSided continuousDyadic (1*t) ω + t^2)
  simpa only [zero_add,LEANBM.twoSided_zero,sub_zero,Real.sqrt_one,inv_one,one_mul] using
    LEANGAUSS.gaussian_drift_law hscaled hW (fun x => x^2)

def standardBrownianGapIntegral (ω : LEANI1.BrownianPair) : ℝ :=
  2 * ∫ z, profileWholeGap (profileScaledBrownianPath 1 ω) 1 z

theorem profile_brownian_whole_gap_standard_law {c : ℝ} (hc : 0 < c) :
    let Q : Measure LEANI1.BrownianPair := LEANI1.brownianProbability
    Q.map (profileBrownianWholeGapIntegral c) = Q.map standardBrownianGapIntegral := by
  intro Q
  let a := (2/Real.sqrt c) ^ (2/3 : ℝ)
  have ha : 0 < a := (profile_brownian_scale_identities hc).1
  have hpath (s : ℝ) : Measurable (profileScaledBrownianPath s) := by
    apply measurable_pi_lambda
    intro t
    exact ((LEANBM.measurable_twoSided measurable_continuousDyadic (s*t)).const_mul _).add_const _
  have hcLaw : profileBrownianWholeGapIntegral c =ᵐ[Q]
      profileTraceGapIntegral ∘ profileScaledBrownianPath a := by
    filter_upwards [ae_profile_brownian_gap_rescale_with_geometry hc] with ω hω
    exact hω.2.2.trans (profileTraceGapIntegral_eq hω.1 hω.2.1).symm
  have hstd := ae_profile_brownian_gap_rescale_with_geometry (c := 4) (by norm_num)
  have ha₁ : (2/Real.sqrt 4) ^ (2/3 : ℝ) = 1 := by
    rw [show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_mul_self_eq],div_self (by norm_num),Real.one_rpow]
  have hsLaw : standardBrownianGapIntegral =ᵐ[Q]
      profileTraceGapIntegral ∘ profileScaledBrownianPath 1 := by
    simp only [ha₁] at hstd
    filter_upwards [hstd] with ω hω
    exact (profileTraceGapIntegral_eq hω.1 hω.2.1).symm
  rw [Measure.map_congr hcLaw,Measure.map_congr hsLaw,
    ← Measure.map_map measurable_profileTraceGapIntegral (hpath a),
    ← Measure.map_map measurable_profileTraceGapIntegral (hpath 1),profile_scaled_brownian_path_law ha]

theorem aemeasurable_standardBrownianGapIntegral :
    AEMeasurable standardBrownianGapIntegral
      (LEANI1.brownianProbability : Measure LEANI1.BrownianPair) := by
  have hpath : Measurable (profileScaledBrownianPath 1) := by
    apply measurable_pi_lambda
    intro t
    exact ((LEANBM.measurable_twoSided measurable_continuousDyadic (1*t)).const_mul _).add_const _
  apply (measurable_profileTraceGapIntegral.comp hpath).aemeasurable.congr
  have hstd := ae_profile_brownian_gap_rescale_with_geometry (c := 4) (by norm_num)
  have ha : (2/Real.sqrt 4) ^ (2/3 : ℝ) = 1 := by
    rw [show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_mul_self_eq],div_self (by norm_num),Real.one_rpow]
  simp only [ha] at hstd
  filter_upwards [hstd] with ω hω
  exact profileTraceGapIntegral_eq hω.1 hω.2.1

theorem mixed_likelihood_ratio_weakly_standard_gap {a b t : ℝ} (ht : t ∈ Ioo a b)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f s₀ s₁ : ℝ → ℝ}
    (hν : SmoothEventLaw a b ν f) {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {J : ℝ × ℝ → ℝ} (hd : SmoothMixedDesign η (cdf ν) s₀ s₁ J)
    (hJ : 0 < J (cdf ν t,cdf ν t)) :
    Weakly (sampleLaw η ν) (LEANI1.brownianProbability : Measure LEANI1.BrownianPair)
      (fun _ w => likelihoodRatio w t (cdf ν t)) (fun ω => (standardBrownianGapIntegral ω : EReal)) := by
  intro g
  let Q : Measure LEANI1.BrownianPair := LEANI1.brownianProbability
  let c := 2*J (cdf ν t,cdf ν t)/3
  have hc : 0 < c := by dsimp only [c]; positivity
  let G (x : ℝ) := g (x : EReal)
  have hG : Continuous G := g.continuous.comp continuous_coe_real_ereal
  have he : (∫ ω, G (profileBrownianWholeGapIntegral c ω) ∂Q) =
      ∫ ω, G (standardBrownianGapIntegral ω) ∂Q := by
    rw [← integral_map (aemeasurable_profile_brownian_whole_gap hc)
      hG.measurable.aestronglyMeasurable,
      ← integral_map aemeasurable_standardBrownianGapIntegral hG.measurable.aestronglyMeasurable,
      profile_brownian_whole_gap_standard_law hc]
  have hw := mixed_likelihood_ratio_weakly_whole_gap ht hν hd hJ g
  change Tendsto _ _ (𝓝 (∫ ω, G (standardBrownianGapIntegral ω) ∂Q))
  rw [← he]
  exact hw

#print axioms aemeasurable_standardBrownianGapIntegral
#print axioms mixed_likelihood_ratio_weakly_standard_gap
#print axioms profileTraceGapIntegral_eq
#print axioms measurable_profileTraceGapIntegral
#print axioms profile_scaled_brownian_path_law
#print axioms profile_brownian_whole_gap_standard_law

end GW.LEANFULLA
