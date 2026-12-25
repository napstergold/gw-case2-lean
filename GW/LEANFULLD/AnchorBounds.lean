import GW.LEANFULLD.Scales
import GW.LEANFULLC.CombAnchorRate

/-! The two normalizations of (S10.12) used in (S10.2). -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANG3 LEANMIX LEANFULLC
open LEANQR (symmetricRow)

private theorem eventually_log_ge_one :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
  (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1

private theorem eventually_polynomial_remainder_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-6 / 1000 : ℝ) < ε :=
  by simpa only [neg_div] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6 / 1000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const hε

/-- The normalization only uses the size bound on the prescribed
cutoff, so the same calculation applies to the smooth cutoff used in
the signed annular equation. -/
theorem comb_normalize_cutoff_bound {D : CombDesign} (hD : D.allowed)
    {t d ε θ : ℝ} (hθ : 0 < θ) {χ ω : ℝ → ℝ} {μ : Measure (Schedule 1)}
    (hbound : ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ j : ℕ, (n:ℝ)^(6/1000:ℝ) < D.n j →
        (∀ k < j, (D.n k:ℝ) ≤ (n:ℝ)^(6/1000:ℝ)) →
        let h := (n:ℝ)^(-1/3:ℝ)
        let S := (n:ℝ)^(-1/1000:ℝ)
        Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
          ∀ F ∈ fits row, ∀ y, |y-t| ≤ d →
            |cutoffMoment (fun p => symmetricRow D.density p.1 p.2) χ ω F y S| ≤
              C*(Real.log n*D.a j*h+h*(n:ℝ)^(-6/1000:ℝ)))) :
    (∀ᶠ n : ℕ in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits row, ∀ y, |y-t| ≤ d →
          |cutoffMoment (fun p => symmetricRow D.density p.1 p.2) χ ω F y
              ((n : ℝ) ^ (-1/1000 : ℝ))| ≤
            θ * ((n : ℝ) ^ (-1/3 : ℝ) * Real.log n))) ∧
    (Tendsto D.threshold atTop (𝓝 0) → ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits row, ∀ y, |y-t| ≤ d →
          |cutoffMoment (fun p => symmetricRow D.density p.1 p.2) χ ω F y
              ((n : ℝ) ^ (-1/1000 : ℝ))| ≤
            θ * (LEANI1.scale n * Real.log n))) := by
  obtain ⟨C,hC,hbound⟩ := hbound
  let δ := θ / (2*C)
  have hδ : 0 < δ := div_pos hθ (by positivity)
  have hθeq : C*(δ+δ) = θ := by dsimp [δ]; field_simp; ring
  constructor
  · filter_upwards [hbound, eventually_log_ge_one, eventually_retained_mass_small hD hδ,
      eventually_polynomial_remainder_small hδ] with n hbound hL ha hrem
    obtain ⟨j,hj,hbefore⟩ := comb_resolution_stage hD n
    let h := (n : ℝ) ^ (-1/3 : ℝ)
    have hh : 0 ≤ h := by dsimp [h]; positivity
    have hhL : 0 ≤ h*Real.log n := mul_nonneg hh (zero_le_one.trans hL)
    have hfirst : Real.log n*D.a j*h ≤ δ*(h*Real.log n) := by
      calc
        _ = D.a j*(h*Real.log n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (ha j hj).le hhL
    have hsecond : h*(n : ℝ) ^ (-6/1000 : ℝ) ≤ δ*(h*Real.log n) := by
      calc
        _ ≤ h*δ := mul_le_mul_of_nonneg_left hrem.le hh
        _ = δ*h := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hh hL) hδ.le
    exact (hbound j hj hbefore).mono le_rfl (fun row hrow F hF y hy =>
      (hrow F hF y hy).trans (calc
        _ ≤ C*(δ*(h*Real.log n)+δ*(h*Real.log n)) :=
          mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hC.le
        _ = θ*(h*Real.log n) := by rw [← add_mul, ← mul_assoc, hθeq]))
  · intro hthreshold
    filter_upwards [hbound, eventually_log_ge_one,
      eventually_retained_threshold_small hD hthreshold hδ,
      eventually_polynomial_remainder_small hδ,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hbound hL ha hrem hn
    obtain ⟨j,hj,hbefore⟩ := comb_resolution_stage hD n
    let r := LEANI1.scale n
    let L := Real.log (n : ℝ)
    have hr : 0 ≤ r := by dsimp [r, LEANI1.scale]; positivity
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    have hrL : 0 ≤ r*L := mul_nonneg hr hL₀
    have hpow : L ^ (1 / 3 : ℝ) ≤ L := by
      conv_rhs => rw [← Real.rpow_one L]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have hfirst : L*D.a j*(r*L^(1/3 : ℝ)) ≤ δ*(r*L) := by
      calc
        _ = (D.a j*L^(1/3 : ℝ))*(r*L) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (ha j hj).le hrL
    have hsecond : (r*L^(1/3 : ℝ))*(n : ℝ)^(-6/1000 : ℝ) ≤ δ*(r*L) := by
      calc
        _ ≤ (r*L^(1/3 : ℝ))*δ :=
          mul_le_mul_of_nonneg_left hrem.le (mul_nonneg hr (Real.rpow_nonneg hL₀ _))
        _ ≤ (r*L)*δ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hr) hδ.le
        _ = _ := mul_comm _ _
    refine (hbound j hj hbefore).mono le_rfl (fun row hrow F hF y hy => (hrow F hF y hy).trans ?_)
    rw [show (n : ℝ)^(-1/3 : ℝ) = r*L^(1/3 : ℝ) by
      simpa only [neg_div, r, L] using comb_fit_scale_eq n hn]
    calc
      _ ≤ C*(δ*(r*L)+δ*(r*L)) :=
        mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hC.le
      _ = _ := by rw [← add_mul, ← mul_assoc, hθeq]

/-- (S10.12) controls the cutoff on both scales with the same radius
and cutoff functions. The first scale is available for every design. -/
theorem eventual_comb_normalized_cutoff {D : CombDesign} (hD : D.allowed) {t : ℝ}
    (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000)) :
    ∃ d > (0 : ℝ), ∃ χ ω : ℝ → ℝ,
      (∀ r, χ r ∈ Icc 0 1) ∧ (∀ r, ω r ∈ Icc 0 1) ∧
      (∀ r ∈ Icc (0:ℝ) 1, χ r = 0) ∧ (∀ r, 2 ≤ r → χ r = 1) ∧
      (∀ r, 2*d ≤ r → ω r = 0) ∧ (∀ r, r ≤ d → ω r = 1) ∧
      (∀ y, |y-t| ≤ d → Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore) ∧
      ∀ (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ], μ.map visitPair = D.visitLaw →
        ∀ ε > (0 : ℝ), ∀ θ > (0 : ℝ),
          (∀ᶠ n : ℕ in atTop,
            Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
              ∀ F ∈ fits row, ∀ y, |y-t| ≤ d →
                |cutoffMoment (fun p => symmetricRow D.density p.1 p.2) χ ω F y
                    ((n : ℝ) ^ (-1/1000 : ℝ))| ≤
                  θ * ((n : ℝ) ^ (-1/3 : ℝ) * Real.log n))) ∧
          (Tendsto D.threshold atTop (𝓝 0) → ∀ᶠ n : ℕ in atTop,
            Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
              ∀ F ∈ fits row, ∀ y, |y-t| ≤ d →
                |cutoffMoment (fun p => symmetricRow D.density p.1 p.2) χ ω F y
                    ((n : ℝ) ^ (-1/1000 : ℝ))| ≤
                  θ * (LEANI1.scale n * Real.log n))) := by
  obtain ⟨d,hd,χ,ω,hχ,hω,hχ₀,hχ₁,hω₀,hω₁,hflat,_,hbound⟩ :=
    eventual_comb_cutoff_moment_rate hD ht
  refine ⟨d,hd,χ,ω,hχ,hω,hχ₀,hχ₁,hω₀,hω₁,hflat,?_⟩
  intro μ inst hμ ε hε θ hθ
  exact comb_normalize_cutoff_bound hD hθ (hbound μ hμ hε)

#print axioms comb_normalize_cutoff_bound
#print axioms eventual_comb_normalized_cutoff

end GW.LEANFULLD
