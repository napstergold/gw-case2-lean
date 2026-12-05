import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set MeasureTheory Filter
open scoped Topology

namespace GW.LEANL6

private noncomputable def unitVolume : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsFiniteMeasure unitVolume := by
  unfold unitVolume
  infer_instance

private theorem unitVolume_ae : ∀ᵐ t ∂unitVolume, t ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

/-- Differentiate a weighted average of affine sections. The two coefficients
used for the endpoints of a divided difference both have absolute value at
most one on the parameter interval. -/
private theorem affine_average_deriv {ψ D c A B : ℝ → ℝ} {x K₀ K₁ : ℝ}
    (hψ : ∀ u, HasDerivAt ψ (D u) u) (hD : Continuous D)
    (hc : Continuous c) (hA : Continuous A) (hB : Continuous B)
    (hc₀ : ∀ t ∈ Icc (0 : ℝ) 1, |c t| ≤ 1)
    (hA₀ : ∀ t ∈ Icc (0 : ℝ) 1, |A t| ≤ 1)
    (hK₀ : ∀ u, |ψ u| ≤ K₀) (hK₁ : ∀ u, |D u| ≤ K₁) :
    HasDerivAt (fun z => ∫ t, c t * ψ (z*A t+B t) ∂unitVolume)
      (∫ t, (c t*A t) * D (x*A t+B t) ∂unitVolume) x := by
  have hψcont : Continuous ψ := continuous_iff_continuousAt.mpr fun u => (hψ u).continuousAt
  have hm (z : ℝ) : Continuous (fun t => c t * ψ (z*A t+B t)) :=
    hc.mul (hψcont.comp ((continuous_const.mul hA).add hB))
  have hm' (z : ℝ) : Continuous (fun t => (c t*A t) * D (z*A t+B t)) :=
    (hc.mul hA).mul (hD.comp ((continuous_const.mul hA).add hB))
  have hb₀ : Integrable (fun t => c t * ψ (x*A t+B t)) unitVolume := by
    refine (integrable_const K₀).mono' (hm x).aestronglyMeasurable ?_
    filter_upwards [unitVolume_ae] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hc₀ t ht) (abs_nonneg _)).trans
      (by simpa using hK₀ (x*A t+B t))
  have result := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := unitVolume)
    (F := fun z t => c t * ψ (z*A t+B t))
    (F' := fun z t => (c t*A t) * D (z*A t+B t))
    (bound := fun _ => K₁) (ε := 1) (by norm_num)
    (Eventually.of_forall fun z => (hm z).aestronglyMeasurable) hb₀
    (hm' x).aestronglyMeasurable ?_ (integrable_const K₁) ?_
  · exact result.2
  · filter_upwards [unitVolume_ae] with t ht z _
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h := mul_le_mul (hc₀ t ht) (hA₀ t ht) (abs_nonneg _) zero_le_one
    rw [one_mul] at h
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
      (by simpa using hK₁ (z*A t+B t))
  · filter_upwards with t z _
    have ha := ((hasDerivAt_id z).mul_const (A t)).add_const (B t)
    have h := ((hψ (z*A t+B t)).comp z ha).const_mul (c t)
    convert h using 1
    simp [Function.comp_def]
    ring

/-- Partial derivatives of the integral divided difference, including on the
diagonal. Writing it as an average avoids division by the fitted gap. -/
theorem near_weight_partials {ψ D DD : ℝ → ℝ} {x y K₀ K₁ K₂ : ℝ}
    (hψ : ∀ u, HasDerivAt ψ (D u) u) (hD : ∀ u, HasDerivAt D (DD u) u)
    (hDD : Continuous DD)
    (h₀ : ∀ u, |ψ u| ≤ K₀) (h₁ : ∀ u, |D u| ≤ K₁) (h₂ : ∀ u, |DD u| ≤ K₂) :
    HasDerivAt (fun z => ∫ t in Icc (0:ℝ) 1, ψ ((1-t)*z+t*y))
      (∫ t in Icc (0:ℝ) 1, (1-t)*D ((1-t)*x+t*y)) x ∧
    HasDerivAt (fun z => ∫ t in Icc (0:ℝ) 1, ψ ((1-t)*x+t*z))
      (∫ t in Icc (0:ℝ) 1, t*D ((1-t)*x+t*y)) y ∧
    HasDerivAt (fun z => ∫ t in Icc (0:ℝ) 1, (1-t)*D ((1-t)*x+t*z))
      (∫ t in Icc (0:ℝ) 1, ((1-t)*t)*DD ((1-t)*x+t*y)) y := by
  have hDcont : Continuous D := continuous_iff_continuousAt.mpr fun u => (hD u).continuousAt
  have hl : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id
  have hleft : ∀ t ∈ Icc (0:ℝ) 1, |1-t| ≤ 1 := by
    intro t ht
    exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hright : ∀ t ∈ Icc (0:ℝ) 1, |t| ≤ 1 :=
    fun t ht => (abs_of_nonneg ht.1).trans_le ht.2
  have hone : ∀ t ∈ Icc (0:ℝ) 1, |(fun _ : ℝ => (1:ℝ)) t| ≤ 1 := by simp
  constructor
  · simpa [unitVolume, mul_comm] using affine_average_deriv
      (x := x) (c := fun _ => 1) (A := fun t => 1-t) (B := fun t => t*y)
      hψ hDcont continuous_const hl (continuous_id.mul continuous_const)
      hone hleft h₀ h₁
  constructor
  · simpa [unitVolume, add_comm, mul_comm] using affine_average_deriv
      (x := y) (c := fun _ => 1) (A := id) (B := fun t => (1-t)*x)
      hψ hDcont continuous_const continuous_id (hl.mul continuous_const)
      hone hright h₀ h₁
  · simpa [unitVolume, add_comm, mul_comm] using affine_average_deriv
      (x := y) (c := fun t => 1-t) (A := id) (B := fun t => (1-t)*x)
      hD hDD hl continuous_id (hl.mul continuous_const) hleft hright h₁ h₂

private theorem unit_average_bound {f : ℝ → ℝ} {K : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ K) :
    |(∫ t in Icc (0 : ℝ) 1, f t)| ≤ K := by
  have h : ∀ᵐ t ∂unitVolume, ‖f t‖ ≤ K :=
    unitVolume_ae.mono fun t ht => by simpa [Real.norm_eq_abs] using hf t ht
  have hvol : unitVolume.real univ = 1 := by
    simp [unitVolume, measureReal_def, Real.volume_Icc]
  rw [← Real.norm_eq_abs]
  change ‖∫ t, f t ∂unitVolume‖ ≤ K
  exact (norm_integral_le_of_norm_le_const h).trans_eq (by rw [hvol, mul_one])

/-- The near score and its three partials have the same bounds as the
first three derivatives of the scaled bump. Together with the fitted
range lemma these bounds give the near multiplier with effective gap s. -/
theorem near_weight_envelopes {ψ D DD : ℝ → ℝ} {x y K₀ K₁ K₂ : ℝ}
    (h₀ : ∀ u, |ψ u| ≤ K₀) (h₁ : ∀ u, |D u| ≤ K₁) (h₂ : ∀ u, |DD u| ≤ K₂) :
    |(∫ t in Icc (0:ℝ) 1, ψ ((1-t)*x+t*y))| ≤ K₀ ∧
    |(∫ t in Icc (0:ℝ) 1, (1-t)*D ((1-t)*x+t*y))| ≤ K₁ ∧
    |(∫ t in Icc (0:ℝ) 1, t*D ((1-t)*x+t*y))| ≤ K₁ ∧
    |(∫ t in Icc (0:ℝ) 1, ((1-t)*t)*DD ((1-t)*x+t*y))| ≤ K₂ := by
  have hl : ∀ t ∈ Icc (0:ℝ) 1, |1-t| ≤ 1 := by
    intro t ht
    exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hr : ∀ t ∈ Icc (0:ℝ) 1, |t| ≤ 1 :=
    fun t ht => (abs_of_nonneg ht.1).trans_le ht.2
  have hmul {a b K : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ K) : |a*b| ≤ K := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by simpa using hb)
  exact ⟨unit_average_bound fun _ _ => h₀ _,
    unit_average_bound fun t ht => hmul (hl t ht) (h₁ _),
    unit_average_bound fun t ht => hmul (hr t ht) (h₁ _),
    unit_average_bound fun t ht => hmul (hmul (hl t ht) (hr t ht)) (h₂ _)⟩

/-- The affine-average definition is the ordinary divided difference off
the diagonal, and the underlying identity also holds when the endpoints agree. -/
theorem near_weight_identity {φ ψ : ℝ → ℝ} {x y : ℝ}
    (hφ : ∀ u, HasDerivAt φ (ψ u) u) (hψ : Continuous ψ) :
    (y-x) * (∫ t in Icc (0:ℝ) 1, ψ ((1-t)*x+t*y)) = φ y - φ x := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun z => φ ((1-z)*x+z*y)) (ψ ((1-t)*x+t*y)*(y-x)) t := by
    have h := (((hasDerivAt_id t).const_sub 1).mul_const x).add
      ((hasDerivAt_id t).mul_const y)
    have hh := (hφ ((1-t)*x+t*y)).comp t h
    convert hh using 1
    simp [Function.comp_def, sub_eq_add_neg, add_comm]
  have hcont : Continuous (fun t => ψ ((1-t)*x+t*y)*(y-x)) :=
    (hψ.comp (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))).mul continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hcont.intervalIntegrable 0 1)
  simp only [sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero] at h
  rwa [intervalIntegral.integral_mul_const, mul_comm, intervalIntegral.integral_of_le
    zero_le_one, ← integral_Icc_eq_integral_Ioc] at h

#print axioms near_weight_identity
#print axioms near_weight_partials
#print axioms near_weight_envelopes

end GW.LEANL6
