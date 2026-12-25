import GW.LEANFULLA.ProfileMinorant
import GW.LEANFULLA.ProfileWholeWindow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.Rademacher

/-! Tilted minimum values on the line and closed half-lines. -/

open Filter Set MeasureTheory
open scoped Topology NNReal

noncomputable section

namespace GW.LEANFULLA

theorem profile_tiltedMinimum_concave {A : Set ℝ} (hA : A.Nonempty) {f : ℝ → ℝ}
    (hbelow : ∀ v, BddBelow ((fun t => f t-v*t) '' A)) :
    ConcaveOn ℝ univ (profileTiltedMinimum A f) := by
  refine ⟨convex_univ,?_⟩
  intro v _ w _ a b ha hb hab
  apply le_csInf (hA.image _)
  rintro _ ⟨t,ht,rfl⟩
  have hv := csInf_le (hbelow v) (mem_image_of_mem (fun x => f x-v*x) ht)
  have hw := csInf_le (hbelow w) (mem_image_of_mem (fun x => f x-w*x) ht)
  change a*profileTiltedMinimum A f v + b*profileTiltedMinimum A f w ≤ f t-(a*v+b*w)*t
  calc
    _ ≤ a*(f t-v*t)+b*(f t-w*t) :=
      add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hw hb)
    _ = _ := by linear_combination (f t)*hab

/-- A closed spatial domain containing zero attains its tilted minimum
when the continuous tilted path grows at both ends. -/
theorem profile_tiltedMinimum_attains {A : Set ℝ} (hA : IsClosed A) (h0 : 0 ∈ A)
    {f : ℝ → ℝ} (hf : Continuous f) {v : ℝ}
    (h : Tendsto (fun t => f t-v*t) (cocompact ℝ) atTop) :
    ∃ t ∈ A, ∀ x ∈ A, f t-v*t ≤ f x-v*x := by
  let g (t : ℝ) := f t-v*t
  have hg : Continuous g := hf.sub (by fun_prop)
  have hc : ∀ᶠ x in cocompact ℝ, g 0 ≤ g x := tendsto_atTop.1 h (g 0)
  exact hg.continuousOn.exists_isMinOn' hA h0 (hc.filter_mono inf_le_left)

/-- Compact localization gives a Lipschitz bound for the whole minimum
on each bounded band of trial levels. -/
theorem profile_tiltedMinimum_lipschitz_band {A : Set ℝ} (hA : 0 ∈ A)
    {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ}
    (hneg : Tendsto (fun t => f t-(-K)*t) (cocompact ℝ) atTop)
    (hpos : Tendsto (fun t => f t-K*t) (cocompact ℝ) atTop) :
    ∃ C : ℝ≥0, LipschitzOnWith C (profileTiltedMinimum A f) (Icc (-K) K) := by
  have hloc := profile_tilted_inf_eventually_whole hf (c := 1) zero_le_one
    (by simpa only [one_mul] using hneg) (by simpa only [one_mul] using hpos)
  obtain ⟨R,hR,hr⟩ := (hloc.and (eventually_ge_atTop (0 : ℝ))).exists
  let D := A ∩ Icc (-R) R
  have hD : D.Nonempty := ⟨0,hA,neg_nonpos.mpr hr,hr⟩
  have hdf : BddBelow (f '' D) :=
    (isCompact_Icc.image hf).bddBelow.mono (image_mono inter_subset_right)
  refine ⟨⟨R,hr⟩,?_⟩
  have hLip := profile_tilted_inf_lipschitz hD hdf (C := ⟨R,hr⟩)
    (slope := id) (fun t ht => abs_le.mpr ht.2)
  have heq (v : ℝ) (hv : v ∈ Icc (-K) K) :
      sInf ((fun x => f x-v*id x) '' D) = profileTiltedMinimum A f v := by
    simpa only [one_mul,id_eq,D,profileTiltedMinimum] using hR v hv A hA
  intro v hv w hw
  rw [← heq v hv,← heq w hw]
  exact hLip v w

theorem ae_differentiable_profile_tiltedMinimum {A : Set ℝ} (hA : 0 ∈ A)
    {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ v, Tendsto (fun t => f t-v*t) (cocompact ℝ) atTop) :
    ∀ᵐ v ∂(volume : Measure ℝ), DifferentiableAt ℝ (profileTiltedMinimum A f) v := by
  have hlocal (K : ℕ) : ∀ᵐ v ∂(volume : Measure ℝ),
      v ∈ Ioo (-(K:ℝ)) K → DifferentiableAt ℝ (profileTiltedMinimum A f) v := by
    obtain ⟨C,hC⟩ := profile_tiltedMinimum_lipschitz_band hA hf (h (-(K:ℝ))) (h K)
    have hdiff := hC.ae_differentiableWithinAt_of_mem_of_real (μ := (volume : Measure ℝ))
    filter_upwards [hdiff] with v hv hv'
    exact (hv (Ioo_subset_Icc_self hv')).differentiableAt
      (Icc_mem_nhds hv'.1 hv'.2)
  filter_upwards [ae_all_iff.mpr hlocal] with v hv
  obtain ⟨K,hK⟩ := exists_nat_gt |v|
  exact hv K ⟨by linarith only [hK,neg_abs_le v],(le_abs_self v).trans_lt hK⟩

#print axioms profile_tiltedMinimum_concave
#print axioms profile_tiltedMinimum_attains
#print axioms profile_tiltedMinimum_lipschitz_band
#print axioms ae_differentiable_profile_tiltedMinimum

end GW.LEANFULLA
