import GW.LEANFULLA.ProfileMinorant
import Mathlib.Analysis.Convex.Deriv

/-! The left slope locates a unique tilted minimizing split. -/

open Set

noncomputable section

namespace GW.LEANFULLA

private theorem profile_leftSlope_lt_secant {A : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ A g)
    {x t : ℝ} (hx : x ∈ interior A) (ht : t ∈ A) (hxt : x < t) :
    leftSlope g x ≤ slope g x t :=
  (hg.leftDeriv_le_rightDeriv_of_mem_interior hx).trans
    (hg.rightDeriv_le_slope_of_mem_interior hx ht hxt)

/-- The sign of the left derivative of a convex function with a unique
minimum locates that minimum, including when it is an endpoint. -/
theorem profile_leftSlope_sign_of_unique_min {A : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ A g)
    {x t : ℝ} (hx : x ∈ interior A) (ht : t ∈ A)
    (hmin : ∀ y ∈ A, g t ≤ g y)
    (hunique : ∀ y ∈ A, g y = g t → y = t) :
    (0 < leftSlope g x ↔ t < x) ∧ (x ≠ t → (leftSlope g x < 0 ↔ x < t)) := by
  have hpos (h : t < x) : 0 < leftSlope g x := by
    have hlt := lt_of_le_of_ne (hmin x (interior_subset hx)) fun he => h.ne' (hunique x (interior_subset hx) he.symm)
    apply lt_of_lt_of_le _ (hg.slope_le_leftDeriv_of_mem_interior ht hx h)
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr h)
  have hneg (h : x < t) : leftSlope g x < 0 := by
    have hlt := lt_of_le_of_ne (hmin x (interior_subset hx))
      fun he => h.ne (hunique x (interior_subset hx) he.symm)
    apply lt_of_le_of_lt (profile_leftSlope_lt_secant hg hx ht h)
    rw [slope_def_field]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr h)
  have hzero (h : x = t) : leftSlope g x ≤ 0 := by
    subst t
    rw [leftSlope,hg.leftDeriv_eq_sSup_slope_of_mem_interior hx]
    have hs : ({y : ℝ | y ∈ A ∧ y < x}).Nonempty := by
      have hN : A ∈ nhds x := mem_interior_iff_mem_nhds.mp hx
      obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 hN
      refine ⟨x-ε/2,hball ?_,by linarith only [hε]⟩
      rw [Metric.mem_ball,Real.dist_eq,show x-ε/2-x = -(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    apply csSup_le (hs.image _)
    rintro _ ⟨y,hy,rfl⟩
    rw [slope_comm,slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmin y hy.1)) (sub_nonneg.mpr hy.2.le)
  refine ⟨⟨fun h => ?_,hpos⟩,fun hn => ⟨fun h => ?_,hneg⟩⟩
  · rcases lt_trichotomy x t with hxt | heq | htx
    · exact (not_lt_of_ge (hneg hxt).le h).elim
    · exact (not_lt_of_ge (hzero heq) h).elim
    · exact htx
  · rcases lt_or_gt_of_ne hn with hxt | htx
    · exact hxt
    · exact (not_lt_of_ge (hpos htx).le h).elim

/-- At a differentiability level of the minimum value, the clipped or
unclipped slope tests can use the same unique split of the tilted minorant. -/
theorem profile_minorant_leftSlope_inverse {A : Set ℝ} (hA : Convex ℝ A)
    {f : ℝ → ℝ} (hf : BddBelow (f '' A))
    (hb : ∀ v : ℝ, BddBelow ((fun t => f t-v*t) '' A))
    {v d x t : ℝ} (hx : x ∈ interior A) (ht : t ∈ A)
    (hmin : ∀ y ∈ A, f t-v*t ≤ f y-v*y)
    (hd : HasDerivAt (profileTiltedMinimum A f) d v) :
    (v < leftSlope (greatestConvexMinorant A f) x ↔ t < x) ∧
      (x ≠ t → (leftSlope (greatestConvexMinorant A f) x < v ↔ x < t)) := by
  let C := greatestConvexMinorant A f
  let g (x : ℝ) := C x - v*x
  have hC : ConvexOn ℝ A C := (profile_minorant_spec hA hf).1
  have hlin : ConcaveOn ℝ A (fun x => v*x) := by
    refine ⟨hA,?_⟩
    intro i _ j _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have hg : ConvexOn ℝ A g := hC.sub hlin
  obtain ⟨_,hCt⟩ := profile_minorant_tilt_contact hA hf v ht hmin
  have hU : ∀ y ∈ A, g y = g t → y = t := by
    intro y hy he
    have hminy : ∀ u ∈ A, g y ≤ g u := fun u hu => he.le.trans (hCt u hu)
    exact (profile_minorant_tilt_argmin_of_hasDerivAt hA hf hb ht hy hmin hminy hd).trans
      (profile_minorant_tilt_argmin_of_hasDerivAt hA hf hb ht ht hmin hCt hd).symm
  have hsub : leftSlope g x = leftSlope C x - v := by
    simpa only [leftSlope,g,id_eq,mul_one] using
      ((hC.hasDerivWithinAt_leftDeriv_of_mem_interior hx).sub
      (((hasDerivAt_id x).const_mul v).hasDerivWithinAt)).derivWithin (uniqueDiffWithinAt_Iio x)
  obtain ⟨hpos,hneg⟩ := profile_leftSlope_sign_of_unique_min hg hx ht hCt hU
  rw [hsub,sub_pos] at hpos
  refine ⟨hpos,fun h => ?_⟩
  simpa only [hsub,sub_neg] using hneg h

#print axioms profile_leftSlope_sign_of_unique_min
#print axioms profile_minorant_leftSlope_inverse

end GW.LEANFULLA
