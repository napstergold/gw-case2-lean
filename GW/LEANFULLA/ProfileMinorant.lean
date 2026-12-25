import GW.LEANFULLA.Statement
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The greatest convex minorant in the paper's limiting functional. -/

open Filter Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

private def profileMinorantValues (A : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  {z | ∃ g : ℝ → ℝ, ConvexOn ℝ A g ∧ (∀ u ∈ A, g u ≤ f u) ∧ g x = z}

private theorem profile_minorant_values_bdd {A : Set ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ A) :
    BddAbove (profileMinorantValues A f x) := by
  refine ⟨f x,?_⟩
  rintro z ⟨g,_,hg,rfl⟩
  exact hg x hx

theorem profile_minorant_le {A : Set ℝ} {f g : ℝ → ℝ} {x : ℝ} (hx : x ∈ A)
    (hg : ConvexOn ℝ A g) (hle : ∀ u ∈ A, g u ≤ f u) :
    g x ≤ greatestConvexMinorant A f x :=
  le_csSup (profile_minorant_values_bdd hx) ⟨g,hg,hle,rfl⟩

/-- Bounds at each argument suffice to take the pointwise supremum of
convex minorants, including on either closed half-line. -/
theorem profile_minorant_spec {A : Set ℝ} (hA : Convex ℝ A) {f : ℝ → ℝ}
    (hf : BddBelow (f '' A)) :
    ConvexOn ℝ A (greatestConvexMinorant A f) ∧
      ∀ x ∈ A, greatestConvexMinorant A f x ≤ f x := by
  obtain ⟨B,hB⟩ := hf
  have hne (x : ℝ) : (profileMinorantValues A f x).Nonempty :=
    ⟨B,fun _ => B,convexOn_const _ hA,fun u hu => hB (mem_image_of_mem f hu),rfl⟩
  constructor
  · refine ⟨hA,?_⟩
    intro x hx y hy a b ha hb hab
    apply csSup_le (hne _)
    rintro _ ⟨g,hg,hg_le,rfl⟩
    exact (hg.2 hx hy ha hb hab).trans (add_le_add
      (mul_le_mul_of_nonneg_left (profile_minorant_le hx hg hg_le) ha)
      (mul_le_mul_of_nonneg_left (profile_minorant_le hy hg hg_le) hb))
  · intro x hx
    apply csSup_le (hne _)
    rintro _ ⟨g,_,hg,rfl⟩
    exact hg x hx

/-- The slope-v affine minorant given by the tilted minimum touches the
greatest minorant wherever the original tilted objective is minimized. -/
theorem profile_minorant_tilt_contact {A : Set ℝ} (hA : Convex ℝ A)
    {f : ℝ → ℝ} (hf : BddBelow (f '' A)) (v : ℝ) {x : ℝ} (hx : x ∈ A)
    (hmin : ∀ t ∈ A, f x - v*x ≤ f t - v*t) :
    greatestConvexMinorant A f x = f x ∧
      ∀ t ∈ A, greatestConvexMinorant A f x - v*x ≤ greatestConvexMinorant A f t - v*t := by
  let L (t : ℝ) := f x - v*x + v*t
  have hL : ConvexOn ℝ A L := by
    refine ⟨hA,?_⟩
    intro u _ w _ a b _ _ hab
    simp only [L,smul_eq_mul]
    apply le_of_eq
    linear_combination -(f x - v*x)*hab
  have hLf (t : ℝ) (ht : t ∈ A) : L t ≤ f t := by
    dsimp only [L]
    linarith only [hmin t ht]
  have heq : greatestConvexMinorant A f x = f x := le_antisymm
    ((profile_minorant_spec hA hf).2 x hx) (by simpa only [L,sub_add_cancel] using profile_minorant_le hx hL hLf)
  refine ⟨heq,fun t ht => ?_⟩
  have hLt := profile_minorant_le ht hL hLf
  rw [heq]
  dsimp only [L] at hLt
  linarith only [hLt]

def profileTiltedMinimum (A : Set ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  sInf ((fun x => f x - v*x) '' A)

theorem profile_minorant_tilt_support {A : Set ℝ} (hA : Convex ℝ A)
    {f : ℝ → ℝ} {v x : ℝ} (hx : x ∈ A) (hb : BddBelow ((fun t => f t-v*t) '' A)) :
    profileTiltedMinimum A f v + v*x ≤ greatestConvexMinorant A f x := by
  let L (t : ℝ) := profileTiltedMinimum A f v + v*t
  have hL : ConvexOn ℝ A L := by
    refine ⟨hA,?_⟩
    intro u _ w _ a b _ _ hab
    simp only [L,smul_eq_mul]
    apply le_of_eq
    linear_combination -(profileTiltedMinimum A f v)*hab
  apply profile_minorant_le hx hL
  intro t ht
  have h := csInf_le hb (mem_image_of_mem (fun t => f t-v*t) ht)
  change profileTiltedMinimum A f v ≤ f t - v*t at h
  change profileTiltedMinimum A f v + v*t ≤ f t
  linarith only [h]

/-- At a differentiability level of the minimum value, every minimizer of
the tilted greatest minorant equals the negative level derivative. -/
theorem profile_minorant_tilt_argmin_of_hasDerivAt {A : Set ℝ} (hA : Convex ℝ A)
    {f : ℝ → ℝ} (hf : BddBelow (f '' A))
    (hb : ∀ v : ℝ, BddBelow ((fun t => f t-v*t) '' A))
    {v d x y : ℝ} (hx : x ∈ A) (hy : y ∈ A)
    (hmin : ∀ t ∈ A, f x-v*x ≤ f t-v*t)
    (hmin' : ∀ t ∈ A, greatestConvexMinorant A f y-v*y ≤ greatestConvexMinorant A f t-v*t)
    (hd : HasDerivAt (profileTiltedMinimum A f) d v) :
    y = -d := by
  have hm : profileTiltedMinimum A f v = f x-v*x := by
    unfold profileTiltedMinimum
    exact IsLeast.csInf_eq ⟨mem_image_of_mem _ hx,by
      rintro _ ⟨t,ht,rfl⟩
      exact hmin t ht⟩
  obtain ⟨hcontact,_⟩ := profile_minorant_tilt_contact hA hf v hx hmin
  have hyval : greatestConvexMinorant A f y - v*y = profileTiltedMinimum A f v := by
    have hbound := profile_minorant_tilt_support hA hy (hb v)
    have hminx := hmin' x hx
    rw [hcontact,← hm] at hminx
    linarith only [hbound,hminx]
  have hmax : IsLocalMax (fun w => profileTiltedMinimum A f w + w*y) v := by
    apply Eventually.of_forall
    intro w
    have hs := profile_minorant_tilt_support hA hy (hb w)
    change profileTiltedMinimum A f w + w*y ≤ profileTiltedMinimum A f v + v*y
    linarith only [hyval,hs]
  have hz := hmax.hasDerivAt_eq_zero (hd.add ((hasDerivAt_id v).mul_const y))
  linarith only [hz]

#print axioms profile_minorant_le
#print axioms profile_minorant_spec
#print axioms profile_minorant_tilt_contact
#print axioms profile_minorant_tilt_support
#print axioms profile_minorant_tilt_argmin_of_hasDerivAt

end GW.LEANFULLA
