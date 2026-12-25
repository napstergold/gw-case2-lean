import GW.LEANFULLA.ProfileSlopeInverse
import GW.LEANFULLA.ProfileEnvelope

/-! The spatial intervals between the free and constrained inverse slopes. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

def profileSplit (A : Set ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  -deriv (profileTiltedMinimum A f) v

private theorem profile_tilt_bdd_on {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop)
    (A : Set ℝ) (v : ℝ) : BddBelow ((fun x => f x-v*x) '' A) := by
  let g (x : ℝ) := f x-v*x
  have hg : Continuous g := hf.sub (by fun_prop)
  refine ⟨g (LEANINT.wholeMin g),?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact LEANINT.wholeMin_optimal hg (h v) x

private theorem profile_bdd_on {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop)
    (A : Set ℝ) : BddBelow (f '' A) := by
  simpa only [zero_mul,sub_zero] using profile_tilt_bdd_on hf h A 0

theorem profile_split_eq_of_min {A : Set ℝ} (hA : Convex ℝ A)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop)
    {v x : ℝ} (hx : x ∈ A) (hmin : ∀ u ∈ A, f x-v*x ≤ f u-v*u)
    (hd : DifferentiableAt ℝ (profileTiltedMinimum A f) v) :
    x = profileSplit A f v := by
  have hb := profile_bdd_on hf hcoer A
  obtain ⟨_,hg⟩ := profile_minorant_tilt_contact hA hb v hx hmin
  exact profile_minorant_tilt_argmin_of_hasDerivAt hA hb (profile_tilt_bdd_on hf hcoer A)
    hx hx hmin hg hd.hasDerivAt

theorem profile_split_minimizes {A : Set ℝ} (hA : Convex ℝ A) (hcl : IsClosed A) (h0 : 0 ∈ A)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop)
    {v : ℝ} (hd : DifferentiableAt ℝ (profileTiltedMinimum A f) v) :
    let t := profileSplit A f v
    t ∈ A ∧ ∀ x ∈ A, f t-v*t ≤ f x-v*x := by
  dsimp only
  obtain ⟨x,hx,hm⟩ := profile_tiltedMinimum_attains hcl h0 hf (hcoer v)
  have he := profile_split_eq_of_min hA hf hcoer hx hm hd
  rw [he] at hx hm
  exact ⟨hx,hm⟩

private theorem profile_leftSlope_at_split {A : Set ℝ} (hA : Convex ℝ A) (hcl : IsClosed A)
    (h0 : 0 ∈ A) {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop)
    {v : ℝ} (hd : DifferentiableAt ℝ (profileTiltedMinimum A f) v) {x : ℝ} (hx : x ∈ interior A) :
    let t := profileSplit A f v
    (v < leftSlope (greatestConvexMinorant A f) x ↔ t < x) ∧
      (x ≠ t → (leftSlope (greatestConvexMinorant A f) x < v ↔ x < t)) := by
  obtain ⟨ht,hm⟩ := profile_split_minimizes hA hcl h0 hf hcoer hd
  exact profile_minorant_leftSlope_inverse hA (profile_bdd_on hf hcoer A)
    (profile_tilt_bdd_on hf hcoer A) hx ht hm hd.hasDerivAt

/-- For a positive trial level the excess superlevel set is the interval
between the free split and the right-half split. -/
theorem profile_positive_slope_thresholds {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop)
    {v : ℝ} (hv : 0 < v)
    (hdF : DifferentiableAt ℝ (profileTiltedMinimum univ f) v)
    (hdP : DifferentiableAt ℝ (profileTiltedMinimum (Ici 0) f) v) :
    let tF := profileSplit univ f v
    let tP := profileSplit (Ici 0) f v
    tF ≤ tP ∧ ∀ x,
      (v < leftSlope (greatestConvexMinorant univ f) x ↔ tF < x) ∧
      (v < clippedSlope f x ↔ tP < x) := by
  intro tF tP
  have h0R : (0:ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  obtain ⟨_,hmF⟩ := profile_split_minimizes convex_univ isClosed_univ (mem_univ 0) hf hcoer hdF
  obtain ⟨htP,_⟩ := profile_split_minimizes (convex_Ici _) isClosed_Ici h0R hf hcoer hdP
  have hOrder : tF ≤ tP := by
    by_cases hF : tF ∈ Ici 0
    · exact (profile_split_eq_of_min (convex_Ici _) hf hcoer hF (fun x _ => hmF x (mem_univ _)) hdP).le
    · exact (le_of_not_ge hF).trans htP
  refine ⟨hOrder,fun x => ⟨(profile_leftSlope_at_split convex_univ isClosed_univ
    (mem_univ 0) hf hcoer hdF (by simp)).1,?_⟩⟩
  by_cases hx : 0 < x
  · have hp := (profile_leftSlope_at_split (convex_Ici _) isClosed_Ici h0R hf hcoer hdP
      (show x ∈ interior (Ici 0) by simpa using hx)).1
    simp only [clippedSlope,not_lt_of_gt hx,if_false,if_pos hx,lt_max_iff,not_lt_of_gt hv,or_false,hp,tP]
  · have ht : ¬ tP < x := not_lt_of_ge ((le_of_not_gt hx).trans htP)
    by_cases hx' : x < 0
    · simp only [clippedSlope,if_pos hx',lt_min_iff,not_lt_of_gt hv,and_false,ht]
    · simp only [clippedSlope,if_neg hx',if_neg hx,not_lt_of_gt hv,ht]

/-- For a negative trial level the excess sublevel set is the interval
between the left-half split and the free split, up to its endpoints. -/
theorem profile_negative_slope_thresholds {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : ∀ v, Tendsto (fun x => f x-v*x) (cocompact ℝ) atTop)
    {v : ℝ} (hv : v < 0)
    (hdF : DifferentiableAt ℝ (profileTiltedMinimum univ f) v)
    (hdP : DifferentiableAt ℝ (profileTiltedMinimum (Iic 0) f) v) :
    let tF := profileSplit univ f v
    let tP := profileSplit (Iic 0) f v
    tP ≤ tF ∧ ∀ x, x ≠ tF → x ≠ tP →
      (leftSlope (greatestConvexMinorant univ f) x < v ↔ x < tF) ∧
      (clippedSlope f x < v ↔ x < tP) := by
  intro tF tP
  have h0L : (0:ℝ) ∈ Iic 0 := mem_Iic.mpr le_rfl
  obtain ⟨_,hmF⟩ := profile_split_minimizes convex_univ isClosed_univ (mem_univ 0) hf hcoer hdF
  obtain ⟨htP,_⟩ := profile_split_minimizes (convex_Iic _) isClosed_Iic h0L hf hcoer hdP
  have hOrder : tP ≤ tF := by
    by_cases hF : tF ∈ Iic 0
    · exact (profile_split_eq_of_min (convex_Iic _) hf hcoer hF (fun x _ => hmF x (mem_univ _)) hdP).ge
    · exact htP.trans (le_of_not_ge hF)
  refine ⟨hOrder,fun x hxF hxP => ⟨(profile_leftSlope_at_split convex_univ isClosed_univ
    (mem_univ 0) hf hcoer hdF (by simp)).2 hxF,?_⟩⟩
  by_cases hx : x < 0
  · have hp := (profile_leftSlope_at_split (convex_Iic _) isClosed_Iic h0L hf hcoer hdP
      (show x ∈ interior (Iic 0) by simpa using hx)).2 hxP
    simp only [clippedSlope,if_pos hx,min_lt_iff,not_lt_of_gt hv,or_false,hp,tP]
  · have ht : ¬ x < tP := not_lt_of_ge (htP.trans (le_of_not_gt hx))
    by_cases hx' : 0 < x
    · simp only [clippedSlope,if_neg hx,if_pos hx',max_lt_iff,not_lt_of_gt hv,and_false,ht]
    · simp only [clippedSlope,if_neg hx,if_neg hx',not_lt_of_gt hv,ht]

/-- The two spatial slopes are measurable. Clipping preserves the order
on each half and gives the correct ordering across zero. -/
theorem measurable_profile_slopes {f : ℝ → ℝ} (hB : BddBelow (range f)) :
    Measurable (leftSlope (greatestConvexMinorant univ f)) ∧ Measurable (clippedSlope f) := by
  have hfull := (profile_minorant_spec convex_univ
    (show BddBelow (f '' univ) by simpa only [image_univ] using hB)).1
  have hL := (profile_minorant_spec (convex_Iic (0:ℝ))
    (hB.mono (image_subset_range f (Iic 0)))).1
  have hU := (profile_minorant_spec (convex_Ici (0:ℝ))
    (hB.mono (image_subset_range f (Ici 0)))).1
  have hfmono : Monotone (leftSlope (greatestConvexMinorant univ f)) := by
    intro x y hxy
    exact hfull.monotoneOn_leftDeriv (by simp) (by simp) hxy
  have hclip : Monotone (clippedSlope f) := by
    intro x y hxy
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rcases lt_trichotomy y 0 with hy | rfl | hy
      · simp only [clippedSlope,if_pos hx,if_pos hy]
        exact min_le_min
          (hL.monotoneOn_leftDeriv (by simpa using hx) (by simpa using hy) hxy) le_rfl
      · simp [clippedSlope,hx,min_le_right]
      · simp only [clippedSlope,if_pos hx,if_neg (not_lt_of_gt hy),if_pos hy]
        exact (min_le_right _ _).trans (le_max_right _ _)
    · rcases eq_or_lt_of_le hxy with rfl | hy
      · exact le_rfl
      · simp only [clippedSlope,lt_self_iff_false,if_false,if_neg (not_lt_of_gt hy),if_pos hy]
        exact le_max_right _ _
    · have hy := hx.trans_le hxy
      simp only [clippedSlope,if_neg (not_lt_of_gt hx),if_neg (not_lt_of_gt hy),if_pos hx,if_pos hy]
      exact max_le_max
        (hU.monotoneOn_leftDeriv (by simpa using hx) (by simpa using hy) hxy) le_rfl
  exact ⟨hfmono.measurable,hclip.measurable⟩

#print axioms measurable_profile_slopes
#print axioms profile_split_eq_of_min
#print axioms profile_split_minimizes
#print axioms profile_positive_slope_thresholds
#print axioms profile_negative_slope_thresholds

end GW.LEANFULLA
