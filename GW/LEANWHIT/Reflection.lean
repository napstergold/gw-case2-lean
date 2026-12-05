import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone
import Mathlib.Tactic.Ring

/-! Finite Seeley reflection across the first coordinate of a closed product. -/

open Set Function
open scoped Topology

namespace GW.LEANWHIT

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private abbrev First (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X →L[ℝ] ℝ

private abbrev Second (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X →L[ℝ] First X

private structure JetOn (s : Set X) (f : X → ℝ) (D : X → First X) (B : X → Second X) : Prop where
  first : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x
  second : ∀ x ∈ s, HasFDerivWithinAt D (B x) s x
  continuous : ContinuousOn B s

private theorem JetOn.contDiffOn {s : Set X} {f : X → ℝ} {D : X → First X} {B : X → Second X}
    (h : JetOn s f D B) (hu : UniqueDiffOn ℝ s) : ContDiffOn ℝ 2 f s := by
  have hD : ContDiffOn ℝ 1 D s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hu]
    exact ⟨fun x hx => (h.second x hx).differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (h.continuous.congr fun x hx => (h.second x hx).fderivWithin (hu x hx))⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hu]
  exact ⟨fun x hx => (h.first x hx).differentiableWithinAt, by simp,
    hD.congr fun x hx => (h.first x hx).fderivWithin (hu x hx)⟩

open Classical in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem piecewise_eqOn_right {Y : Type*} {s t : Set X} {u v : X → Y}
    (h : EqOn u v (s ∩ t)) : EqOn (s.piecewise u v) v t := by
  intro x hx
  by_cases hxs : x ∈ s
  · rw [piecewise_eq_of_mem s u v hxs, h ⟨hxs, hx⟩]
  · exact piecewise_eq_of_not_mem s u v hxs

open Classical in
private theorem glueDerivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s t : Set X} (hs : IsClosed s) (ht : IsClosed t)
    {u v : X → Y} {U V : X → X →L[ℝ] Y}
    (hu : ∀ x ∈ s, HasFDerivWithinAt u (U x) s x)
    (hv : ∀ x ∈ t, HasFDerivWithinAt v (V x) t x)
    (h : EqOn u v (s ∩ t)) (h' : EqOn U V (s ∩ t)) (x : X) :
    HasFDerivWithinAt (s.piecewise u v) ((s.piecewise U V) x) (s ∪ t) x := by
  have extend {z : Set X} (hz : IsClosed z) (hnot : x ∉ z) :
      HasFDerivWithinAt (s.piecewise u v) ((s.piecewise U V) x) z x := by
    rw [HasFDerivWithinAt, not_mem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [hz.closure_eq])]
    exact HasFDerivAtFilter.of_isLittleOTVS (by simp)
  apply HasFDerivWithinAt.union
  · by_cases hxs : x ∈ s
    · rw [piecewise_eq_of_mem s U V hxs]
      exact (hu x hxs).congr' (fun _ => piecewise_eq_of_mem s u v) hxs
    · exact extend hs hxs
  · by_cases hxt : x ∈ t
    · rw [piecewise_eqOn_right h' hxt]
      exact (hv x hxt).congr' (piecewise_eqOn_right h) hxt
    · exact extend ht hxt

open Classical in
private theorem JetOn.glue {s t : Set X} {f g : X → ℝ} {D E : X → First X}
    {B C : X → Second X} (hs : IsClosed s) (ht : IsClosed t)
    (hf : JetOn s f D B) (hg : JetOn t g E C)
    (h₀ : EqOn f g (s ∩ t)) (h₁ : EqOn D E (s ∩ t)) (h₂ : EqOn B C (s ∩ t)) :
    JetOn (s ∪ t) (s.piecewise f g) (s.piecewise D E) (s.piecewise B C) :=
  ⟨fun x _ => glueDerivative hs ht hf.first hg.first h₀ h₁ x,
    fun x _ => glueDerivative hs ht hf.second hg.second h₁ h₂ x,
    (hf.continuous.congr (fun _ => piecewise_eq_of_mem s B C)).union_isClosed hs ht
      (hg.continuous.congr (piecewise_eqOn_right h₂))⟩

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private def scaleNormal (c : ℝ) : (ℝ × Z) →L[ℝ] (ℝ × Z) :=
  (c • ContinuousLinearMap.fst ℝ ℝ Z).prod (ContinuousLinearMap.snd ℝ ℝ Z)

private theorem scaleNormal_apply (c : ℝ) (p : ℝ × Z) :
    scaleNormal c p = (c * p.1, p.2) := rfl

private theorem scaleNormal_expand (c : ℝ) (p : ℝ × Z) :
    scaleNormal c p = c • (p.1, (0 : Z)) + ((0 : ℝ), p.2) := by
  ext <;> simp [scaleNormal_apply, smul_eq_mul]

private def pullFirst (A : X →L[ℝ] X) : First X →L[ℝ] First X :=
  (ContinuousLinearMap.compL ℝ X X ℝ).flip A

private theorem JetOn.comp_linear {s t : Set X} {f : X → ℝ} {D : X → First X}
    {B : X → Second X} (h : JetOn s f D B) (A : X →L[ℝ] X) (hA : MapsTo A t s) :
    JetOn t (fun x => f (A x)) (fun x => (pullFirst A) (D (A x)))
      (fun x => (pullFirst A).comp ((B (A x)).comp A)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (h.first _ (hA hx)).comp x A.hasFDerivWithinAt hA
  · intro x hx
    exact (pullFirst A).hasFDerivAt.comp_hasFDerivWithinAt x
      ((h.second _ (hA hx)).comp x A.hasFDerivWithinAt hA)
  · exact ((ContinuousLinearMap.compL ℝ X (First X) (First X) (pullFirst A)).continuous).comp_continuousOn
      (((ContinuousLinearMap.compL ℝ X X (First X)).flip A).continuous.comp_continuousOn
        (h.continuous.comp A.continuous.continuousOn hA))

private theorem JetOn.combine {s : Set X}
    {f₁ f₂ f₃ : X → ℝ} {D₁ D₂ D₃ : X → First X} {B₁ B₂ B₃ : X → Second X}
    (h₁ : JetOn s f₁ D₁ B₁) (h₂ : JetOn s f₂ D₂ B₂) (h₃ : JetOn s f₃ D₃ B₃) :
    JetOn s (fun x => (6 : ℝ) • f₁ x - (8 : ℝ) • f₂ x + (3 : ℝ) • f₃ x)
      (fun x => (6 : ℝ) • D₁ x - (8 : ℝ) • D₂ x + (3 : ℝ) • D₃ x)
      (fun x => (6 : ℝ) • B₁ x - (8 : ℝ) • B₂ x + (3 : ℝ) • B₃ x) :=
  ⟨fun x hx => (((h₁.first x hx).const_smul 6).sub ((h₂.first x hx).const_smul 8)).add
      ((h₃.first x hx).const_smul 3),
    fun x hx => (((h₁.second x hx).const_smul 6).sub ((h₂.second x hx).const_smul 8)).add
      ((h₃.second x hx).const_smul 3),
    ((h₁.continuous.const_smul (6 : ℝ)).sub (h₂.continuous.const_smul (8 : ℝ))).add
      (h₃.continuous.const_smul (3 : ℝ))⟩

/-- Extend from the positive half of a closed product. The three reflected
values at normal scales `-1,-2,-3` give matching jets of orders zero to two. -/
theorem contDiffOn_extend_half_product {s : Set Z} (hs : IsClosed s) (hu : UniqueDiffOn ℝ s)
    {f : ℝ × Z → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0 ×ˢ s)) :
    ∃ g, ContDiffOn ℝ 2 g (univ ×ˢ s) ∧ EqOn g f (Ici 0 ×ˢ s) := by
  classical
  let P := Ici (0 : ℝ) ×ˢ s
  let N := Iic (0 : ℝ) ×ˢ s
  have hP := (uniqueDiffOn_Ici (0 : ℝ)).prod hu
  let D := fderivWithin ℝ f P
  let B := fderivWithin ℝ D P
  have hD : ContDiffOn ℝ 1 D P := hf.fderivWithin hP (by decide)
  have J : JetOn P f D B :=
    ⟨fun x hx => (hf.differentiableOn (by decide) x hx).hasFDerivWithinAt,
     fun x hx => (hD.differentiableOn (by decide) x hx).hasFDerivWithinAt,
     (hD.fderivWithin hP (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn⟩
  have hm (c : ℝ) (hc : c ≤ 0) : MapsTo (scaleNormal c) N P := by
    intro x hx
    exact ⟨mul_nonneg_of_nonpos_of_nonpos hc hx.1, hx.2⟩
  let J' := JetOn.combine (J.comp_linear (scaleNormal (-1)) (hm _ (by norm_num)))
    (J.comp_linear (scaleNormal (-2)) (hm _ (by norm_num)))
    (J.comp_linear (scaleNormal (-3)) (hm _ (by norm_num)))
  have hfix (x : ℝ × Z) (hx : x ∈ P ∩ N) (c : ℝ) : scaleNormal c x = x := by
    have hz : x.1 = 0 := le_antisymm hx.2.1 hx.1.1
    ext <;> simp [scaleNormal_apply, hz]
  have glued := J.glue (isClosed_Ici.prod hs) (isClosed_Iic.prod hs) J'
  have h₀ : ∀ x ∈ P ∩ N, f x = (6 : ℝ) • f (scaleNormal (-1) x) -
      (8 : ℝ) • f (scaleNormal (-2) x) + (3 : ℝ) • f (scaleNormal (-3) x) := by
    intro x hx
    simp only [hfix x hx, smul_eq_mul]
    ring
  have h₁ : ∀ x ∈ P ∩ N, D x = (6 : ℝ) • pullFirst (scaleNormal (-1)) (D (scaleNormal (-1) x)) -
      (8 : ℝ) • pullFirst (scaleNormal (-2)) (D (scaleNormal (-2) x)) +
      (3 : ℝ) • pullFirst (scaleNormal (-3)) (D (scaleNormal (-3) x)) := by
    intro x hx
    apply ContinuousLinearMap.ext
    intro p
    simp only [hfix x hx, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, pullFirst, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, scaleNormal_expand,
      map_add, map_smul, smul_eq_mul]
    nth_rw 1 [show p = (p.1, (0 : Z)) + ((0 : ℝ), p.2) by ext <;> simp]
    simp only [map_add]
    ring
  have h₂ : ∀ x ∈ P ∩ N, B x =
      (6 : ℝ) • (pullFirst (scaleNormal (-1))).comp ((B (scaleNormal (-1) x)).comp (scaleNormal (-1))) -
      (8 : ℝ) • (pullFirst (scaleNormal (-2))).comp ((B (scaleNormal (-2) x)).comp (scaleNormal (-2))) +
      (3 : ℝ) • (pullFirst (scaleNormal (-3))).comp ((B (scaleNormal (-3) x)).comp (scaleNormal (-3))) := by
    intro x hx
    apply ContinuousLinearMap.ext
    intro p
    apply ContinuousLinearMap.ext
    intro q
    simp only [hfix x hx, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, pullFirst, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, scaleNormal_expand,
      map_add, map_smul, smul_eq_mul]
    nth_rw 1 [show p = (p.1, (0 : Z)) + ((0 : ℝ), p.2) by ext <;> simp]
    nth_rw 1 [show q = (q.1, (0 : Z)) + ((0 : ℝ), q.2) by ext <;> simp]
    simp only [map_add, ContinuousLinearMap.add_apply, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hU : P ∪ N = univ ×ˢ s := by
    ext x
    exact ⟨fun hx => ⟨trivial, hx.elim And.right And.right⟩,
      fun hx => (le_total 0 x.1).elim (fun h => Or.inl ⟨h, hx.2⟩)
        (fun h => Or.inr ⟨h, hx.2⟩)⟩
  have hC := (glued h₀ h₁ h₂).contDiffOn (hU ▸ uniqueDiffOn_univ.prod hu)
  rw [hU] at hC
  exact ⟨_, hC, fun x hx => by simp only [Set.piecewise, if_pos (show x ∈ P from hx)]⟩

#print axioms contDiffOn_extend_half_product

end
end GW.LEANWHIT
