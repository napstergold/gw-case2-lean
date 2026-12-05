import GW.LEANANN3.Boxes
import GW.LEANANN3.Tail

open Set MeasureTheory
open GW.LEANANN2

namespace GW.LEANANN3

/-- Monotonicity at the outer cuts is enough for separation everywhere in
the far boxes. Neither the far visits nor their fitted values need a small
fitting error. -/
theorem outer_fitted_geometry {y s D Δ δ : ℝ} {F φ : ℝ → ℝ}
    (w : AnnularWindow y s D) (hΔ : Δ ≤ s/2) (hδ : δ ≤ D/8)
    (hLl : |F (y-3*s)-(y-3*s)| ≤ Δ) (hLu : |F (y+3*s)-(y+3*s)| ≤ Δ)
    (hFl : |F (y-D)-(y-D)| ≤ δ) (hFu : |F (y+D)-(y+D)| ≤ δ)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0) :
    F (y+3*s)-F (y-3*s) ≤ 8*s ∧
    D/4 ≤ F (y-3*s)-F (y-D) ∧ D/4 ≤ F (y+D)-F (y+3*s) ∧
    D/4 ≤ F (y-3*s) ∧ D/4 ≤ 1-F (y+3*s) ∧
    (∀ x ≤ F (y-D), φ x = 0) ∧ (∀ x ≥ F (y+D), φ x = 0) := by
  have hs := w.scale_pos
  have hD := w.near_le_outer
  have hl := abs_le.mp hLl
  have hu := abs_le.mp hLu
  have ha := abs_le.mp hFl
  have hb := abs_le.mp hFu
  refine ⟨by linarith [hl.1,hu.2], by linarith [hl.1,ha.2], by linarith [hu.2,hb.1],
    by linarith [hl.1,w.left_nonneg], by linarith [hu.2,w.right_le_one], ?_, ?_⟩
  · intro x hx
    exact hφ x ((show 2*s < -(x-y) by linarith [ha.2]).trans_le (neg_le_abs _))
  · intro x hx
    exact hφ x ((show 2*s < x-y by linarith [hb.1]).trans_le (le_abs_self _))

/-- Concrete far parents have a fixed variation budget depending on the
outer radius and the bump derivatives. -/
noncomputable def farFittedParent {y s D Δ δ K : ℝ} {F φ ψ : ℝ → ℝ} (right : Bool)
    (w : AnnularWindow y s D) (hF : Monotone F) (hunit : ∀ x, F x ∈ Icc 0 1)
    (hΔ : Δ ≤ s/2) (hδ : δ ≤ D/8)
    (hLl : |F (y-3*s)-(y-3*s)| ≤ Δ) (hLu : |F (y+3*s)-(y+3*s)| ≤ Δ)
    (hFl : |F (y-D)-(y-D)| ≤ δ) (hFu : |F (y+D)-(y+D)| ≤ δ)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hψc : Continuous ψ)
    (hK : 0 ≤ K) (h₀ : ∀ u, |φ u| ≤ K) (h₁ : ∀ u, |ψ u| ≤ K/s) :
    let A := 8+4/D
    LEANANN.FittedParent (fixedParent w (if right then 4 else 3)) F F
      ((1+A+A+A*A)*(3*K)/(D/4)) := by
  dsimp only
  have hs := w.scale_pos
  have hD : 0 < D := (show 0 < 8*s by positivity).trans_le w.near_le_outer
  have hgeom := outer_fitted_geometry w hΔ hδ hLl hLu hFl hFu hφ
  have hwidth := hgeom.1
  have hgL := hgeom.2.1
  have hgR := hgeom.2.2.1
  have hzL := hgeom.2.2.2.2.2.1
  have hzR := hgeom.2.2.2.2.2.2
  let A : ℝ := 8+4/D
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlocal := hF (show y-3*s ≤ y+3*s by linarith)
  have hgw : s ≤ D/4 := by linarith [w.near_le_outer]
  have hwidth' : F (y+3*s)-F (y-3*s) ≤ A*s := hwidth.trans
    (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith [show 0 ≤ 4/D by positivity]) hs.le)
  have hfar' : 1 ≤ A*(D/4) := by
    have heq : A*(D/4) = 2*D+1 := by dsimp [A]; field_simp; ring
    rw [heq]
    linarith
  cases right with
  | true =>
    have hr : ∀ p ∈ (fixedParent w 4).event,
        F p.2.1 ∈ Icc (F (y-3*s)) (F (y+3*s)) ∧ F p.2.2 ∈ Icc (F (y+D)) 1 := by
      intro p hp
      have h := (fixedParent w 4).outer hp.2
      change p.2.1 ∈ Icc (y-3*s) (y+3*s) ∧ p.2.2 ∈ Icc (y+D) 1 at h
      exact ⟨⟨hF h.1.1,hF h.1.2⟩,⟨hF h.2.1,(hunit _).2⟩⟩
    exact separatedFittedParent true hs hgw hA hK hlocal (hunit _).2 hwidth'
      (hfar'.trans' (by linarith [(hunit (y+D)).1])) hr hgR hder hψc h₀ h₁
      (fun u hu => hzR u hu.1)
  | false =>
    have hr : ∀ p ∈ (fixedParent w 3).event,
        F p.2.1 ∈ Icc 0 (F (y-D)) ∧ F p.2.2 ∈ Icc (F (y-3*s)) (F (y+3*s)) := by
      intro p hp
      have h := (fixedParent w 3).outer hp.2
      change p.2.1 ∈ Icc 0 (y-D) ∧ p.2.2 ∈ Icc (y-3*s) (y+3*s) at h
      exact ⟨⟨(hunit _).1,hF h.1.2⟩,⟨hF h.2.1,hF h.2.2⟩⟩
    exact separatedFittedParent false hs hgw hA hK (hunit _).1 hlocal
      (hfar'.trans' (by linarith [(hunit (y-D)).2])) hwidth' hr hgL hder hψc h₀ h₁
      (fun u hu => hzL u hu.2)

/-- Tail weights have a single active derivative. Taking the inactive
coordinate's whole fitted range does not change the variation budget. -/
noncomputable def tailFittedParent {y s D Δ K : ℝ} {F φ ψ : ℝ → ℝ} (left : Bool)
    (w : AnnularWindow y s D) (hF : Monotone F) (hunit : ∀ x, F x ∈ Icc 0 1)
    (hΔ : Δ ≤ s/2)
    (hLl : |F (y-3*s)-(y-3*s)| ≤ Δ) (hLu : |F (y+3*s)-(y+3*s)| ≤ Δ)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hψc : Continuous ψ)
    (hK : 0 ≤ K) (h₀ : ∀ u, |φ u| ≤ K) (h₁ : ∀ u, |ψ u| ≤ K/s) :
    LEANANN.FittedParent (fixedParent w (if left then 1 else 2)) F F (18*(3*K/(D/4))) := by
  have hs := w.scale_pos
  have hD := w.near_le_outer
  have hd : 0 < D/4 := by linarith
  have hsd : s ≤ D/4 := by linarith
  let a := F (y-3*s)
  let b := F (y+3*s)
  let q : ℝ := if left then 0 else 1
  let f (x : ℝ) := -(φ x/(q-x))
  let g (x : ℝ) := -(ψ x/(q-x) + φ x/(q-x)^2)
  have hgap (x) (hx : x ∈ Icc a b) : D/4 ≤ |q-x| := by
    have hl : D/4 ≤ a := by dsimp [a]; linarith [(abs_le.mp hLl).1,w.left_nonneg]
    have hu : D/4 ≤ 1-b := by dsimp [b]; linarith [(abs_le.mp hLu).2,w.right_le_one]
    cases left with
    | true => exact (show D/4 ≤ -(q-x) by dsimp [q]; linarith [hx.1]).trans (neg_le_abs _)
    | false => exact (show D/4 ≤ q-x by dsimp [q]; linarith [hx.2]).trans (le_abs_self _)
  have hne (x) (hx : x ∈ Icc a b) : q-x ≠ 0 := abs_pos.mp (hd.trans_le (hgap x hx))
  have hcφ : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hgapc : ContinuousOn (fun x => q-x) (Icc a b) := (continuous_const.sub continuous_id).continuousOn
  have hgc : ContinuousOn g (Icc a b) := ((hψc.continuousOn.div hgapc hne).add
    (hcφ.continuousOn.div (hgapc.pow 2) fun x hx => pow_ne_zero _ (hne x hx))).neg
  have hgm : Measurable g := by dsimp [g]; fun_prop
  have hfd (x) (hx : x ∈ Icc a b) : HasDerivAt f (g x) x :=
    (LEANL6.remote_weight_partials (hder x) (hne x hx)).1.neg
  let B := 3*K/(D/4)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hval (x) (hx : x ∈ Icc a b) : |f x| ≤ B := by
    simpa only [f,abs_neg] using
      (LEANL6.signed_remote_weight_envelope hs hsd (hgap x hx) hK (h₀ x) (h₁ x)).1
  have hderiv (x) (hx : x ∈ Icc a b) : |g x| ≤ B/s := by
    have heq : B/s = 3*K/(s*(D/4)) := by dsimp [B]; ring
    rw [heq]
    simpa only [g,abs_neg] using
      (LEANL6.signed_remote_weight_envelope hs hsd (hgap x hx) hK (h₀ x) (h₁ x)).2.1
  have hab : a ≤ b := hF (by linarith)
  have hw : b-a ≤ 8*s := by dsimp [a,b]; linarith [(abs_le.mp hLl).1,(abs_le.mp hLu).2]
  have heq : (1+(8:ℝ)+1+8*1)*B = 18*(3*K/(D/4)) := by dsimp [B]; ring
  cases left with
  | true =>
    have hR : ∀ p ∈ (fixedParent w 1).event, F p.2.1 ∈ Icc a b ∧ F p.2.2 ∈ Icc 0 1 := by
      intro p hp
      have h := (fixedParent w 1).outer hp.2
      change p.2.1 ∈ Icc (y-3*s) (y+3*s) ∧ p.2.2 ∈ Icc 0 1 at h
      exact ⟨⟨hF h.1.1,hF h.1.2⟩,hunit _⟩
    let P := unaryFittedParent true hs (by norm_num : 0 ≤ (8:ℝ)) hB hab zero_le_one hw
      (by norm_num) hR hgc hgm hfd hval hderiv
    exact increaseBudget (withWeight P (fun x _ => LEANTILT2.score ψ 0 x) (fun x hx _ _ => by
      change x ∈ Icc a b at hx
      change LEANTILT2.score ψ 0 x = f x
      have hn : x-0 ≠ 0 := by
        have hh := hne x hx
        simp only [q, if_true, zero_sub, neg_ne_zero] at hh
        simpa using hh
      rw [score_quotient hder hψc hn, hφ0]
      change (φ x-0)/(x-0) = -(φ x/(0-x))
      simp only [sub_zero,zero_sub,div_neg,neg_neg])) heq.le
  | false =>
    have hR : ∀ p ∈ (fixedParent w 2).event, F p.2.1 ∈ Icc 0 1 ∧ F p.2.2 ∈ Icc a b := by
      intro p hp
      have h := (fixedParent w 2).outer hp.2
      change p.2.1 ∈ Icc 0 1 ∧ p.2.2 ∈ Icc (y-3*s) (y+3*s) at h
      exact ⟨hunit _,⟨hF h.2.1,hF h.2.2⟩⟩
    let P := unaryFittedParent false hs (by norm_num : 0 ≤ (8:ℝ)) hB zero_le_one hab
      (by norm_num) hw hR hgc hgm hfd hval hderiv
    exact increaseBudget (withWeight P (fun _ v => LEANTILT2.score ψ v 1) (fun _ _ v hv => by
      change v ∈ Icc a b at hv
      change LEANTILT2.score ψ v 1 = f v
      have hn : 1-v ≠ 0 := hne v hv
      rw [score_quotient hder hψc hn, hφ1, zero_sub, neg_div]
      rfl)) heq.le

#print axioms outer_fitted_geometry
#print axioms farFittedParent
#print axioms tailFittedParent

end GW.LEANANN3
