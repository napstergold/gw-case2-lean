import GW.LEANANN3.Variation

open Set MeasureTheory
open GW.LEANG1 GW.LEANMIX GW.LEANANN2 GW.LEANK1B

namespace GW.LEANANN3

/-- The compact sampling law only observes visits in `(0,1)`. Clipping a
maximizer extends the range bound to rectangle endpoints and leaves every
observed-cell score unchanged, for both the sample and population. -/
theorem clip_maximizer {n : ℕ} {row : Sample n} {F : ℝ → ℝ} (hF : F ∈ fits row) :
    let G := fun x => max 0 (min 1 (F x))
    G ∈ fits row ∧ (∀ x, G x ∈ Icc 0 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, G x = F x) ∧
      ∀ (S : ℝ → ℝ → ℝ) (o : Observation), weakScore S G (reduce o) = weakScore S F (reduce o) := by
  let G (x : ℝ) := max 0 (min 1 (F x))
  have hGm : Monotone G := fun _ _ huv => max_le_max_left 0 (min_le_min_left 1 (hF.1.1 huv))
  have hGb (x : ℝ) : G x ∈ Icc 0 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hsame (x : ℝ) (hx : x ∈ Ioo 0 1) : G x = F x := by
    change max 0 (min 1 (F x)) = F x
    rw [min_eq_right (hF.1.2 x hx).2, max_eq_right (hF.1.2 x hx).1]
  have hmid (v : Schedule 1) : occupied v (1 : Fin 3) = .inr (.inl (v.val 0,v.val 1)) :=
    occupied_middle v (0 : Fin 1)
  have hlast (v : Schedule 1) : occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) := occupied_last v
  have hcell (o : Observation) :
      cellMass G (reduce o) = cellMass F (reduce o) := by
    rcases o with ⟨v,i⟩
    have h₀ := hsame (v.val 0) (v.property.2 0)
    have h₁ := hsame (v.val 1) (v.property.2 1)
    fin_cases i <;> simp [reduce, hmid, hlast, cellMass, h₀,h₁]
  have hs (S : ℝ → ℝ → ℝ) (o : Observation) : weakScore S G (reduce o) = weakScore S F (reduce o) := by
    rcases o with ⟨v,i⟩
    have h₀ := hsame (v.val 0) (v.property.2 0)
    have h₁ := hsame (v.val 1) (v.property.2 1)
    fin_cases i <;> simp [reduce, hmid, hlast, weakScore, h₀,h₁]
  have hfit := hF
  rw [fits_occupied] at hfit ⊢
  refine ⟨⟨⟨hGm, fun x _ => hGb x⟩, ?_⟩, hGb, hsame, hs⟩
  intro H hH
  have heq : reducedLikelihood (reduce ∘ row) G = reducedLikelihood (reduce ∘ row) F := by
    unfold reducedLikelihood
    exact Finset.prod_congr rfl fun j _ => hcell (row j)
  rw [heq]
  exact hfit.2 H hH

private theorem fitted_interval {F : ℝ → ℝ} (hF : Monotone F) {a b t : ℝ}
    (ht : t ∈ Icc a b) : F t ∈ Icc (F a) (F b) := ⟨hF ht.1, hF ht.2⟩

/-- The only middle parent that can contain a fitted plateau uses the
integral divided difference. The box is the actual image of its two cuts. -/
noncomputable def fixedNearFittedParent {y s D Δ K : ℝ} {F ψ ψ₁ ψ₂ : ℝ → ℝ}
    (w : AnnularWindow y s D) (hF : Monotone F) (hΔ : Δ ≤ s) (hK : 0 ≤ K)
    (hleft : |F (y-8*s)-(y-8*s)| ≤ Δ) (hright : |F (y+8*s)-(y+8*s)| ≤ Δ)
    (hψ : ∀ u, HasDerivAt ψ (ψ₁ u) u) (hψ₁ : ∀ u, HasDerivAt ψ₁ (ψ₂ u) u)
    (hc₂ : Continuous ψ₂) (h₀ : ∀ u, |ψ u| ≤ K/s) (h₁ : ∀ u, |ψ₁ u| ≤ K/(s*s))
    (h₂ : ∀ u, |ψ₂ u| ≤ K/(s*s^2)) :
    LEANANN.FittedParent (fixedParent w 0) F F (361*K/s) := by
  have hab : F (y-8*s) ≤ F (y+8*s) := hF (by linarith [w.scale_pos])
  have hw : F (y+8*s)-F (y-8*s) ≤ 18*s := by
    linarith [(abs_le.mp hleft).1,(abs_le.mp hright).2]
  have hr : ∀ p ∈ (fixedParent w 0).event,
      F p.2.1 ∈ Icc (F (y-8*s)) (F (y+8*s)) ∧ F p.2.2 ∈ Icc (F (y-8*s)) (F (y+8*s)) := by
    intro p hp
    have h := (fixedParent w 0).outer hp.2
    change p.2.1 ∈ Icc (y-8*s) (y+8*s) ∧ p.2.2 ∈ Icc (y-8*s) (y+8*s) at h
    exact ⟨fitted_interval hF h.1, fitted_interval hF h.2⟩
  have hn := nearFittedParent w.scale_pos (by norm_num : 0 ≤ (18 : ℝ)) hK hab hab hw hw hr
    hψ hψ₁ hc₂ h₀ h₁ h₂
  exact increaseBudget hn (by norm_num)

/-- A buffer-split band has local fitted width at most `8*s`, remote
width at most `8*(d/4)`, and separation at least `d/4` throughout its
fitted product. The bump is zero on the entire remote fitted interval. -/
theorem band_fitted_geometry {F φ : ℝ → ℝ} {y s d d' Δ ε : ℝ} (right : Bool)
    (hs : 0 < s) (hd : 8*s ≤ d) (hcut : d' ≤ 2*d)
    (hΔ : Δ ≤ s/2) (hε : ε ≤ d/8)
    (hLl : |F (y-3*s)-(y-3*s)| ≤ Δ) (hLu : |F (y+3*s)-(y+3*s)| ≤ Δ)
    (hRl : |F (y + (if right then d else -d'))-(y + (if right then d else -d'))| ≤ ε)
    (hRu : |F (y + (if right then d' else -d))-(y + (if right then d' else -d))| ≤ ε)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0) :
    let l := F (y-3*s)
    let u := F (y+3*s)
    let a := F (y + (if right then d else -d'))
    let b := F (y + (if right then d' else -d))
    u-l ≤ 8*s ∧ b-a ≤ 8*(d/4) ∧ (if right then d/4 ≤ a-u else d/4 ≤ l-b) ∧
      ∀ v ∈ Icc a b, φ v = 0 := by
  have hl := abs_le.mp hLl
  have hu := abs_le.mp hLu
  have ha := abs_le.mp hRl
  have hb := abs_le.mp hRu
  cases right with
  | true =>
    simp only [ite_true, Bool.false_eq_true, if_false, if_true] at ha hb ⊢
    refine ⟨by linarith [hl.1,hu.2], by linarith [ha.1,hb.2], by linarith [ha.1,hu.2], ?_⟩
    intro v hv
    exact hφ v ((show 2*s < v-y by linarith [hv.1,ha.1]).trans_le (le_abs_self _))
  | false =>
    simp only [ite_true, Bool.false_eq_true, if_false, if_true] at ha hb ⊢
    refine ⟨by linarith [hl.1,hu.2], by linarith [ha.1,hb.2], by linarith [hl.1,hb.2], ?_⟩
    intro v hv
    exact hφ v ((show 2*s < -(v-y) by linarith [hv.2,hb.2]).trans_le (neg_le_abs _))

#print axioms clip_maximizer
#print axioms fixedNearFittedParent
#print axioms band_fitted_geometry


/-- Turn the fitted geometry into a certificate for either concrete tagged
band. The score agrees globally with the parent weight. -/
noncomputable def bandFittedParent {F φ ψ : ℝ → ℝ} {y s d d' D Δ ε K : ℝ}
    (w : AnnularWindow y s D) (right : Bool)
    (hd : 8*s ≤ d) (hdd : d ≤ d') (hcut : d' ≤ 2*d)
    (hd₀ : 0 ≤ d) (hdD : d ≤ D) (hd'₀ : 0 ≤ d') (hd'D : d' ≤ D)
    (hΔ : Δ ≤ s/2) (hε : ε ≤ d/8) (hF : Monotone F)
    (hLl : |F (y-3*s)-(y-3*s)| ≤ Δ) (hLu : |F (y+3*s)-(y+3*s)| ≤ Δ)
    (hRl : |F (y + (if right then d else -d'))-(y + (if right then d else -d'))| ≤ ε)
    (hRu : |F (y + (if right then d' else -d))-(y + (if right then d' else -d))| ≤ ε)
    (hφ : ∀ u, 2*s < |u-y| → φ u = 0)
    (hder : ∀ u, HasDerivAt φ (ψ u) u) (hψc : Continuous ψ)
    (hK : 0 ≤ K) (h₀ : ∀ u, |φ u| ≤ K) (h₁ : ∀ u, |ψ u| ≤ K/s) :
    LEANANN.FittedParent (bandParent w hd₀ hdD hd'₀ hd'D right) F F (972*K/d) := by
  have hlocal : F (y-3*s) ≤ F (y+3*s) := hF (by linarith [w.scale_pos])
  have hdsmall : s ≤ d/4 := by linarith [w.scale_pos]
  have g := band_fitted_geometry right w.scale_pos hd hcut hΔ hε hLl hLu hRl hRu hφ
  have heq : (1+(8:ℝ)+8+8*8)*(3*K)/(d/4) = 972*K/d := by ring
  cases right with
  | true =>
    have hsupp : ∀ p ∈ (bandParent w hd₀ hdD hd'₀ hd'D true).event,
        F p.2.1 ∈ Icc (F (y-3*s)) (F (y+3*s)) ∧ F p.2.2 ∈ Icc (F (y+d)) (F (y+d')) := by
      intro p hp
      have h := (bandParent w hd₀ hdD hd'₀ hd'D true).outer hp.2
      change p.2.1 ∈ Icc (y-3*s) (y+3*s) ∧ p.2.2 ∈ Icc (y+d) (y+d') at h
      exact ⟨fitted_interval hF h.1,fitted_interval hF h.2⟩
    exact increaseBudget (separatedFittedParent true w.scale_pos hdsmall (by norm_num) hK hlocal
      (hF (add_le_add_left hdd y)) g.1 g.2.1 hsupp g.2.2.1 hder hψc h₀ h₁ g.2.2.2) heq.le
  | false =>
    have hsupp : ∀ p ∈ (bandParent w hd₀ hdD hd'₀ hd'D false).event,
        F p.2.1 ∈ Icc (F (y-d')) (F (y-d)) ∧ F p.2.2 ∈ Icc (F (y-3*s)) (F (y+3*s)) := by
      intro p hp
      have h := (bandParent w hd₀ hdD hd'₀ hd'D false).outer hp.2
      change p.2.1 ∈ Icc (y-d') (y-d) ∧ p.2.2 ∈ Icc (y-3*s) (y+3*s) at h
      exact ⟨fitted_interval hF h.1,fitted_interval hF h.2⟩
    have he : ∀ u ∈ Icc (F (y-d')) (F (y-d)), φ u = 0 := by
      simpa only [Bool.false_eq_true, if_false, ← sub_eq_add_neg] using g.2.2.2
    exact increaseBudget (separatedFittedParent false w.scale_pos hdsmall (by norm_num) hK
      (hF (sub_le_sub_left hdd y)) hlocal g.2.1 g.1 hsupp
      (by simpa only [Bool.false_eq_true, if_false, ← sub_eq_add_neg] using g.2.2.1)
      hder hψc h₀ h₁ he) heq.le

#print axioms bandFittedParent

end GW.LEANANN3
