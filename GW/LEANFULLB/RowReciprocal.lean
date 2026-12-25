import GW.LEANFULLB.TailReciprocal
import GW.LEANFULLB.FarReciprocal
import GW.LEANFULLB.PartnerIntegral

/-! Sum the reciprocal replacement costs on one fixed sample. -/

open MeasureTheory Set

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open LEANFULLA (taggedCell legalCells)
open private countingSample from GW.LEANANN.Localized

private noncomputable def windowVisits (W : Set ℝ) (c : Cell) : ℝ :=
  W.indicator (fun _ => 1) (taggedCell c).2.1 + W.indicator (fun _ => 1) (taggedCell c).2.2

private noncomputable def windowPartnerWeight (W : Set ℝ) (F : ℝ → ℝ)
    (anchor partner : ℝ × ℝ → ℝ) (p : TaggedVisit) : ℝ :=
  ({(1 : Fin 3)} ×ˢ (anchor ⁻¹' W ∩ partner ⁻¹' Ioc 0 1)).indicator
    (fun p => |F (partner p.2) - partner p.2|) p

private theorem reciprocal_cost_le_window_envelope {a h b E d l r : ℝ} {F : ℝ → ℝ}
    (hh : 0 ≤ h) (hE : 0 ≤ E) (hd : 0 < d) (hsmall : 4*E ≤ d) (hcut : 4*E ≤ b)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) (hF : Monotone F)
    (hfit : ∀ t ∈ Icc l r, |F t-t| ≤ E)
    (hwindow : Ioc (a-2*h) (a+2*h) ⊆ Icc (l+2*d) (r-2*d))
    (hoff : ∀ t ∉ Ioc (a-2*h) (a+2*h), windowBump a h (F t) = 0)
    {c : Cell} (hc : c ∈ legalCells) :
    let W := Ioc (a-2*h) (a+2*h)
    let u := taggedCell c
    retainedReciprocalError a h b F c ≤
      (2*h*E)*(retainedCellWeight a h b 1 c)^2 + (h/2)/(d/2)^2 *
        (E*windowVisits W c + windowPartnerWeight W F Prod.fst Prod.snd u +
          windowPartnerWeight W F Prod.snd Prod.fst u) := by
  classical
  let W := Ioc (a-2*h) (a+2*h)
  let coeff := (h/2)/(d/2)^2
  let localCost := (2*h*E)*(retainedCellWeight a h b 1 c)^2
  let remote := E*windowVisits W c + windowPartnerWeight W F Prod.fst Prod.snd (taggedCell c) +
    windowPartnerWeight W F Prod.snd Prod.fst (taggedCell c)
  change retainedReciprocalError a h b F c ≤ localCost + coeff*remote
  have hcoeff : 0 ≤ coeff := by dsimp [coeff]; positivity
  have hlocal : 0 ≤ localCost := by dsimp [localCost]; positivity
  have hind (t : ℝ) : 0 ≤ W.indicator (fun _ => (1 : ℝ)) t := indicator_nonneg (fun _ _ => by positivity) _
  have hremote : 0 ≤ remote := by
    dsimp only [remote, windowVisits, windowPartnerWeight]
    exact add_nonneg (add_nonneg (mul_nonneg hE (add_nonneg (hind _) (hind _)))
      (indicator_nonneg (fun _ _ => abs_nonneg _) _)) (indicator_nonneg (fun _ _ => abs_nonneg _) _)
  have hsub (t : ℝ) (ht : t ∈ W) : t ∈ Icc l r := by
    have h := hwindow ht
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hbuffer (t : ℝ) (ht : t ∈ W) : t ∈ Icc (l+d) (r-d) := by
    have h := hwindow ht
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have htail_window (t : ℝ) (ht : t ∈ W) : t ∈ Icc (2*(d/2)) (1-2*(d/2)) := by
    have h := hwindow ht
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have htail (t : ℝ) := tail_reciprocal_cost (a := a) (h := h) (b := b) hh (half_pos hd)
    (show E ≤ d/2 by linarith) htail_window (fun x hx => hfit x (hsub x hx)) hoff t
  have htail_le (t : ℝ) : W.indicator (fun _ => (h/2)*E/(d/2)^2) t ≤
      coeff*(E*(W.indicator (fun _ => 1) t + W.indicator (fun _ => 1) t)) := by
    by_cases ht : t ∈ W
    · simp only [indicator_of_mem ht]
      calc
        _ = coeff*E := by dsimp [coeff]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hcoeff
    · simp [indicator_of_not_mem ht]
  have hpartner (upper : Bool) {p : ℝ × ℝ} (hp : p ∈ orderedTriangle 0 1)
      (ht : (if upper then p.1 else p.2) ∈ W) :
      E + |F (if upper then p.2 else p.1) - (if upper then p.2 else p.1)| ≤
        E*windowVisits W (.inr (.inl p)) +
          windowPartnerWeight W F Prod.fst Prod.snd (1,p) +
          windowPartnerWeight W F Prod.snd Prod.fst (1,p) := by
    have h₀ : p.1 ∈ Ioc (0 : ℝ) 1 := ⟨hp.1.1, hp.1.2.le⟩
    have h₁ : p.2 ∈ Ioc (0 : ℝ) 1 := ⟨hp.2.1.1, hp.2.1.2.le⟩
    cases upper
    · change p.2 ∈ W at ht
      have hz : (1, p) ∈ ({(1 : Fin 3)} ×ˢ (Prod.snd ⁻¹' W ∩ Prod.fst ⁻¹' Ioc 0 1)) :=
        ⟨mem_singleton _, ht, h₀⟩
      simp only [Bool.false_eq_true, if_false, windowVisits, taggedCell, Sum.elim_inr, Sum.elim_inl,
        windowPartnerWeight, indicator_of_mem ht, indicator_of_mem hz]
      have H := mul_nonneg hE (hind p.1)
      linarith only [H, indicator_nonneg (fun _ _ => abs_nonneg _) (1,p) (s :=
        {(1 : Fin 3)} ×ˢ (Prod.fst ⁻¹' W ∩ Prod.snd ⁻¹' Ioc 0 1)) (f := fun p : TaggedVisit => |F p.2.2-p.2.2|)]
    · change p.1 ∈ W at ht
      have hz : (1, p) ∈ ({(1 : Fin 3)} ×ˢ (Prod.fst ⁻¹' W ∩ Prod.snd ⁻¹' Ioc 0 1)) :=
        ⟨mem_singleton _, ht, h₁⟩
      simp only [if_true, windowVisits, taggedCell, Sum.elim_inr, Sum.elim_inl,
        windowPartnerWeight, indicator_of_mem ht, indicator_of_mem hz]
      have H := mul_nonneg hE (hind p.2)
      linarith only [H, indicator_nonneg (fun _ _ => abs_nonneg _) (1,p) (s :=
        {(1 : Fin 3)} ×ˢ (Prod.snd ⁻¹' W ∩ Prod.fst ⁻¹' Ioc 0 1)) (f := fun p : TaggedVisit => |F p.2.1-p.2.1|)]
  rcases c with t | p | t
  · refine (htail t).1.trans ((htail_le t).trans ?_)
    have hrem : remote = E*(W.indicator (fun _ => 1) t + W.indicator (fun _ => 1) t) := by
      simp [remote, windowVisits, windowPartnerWeight, taggedCell, Set.indicator]
    rw [hrem]
    exact le_add_of_nonneg_left hlocal
  · have hp : p ∈ orderedTriangle 0 1 := hc
    by_cases htouch : p.1 ∈ W ∨ p.2 ∈ W
    · by_cases h₀ : p.1 ∈ Icc l r
      · by_cases h₁ : p.2 ∈ Icc l r
        · exact (local_middle_reciprocal_cost hh hcut hoff hp (hfit _ h₀) (hfit _ h₁)).trans
            (le_add_of_nonneg_right (mul_nonneg hcoeff hremote))
        · have ht : p.1 ∈ W := htouch.resolve_right fun ht => h₁ (hsub _ ht)
          have H := distant_middle_reciprocal_cost (b := b) hh hd hsmall hF hfit hbuffer hp ht h₁
            (Or.inl ⟨rfl, rfl⟩) hlr
          have Heq : (h/2)*(E+|F p.2-p.2|)/(d/2)^2 = coeff*(E+|F p.2-p.2|) := by
            dsimp [coeff]; ring
          exact (H.trans_eq Heq).trans ((mul_le_mul_of_nonneg_left (hpartner true hp ht) hcoeff).trans
            (le_add_of_nonneg_left hlocal))
      · have ht : p.2 ∈ W := htouch.resolve_left fun ht => h₀ (hsub _ ht)
        have H := distant_middle_reciprocal_cost (b := b) hh hd hsmall hF hfit hbuffer hp ht h₀
          (Or.inr ⟨rfl, rfl⟩) hlr
        have Heq : (h/2)*(E+|F p.1-p.1|)/(d/2)^2 = coeff*(E+|F p.1-p.1|) := by
          dsimp [coeff]; ring
        exact (H.trans_eq Heq).trans ((mul_le_mul_of_nonneg_left (hpartner false hp ht) hcoeff).trans
          (le_add_of_nonneg_left hlocal))
    · have hzero : retainedReciprocalError a h b F (.inr (.inl p)) = 0 := by
        unfold retainedReciprocalError
        split
        · rfl
        · simp [cellSlope, fittedWindowDirection, hoff _ (fun ht => htouch (Or.inl ht)),
            hoff _ (fun ht => htouch (Or.inr ht))]
      rw [hzero]
      exact add_nonneg hlocal (mul_nonneg hcoeff hremote)
  · refine (htail t).2.trans ((htail_le t).trans ?_)
    have hrem : remote = E*(W.indicator (fun _ => 1) t + W.indicator (fun _ => 1) t) := by
      simp [remote, windowVisits, windowPartnerWeight, taggedCell, Set.indicator]
    rw [hrem]
    exact le_add_of_nonneg_left hlocal

/-- The total reciprocal error is controlled by the squared reciprocal
envelope, the number of visits in the window, and two partner integrals. -/
theorem row_reciprocal_cost {a h b E d l r : ℝ} {F : ℝ → ℝ} {n : ℕ} {row : Rows Cell n}
    (hh : 0 ≤ h) (hE : 0 ≤ E) (hd : 0 < d) (hsmall : 4*E ≤ d) (hcut : 4*E ≤ b)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) (hF : Monotone F)
    (hfit : ∀ t ∈ Icc l r, |F t-t| ≤ E)
    (hwindow : Ioc (a-2*h) (a+2*h) ⊆ Icc (l+2*d) (r-2*d))
    (hoff : ∀ t ∉ Ioc (a-2*h) (a+2*h), windowBump a h (F t) = 0)
    (hrow : ∀ i, row i ∈ legalCells) :
    let W := Ioc (a-2*h) (a+2*h)
    let z := taggedCell ∘ row
    let V := ∑ i, (W.indicator (fun _ => (1 : ℝ)) (z i).2.1 + W.indicator (fun _ => 1) (z i).2.2)
    let P (anchor partner : ℝ × ℝ → ℝ) := ∫ v in Ioc (0 : ℝ) 1, |F v-v|
      ∂windowPartnerMeasure (countingSample z) anchor partner (a-2*h) (a+2*h)
    (∑ i, retainedReciprocalError a h b F (row i)) ≤
      (2*h*E)*(∑ i, (retainedCellWeight a h b 1 (row i))^2) +
        (h/2)/(d/2)^2*(E*V + P Prod.fst Prod.snd + P Prod.snd Prod.fst) := by
  dsimp only
  have hm : Measurable (fun v => |F v-v|) := (hF.measurable.sub measurable_id).abs
  rw [empirical_window_partner_integral _ measurable_fst measurable_snd _ _ hm,
    empirical_window_partner_integral _ measurable_snd measurable_fst _ _ hm]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    reciprocal_cost_le_window_envelope hh hE hd hsmall hcut hl hr hlr hF hfit hwindow hoff (hrow i))
  simp only [windowVisits, windowPartnerWeight, Function.comp_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum ⊢
  exact hsum

#print axioms row_reciprocal_cost

end GW.LEANFULLB
