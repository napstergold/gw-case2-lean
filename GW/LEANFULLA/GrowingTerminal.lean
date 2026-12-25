import GW.LEANFULLA.RetainedWeighted
import GW.LEANFULLA.ExteriorGrowingShort
import GW.LEANTERM.Growing

/-! The likelihood direction's terminal penalty under the occupied-cell law. -/

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANJ4C LEANTERM LEANPEEL2
open LEANFBALL (movingOracle)
open private rowGap_middle from GW.LEANTERM.Terminal
open private boundaryMark_mem from GW.LEANPEEL2.Buckets

private theorem inverse_gap_sq_le {G g C : ℝ} (hG : 0 < G) (hg : g ≠ 0)
    (h : |g| ≤ C*G) : (G^2)⁻¹ ≤ C^2*(1/g)^2 := by
  rw [one_div, inv_pow, ← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hG) (sq_pos_of_ne_zero hg)).mpr
  rw [one_mul, ← mul_pow, ← sq_abs g]
  exact pow_le_pow_left₀ (abs_nonneg g) h 2

/-- On a retained middle mark the envelope gap is proportional to the
partner distance. The oracle gap is within a factor of three halves of it
before the fixed fitting-radius factor. -/
private theorem mixed_middle_envelope_le {y b D q t v z : ℝ} {o : LEANG1.Observation}
    (hb : 0 < b) (hD : 0 < D) (ht : t ∈ Ioo (y-b) (y+b))
    (hv : v ∉ Ioo (y-b) (y+b)) (htag : o.2 = 1)
    (hp : visitPair o.1 = (t,v) ∨ visitPair o.1 = (v,t))
    (hz : |z-y| ≤ b/2) :
    rowEnvelope y b D q o t ≤ (3/D)^2*(1/(z-v))^2 := by
  have hd : b ≤ |v-y| := le_of_not_gt fun hh =>
    let h := abs_lt.mp hh
    hv ⟨by linarith [h.1], by linarith [h.2]⟩
  have hdz : z ≠ v := by
    intro he
    rw [he] at hz
    linarith
  have hgap : |z-v| ≤ (3/D)*(D/2*|v-y|) := by
    calc
      _ ≤ |z-y|+|v-y| := by
        calc
          _ = |(z-y)+(y-v)| := by congr 1; ring
          _ ≤ _ := by simpa only [abs_sub_comm y v] using abs_add_le (z-y) (y-v)
      _ ≤ 3/2*|v-y| := by linarith
      _ = _ := by field_simp; ring
  unfold rowEnvelope
  rw [rowGap_middle q ht hv htag hp]
  have hdpos : 0 < |v-y| := hb.trans_le hd
  exact inverse_gap_sq_le (by positivity) (sub_ne_zero.mpr hdz) hgap

set_option maxHeartbeats 1000000 in
/-- On each occupied cell the inverse-square envelope with midpoint
damping is bounded by a fixed multiple of the weighted squared oracle.
This bound uses the observed cell, even when a tail is represented with
a fictitious second visit. -/
theorem mixed_growing_terminal_retained_row {y b D q x r : ℝ} {W : Set ℝ}
    (hb : 0 < b) (hD : 0 < D) (hq : 0 < q)
    (hW : W ⊆ Ioo (y-b) (y+b)) {w : ℝ → ℝ}
    (hw : ∀ t ∈ W, |w t-y| ≤ b/2 ∧ w t ∈ Ioo (0:ℝ) 1)
    (o : LEANG1.Observation) (F : ℝ → ℝ) :
    let c := reduce o
    let C := max ((1/q)^2) ((3/D)^2)
    ((boundaryMark F W (Ioo (y-b) (y+b)) c).map fun (t,_) =>
      r^2*rowEnvelope y b D q o t*Real.exp (-(t-x)/(2*r))).getD 0 ≤
        C*(r^2*((mixedMovingOracle y b W w c)^2*
          Real.exp (-(mixedRetainedCoordinate y b W c-x)/(2*r)))) := by
  classical
  dsimp only
  let C := max ((1/q)^2) ((3/D)^2)
  have tail {t g : ℝ} {o : LEANG1.Observation} (ho : o.2 ≠ 1)
      (hg : g ≠ 0) (hg₁ : |g| ≤ 1) :
      rowEnvelope y b D q o t ≤ C*(1/g)^2 := by
    have h := inverse_gap_sq_le (C := 1/q) hq hg ?_
    · simpa only [rowEnvelope, rowGap, if_neg ho] using h.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg (1/g)))
    · rwa [one_div, inv_mul_cancel₀ hq.ne']
  have charge {t S : ℝ} (h : rowEnvelope y b D q o t ≤ C*S^2) :
      r^2*rowEnvelope y b D q o t*Real.exp (-(t-x)/(2*r)) ≤
        C*(r^2*(S^2*Real.exp (-(t-x)/(2*r)))) := by
    calc
      _ ≤ r^2*(C*S^2)*Real.exp (-(t-x)/(2*r)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _))
          (Real.exp_pos _).le
      _ = _ := by ring
  obtain ⟨v,i⟩ := o
  let a := v.val 0
  let c := v.val 1
  have hac : a < c := v.property.1 (by decide : (0 : Fin 2) < 1)
  have hpair : visitPair v = (a,c) := rfl
  fin_cases i
  · have hcell : reduce (v,(0:Fin 3)) = .inl a := occupied_zero v
    erw [hcell]
    by_cases ha : a ∈ W
    · simp only [boundaryMark, ha, if_true, Option.map_some, Option.getD_some,
        mixedMovingOracle, Sum.elim_inl, indicator_of_mem ha, mixedRetainedCoordinate, id_eq]
      exact charge (tail (show (0:Fin 3) ≠ 1 by decide)
        (hw a ha).2.1.ne' (by rw [abs_of_pos (hw a ha).2.1]; exact (hw a ha).2.2.le))
    · simp [boundaryMark, mixedMovingOracle, ha]
  · have hcell : reduce (v,(1:Fin 3)) = .inr (.inl (a,c)) := occupied_middle v 0
    erw [hcell]
    have hup : (a ∈ W ∧ c ∉ Ioo (y-b) (y+b)) ↔ a ∈ W ∧ y+b ≤ c := by
      apply and_congr_right
      intro ha
      simp [show y-b < c from (hW ha).1.trans hac]
    have hlo : (c ∈ W ∧ a ∉ Ioo (y-b) (y+b)) ↔ c ∈ W ∧ a ≤ y-b := by
      apply and_congr_right
      intro hc
      simp [show a < y+b from hac.trans (hW hc).2]
    simp only [boundaryMark, mixedMovingOracle, mixedRetainedCoordinate, Sum.elim_inr,
      Sum.elim_inl, movingOracle, Prod.fst, Prod.snd, hup, hlo,
      show (1:Fin 3) ≠ 0 by decide, if_false, if_true]
    split_ifs with hu hl
    · have h := mixed_middle_envelope_le (q := q) (o := (v,1)) hb hD (hW hu.1)
        (fun hm => (not_lt_of_ge hu.2) hm.2) rfl (Or.inl hpair) (hw a hu.1).1
      exact charge (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    · have h := mixed_middle_envelope_le (q := q) (o := (v,1)) hb hD (hW hl.1)
        (fun hm => (not_lt_of_ge hl.2) hm.1) rfl (Or.inr hpair) (hw c hl.1).1
      exact charge (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    · simp
  · have hcell : reduce (v,(2:Fin 3)) = .inr (.inr c) := occupied_last v
    erw [hcell]
    by_cases hc : c ∈ W
    · simp only [boundaryMark, hc, if_true, Option.map_some, Option.getD_some,
        mixedMovingOracle, Sum.elim_inr, indicator_of_mem hc, mixedRetainedCoordinate, id_eq]
      have hwc := (hw c hc).2
      exact charge (tail (show (2:Fin 3) ≠ 1 by decide) (sub_ne_zero.mpr hwc.2.ne)
        (by rw [abs_of_neg (sub_neg.mpr hwc.2)]; linarith [hwc.1]))
    · simp [boundaryMark, mixedMovingOracle, hc]

#print axioms mixed_growing_terminal_retained_row

end GW.LEANFULLA
