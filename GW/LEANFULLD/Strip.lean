import GW.LEANFULLD.Design
import GW.LEANFULLC.CombAnchorCutoff
import GW.LEANFULLC.LocalFloor

/-! Local regularity for the annular equation and the fixed and growing
window comparisons. -/

open Set
open scoped BigOperators NNReal

namespace GW.LEANFULLD

open LEANFULLC LEANUNIF
open LEANQR (symmetricRow)

theorem comb_rows_lipschitz_on_strip {D : CombDesign} (hD : D.allowed) :
    ∃ A, LipschitzOnWith A (combRows D) (diagonalStrip (7/100)) := by
  have hconditions := hD
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hsmooth,hsupport,hb,_,_⟩ := hconditions
  have hcompact : HasCompactSupport D.bump :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hsupport.trans Ioo_subset_Icc_self)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcompact hsmooth
    (by exact_mod_cast (le_top : (1 : ENat) ≤ ⊤))
  let G (p : ℝ × ℝ) := D.kappa * ∑ i : Fin 3, D.bumpAt i p.1 * D.bumpAt i p.2
  let A : ℝ≥0 := ⟨6*D.kappa*(L : ℝ),by have := comb_kappa_pos hD; positivity⟩
  have hG (p : ℝ × ℝ) (hp : p ∈ diagonalStrip (7/100)) : combRows D p = G p := by
    have hs : sortVisits p ∈ orderedStrip 0 1 (7/100) :=
      ⟨sortVisits_mem hp.1, by
        change (sortVisits p).2-(sortVisits p).1 ≤ (7/100:ℝ)
        rw [sortVisits_gap]
        exact hp.2⟩
    change D.density (sortVisits p) = G p
    rw [comb_density_eq_core_on_strip hD hs]
    rcases le_total p.1 p.2 with h | h
    · simp only [G, sortVisits, min_eq_left h, max_eq_right h]
    · simp only [G, sortVisits, min_eq_right h, max_eq_left h, mul_comm]
  refine ⟨A,LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_⟩
  rw [hG p hp,hG q hq]
  have hd₁ : |p.1-q.1| ≤ dist p q := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have hd₂ : |p.2-q.2| ≤ dist p q := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_right _ _
  have hshift (i : Fin 3) (x y : ℝ) : |D.bumpAt i x-D.bumpAt i y| ≤ (L : ℝ)*|x-y| := by
    have h := hL.dist_le_mul (x-coreStart i) (y-coreStart i)
    simpa only [Real.dist_eq, CombDesign.bumpAt, sub_sub_sub_cancel_right] using h
  have hprod (i : Fin 3) :
      |D.bumpAt i p.1*D.bumpAt i p.2-D.bumpAt i q.1*D.bumpAt i q.2| ≤
        2*(L : ℝ)*dist p q := by
    let a := D.bumpAt i p.1
    let b := D.bumpAt i p.2
    let c := D.bumpAt i q.1
    let d := D.bumpAt i q.2
    change |a*b-c*d| ≤ _
    have habs : |b| ≤ 1 ∧ |c| ≤ 1 := by
      exact ⟨(abs_of_nonneg (hb _).1).trans_le (hb _).2,
        (abs_of_nonneg (hb _).1).trans_le (hb _).2⟩
    rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul_of_nonneg_left hd₁ L.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left hd₂ L.coe_nonneg
    have hfirst := mul_le_mul ((hshift i p.1 q.1).trans h₁) habs.1 (abs_nonneg _) (by positivity)
    have hsecond := mul_le_mul habs.2 ((hshift i p.2 q.2).trans h₂) (abs_nonneg _) zero_le_one
    change |a-c| * |b| ≤ _ at hfirst
    change |c| * |b-d| ≤ _ at hsecond
    linarith only [hfirst,hsecond]
  have hdist : dist (G p) (G q) ≤ (A : ℝ)*dist p q := by
    rw [Real.dist_eq, show G p-G q = D.kappa *
        ∑ i : Fin 3, (D.bumpAt i p.1*D.bumpAt i p.2-D.bumpAt i q.1*D.bumpAt i q.2) by
      simp only [G, Finset.sum_sub_distrib, mul_sub],
      abs_mul, abs_of_pos (comb_kappa_pos hD)]
    have hsum : |∑ i : Fin 3, (D.bumpAt i p.1*D.bumpAt i p.2-D.bumpAt i q.1*D.bumpAt i q.2)| ≤
        6*(L : ℝ)*dist p q := by
      calc
        _ ≤ ∑ i : Fin 3, |D.bumpAt i p.1*D.bumpAt i p.2-D.bumpAt i q.1*D.bumpAt i q.2| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, 2*(L : ℝ)*dist p q := Finset.sum_le_sum fun i _ => hprod i
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    exact (mul_le_mul_of_nonneg_left hsum (comb_kappa_pos hD).le).trans_eq (by
      change D.kappa * (6*(L : ℝ)*dist p q) = (6*D.kappa*(L : ℝ))*dist p q
      ring)
  exact hdist

theorem comb_flat_visit_floor {D : CombDesign} (hD : D.allowed) :
    ∀ x ∈ combAnchorFlatCore, D.kappa / 20 ≤ visitWeight (combRows D) x := by
  obtain ⟨K,_,hK⟩ := comb_density_bounds hD
  have h := visitWeight_floor_of_positive_square (comb_rows_measurable hD)
    (comb_rows_symmetric D) (K := K) (c := D.kappa)
    (l := 325/1000) (u := 375/1000)
    (fun p _ => hK (min p.1 p.2,max p.1 p.2))
    (by norm_num) (by norm_num) (by norm_num)
    (fun p hp => (comb_anchor_flat_row hD hp.2 hp.1).ge)
  convert h using 1
  norm_num
  ring

#print axioms comb_rows_lipschitz_on_strip
#print axioms comb_flat_visit_floor

end GW.LEANFULLD
