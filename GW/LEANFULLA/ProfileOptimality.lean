import GW.LEANFULLA.ProfileAnchor
import GW.LEANFULLA.ReflectionInterpolation

/-! Directional optimality on the finite row with an added pin. -/

open Filter Set
open scoped BigOperators Topology

noncomputable section

namespace GW.LEANFULLA

open LEANG1 (reduce)
open LEANMIX (ValidCDF cellMass reducedLikelihood)
open LEANFULLB (cellEndpoints)
open LEANH4 (cellDerivative reflectFit reflectSample)
open LeanHalv (direction psi psi_nonneg monotone_level_update)
open private endpoints_quantileCell occupied_quantileCell from GW.LEANFULLB.MixedFibre
open private cellMass_eq_of_agree from GW.LEANFULLB.Interpolation
open private density_affine from GW.LEANH4.Direction
open private valid_reflect reflect_involutive from GW.LEANH4.Reflection

/-- Maximization with a pin over the monotone extensions of a finite row. -/
def PinnedRowFit {n : ℕ} (row : LEANG1.Sample n) (pin : ℝ) (F : ℝ → ℝ) : Prop :=
  ValidCDF F ∧ F pin = pin ∧
    ∀ G, ValidCDF G → G pin = pin →
      reducedLikelihood (reduce ∘ row) G ≤ reducedLikelihood (reduce ∘ row) F

/-- A legal finite row and its pin can be copied into a right-continuous CDF. -/
theorem pinnedRowFit_of_cdf {n : ℕ} {row : LEANG1.Sample n} {F : ℝ → ℝ} {pin : ℝ}
    (hp : pin ∈ Ioo 0 1) (hF : IsCDF F) (hpin : F pin = pin)
    (hmax : ∀ G, IsCDF G → G pin = pin →
      reducedLikelihood (reduce ∘ row) G ≤ reducedLikelihood (reduce ∘ row) F) :
    PinnedRowFit row pin F := by
  classical
  refine ⟨isCDF_valid hF,hpin,?_⟩
  intro G hG hGp
  let S := insert pin (Finset.univ.biUnion fun i : Fin n => cellEndpoints (reduce (row i)))
  have hS : (S : Set ℝ) ⊆ Ioo 0 1 := by
    intro x hx
    rcases Finset.mem_insert.mp (show x ∈ S from hx) with rfl | hx
    · exact hp
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
      exact endpoints_quantileCell (c := reduce (row i)) (occupied_quantileCell (row i).1 (row i).2) hi
  obtain ⟨Q,hQ,hgrid,_⟩ := exists_cdf_below_on_grid hG S hS
    (L := fun _ => 0) monotone_const (fun _ => continuousWithinAt_const)
    tendsto_const_nhds (fun _ => zero_le_one) (fun x hx => (hG.2 x hx).1)
  have hlik : reducedLikelihood (reduce ∘ row) Q = reducedLikelihood (reduce ∘ row) G := by
    apply Finset.prod_congr rfl
    intro i _
    apply cellMass_eq_of_agree
    intro x hx
    exact hgrid (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩))
  rw [← hlik]
  apply hmax Q hQ
  exact (hgrid (show pin ∈ S from Finset.mem_insert_self _ _)).trans hGp

/-- The fitted masses are positive because the identity is a feasible competitor. -/
theorem PinnedRowFit.mass_pos {n : ℕ} {row : LEANG1.Sample n} {F : ℝ → ℝ} {pin : ℝ}
    (hF : PinnedRowFit row pin F) (i : Fin n) : 0 < cellMass F (reduce (row i)) := by
  classical
  have hpos : 0 < reducedLikelihood (reduce ∘ row) id := by
    apply Finset.prod_pos
    intro j _
    change 0 < cellMass id (LEANMIX.occupied (row j).1 (row j).2)
    rw [← density_occupied]
    exact density_id_pos _
  have hprod := hpos.trans_le (hF.2.2 id LEANMIX.validCDF_id rfl)
  by_cases hn : 0 < cellMass F (reduce (row i))
  · exact hn
  exfalso
  have hz : cellMass F (reduce (row i)) = 0 :=
    le_antisymm (le_of_not_gt hn) (LEANMIX.cellMass_nonneg hF.1 (row i).1 (row i).2)
  exact hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz)

/-- Reflection changes the location and level of the pin together. -/
theorem PinnedRowFit.reflect {n : ℕ} {row : LEANG1.Sample n} {F : ℝ → ℝ} {pin : ℝ}
    (hF : PinnedRowFit row pin F) : PinnedRowFit (reflectSample row) (1-pin) (reflectFit F) := by
  have hcoord : 1-(1-pin) = pin := by ring
  refine ⟨valid_reflect hF.1,by simp [reflectFit,hcoord,hF.2.1],?_⟩
  intro G hG hg
  have hGr : reflectFit G pin = pin := by
    unfold reflectFit
    rw [hg,hcoord]
  have h := hF.2.2 (reflectFit G) (valid_reflect hG) hGr
  simpa only [reflect_involutive] using
    (LEANH4.reflect_likelihood row (reflectFit G)).trans_le
      (h.trans_eq (LEANH4.reflect_likelihood row F).symm)

/-- The exact log score is nonpositive along any feasible pin-preserving
raising direction. Positivity of every fitted mass permits differentiation
of the ordinary likelihood product directly. -/
theorem PinnedRowFit.damped_direction_nonpos
    {n : ℕ} {row : LEANG1.Sample n} {F : ℝ → ℝ} {pin : ℝ}
    (hF : PinnedRowFit row pin F) {l x ρ η : ℝ} (hρ : 0 < ρ)
    (hone : psi x ρ η 1 = 0) (hpin : direction F l x ρ η pin = 0) :
    ∑ i, cellDerivative (direction F l x ρ η) (reduce (row i)) / cellMass F (reduce (row i)) ≤ 0 := by
  let V := direction F l x ρ η
  let A (i : Fin n) := cellDerivative V (reduce (row i)) / cellMass F (reduce (row i))
  let p (θ : ℝ) : ℝ := ∏ i, (1 + θ * A i)
  have hvalid (θ : ℝ) (hθ : θ ∈ Icc 0 ρ) : ValidCDF (fun t => F t + θ * V t) := by
    have hmono := monotone_level_update (x := x) (η := η) hρ hθ.1 hθ.2
    constructor
    · intro a b hab
      by_cases ha : l ≤ a
      · simpa only [V,direction,if_pos ha,if_pos (ha.trans hab)] using hmono (hF.1.1 hab)
      · have hb : 0 ≤ V b := by
          unfold V direction
          split_ifs
          · exact psi_nonneg ..
          · exact le_rfl
        simp only [V,direction,if_neg ha,mul_zero,add_zero]
        exact (hF.1.1 hab).trans (le_add_of_nonneg_right (mul_nonneg hθ.1 hb))
    · intro t ht
      obtain ⟨hl,hu⟩ := hF.1.2 t ht
      by_cases hb : l ≤ t
      · simp only [V,direction,if_pos hb,mem_Icc]
        exact ⟨hl.trans (le_add_of_nonneg_right (mul_nonneg hθ.1 (psi_nonneg ..))),
          by simpa only [hone,mul_zero,add_zero] using hmono hu⟩
      · simpa only [V,direction,if_neg hb,mul_zero,add_zero] using hF.1.2 t ht
  have hp : ∀ θ ∈ Icc 0 ρ, p θ ≤ p 0 := by
    intro θ hθ
    have hlike := hF.2.2 _ (hvalid θ hθ) (by simp [V,hpin,hF.2.1])
    have heq (i : Fin n) : cellMass (fun t => F t + θ * V t) (reduce (row i)) =
        cellMass F (reduce (row i)) * (1 + θ * A i) := by
      change LEANH1.density (fun t => F t + θ * V t) (row i) = _
      rw [density_affine]
      change cellMass F (reduce (row i)) + θ * cellDerivative V (reduce (row i)) = _
      dsimp only [A]
      field_simp [(hF.mass_pos i).ne']
    change (∏ i, cellMass (fun t => F t + θ * V t) (reduce (row i))) ≤ _ at hlike
    simp_rw [heq, Finset.prod_mul_distrib] at hlike
    have hprod : 0 < ∏ i, cellMass F (reduce (row i)) :=
      Finset.prod_pos fun i _ => hF.mass_pos i
    change (∏ i, cellMass F (reduce (row i))) * p θ ≤ ∏ i, cellMass F (reduce (row i)) at hlike
    simpa only [p,zero_mul,add_zero,Finset.prod_const_one] using
      (le_of_mul_le_mul_left (by simpa only [mul_one] using hlike) hprod : p θ ≤ 1)
  have hd : HasDerivWithinAt p (∑ i, A i) (Icc 0 ρ) 0 := by
    apply HasDerivAt.hasDerivWithinAt
    have hf (i : Fin n) : HasDerivAt (fun θ : ℝ => 1 + θ * A i) (A i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A i)).const_add 1
    simpa [p] using (HasDerivAt.finset_prod (u := Finset.univ) fun i _ => hf i)
  have hm : IsLocalMaxOn p (Icc 0 ρ) 0 := (show IsMaxOn p (Icc 0 ρ) 0 from hp).localize
  have hseg : segment ℝ 0 (0+ρ) ⊆ Icc 0 ρ := by
    rw [zero_add, segment_eq_Icc hρ.le]
  have hh := hm.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (mem_posTangentConeAt_of_segment_subset hseg)
  have h : ρ * (∑ i, A i) ≤ 0 := by simpa [mul_comm] using hh
  exact nonpos_of_mul_nonpos_right h hρ

#print axioms pinnedRowFit_of_cdf
#print axioms PinnedRowFit.mass_pos
#print axioms PinnedRowFit.reflect
#print axioms PinnedRowFit.damped_direction_nonpos

end GW.LEANFULLA
