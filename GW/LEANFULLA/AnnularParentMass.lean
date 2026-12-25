import GW.LEANFULLA.AnnularMass
import GW.LEANANN2.Parents

/-! The true masses of the near, tail, far and dyadic annular parents. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANANN2
open LEANG1 (orderedTriangle originalDesign)
open private radialCut_nonneg from GW.LEANANN2.Parents

section

variable (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
variable {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
variable (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
  (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
  (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
variable {C : ℝ} (hC : 0 ≤ C)
variable (h₀ : ∀ x ∈ Ioo 0 1, s₀ x ≤ C) (h₁ : ∀ x ∈ Ioo 0 1, s₁ x ≤ C)
variable (hJ : Measurable J) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C)

include hbase hC h₀ h₁ hcap in
private theorem strip_parent_mass (P : LEANEMP2.TaggedRectangle 3)
    {a b : ℝ} (hab : a ≤ b)
    (hstrip : P.region ⊆ (Icc a b ×ˢ (univ : Set ℝ)) ∨
      P.region ⊆ ((univ : Set ℝ) ×ˢ Icc a b)) :
    ((cellLaw μ).map taggedCell).real P.event ≤ (3*C)*(b-a) := by
  letI : IsProbabilityMeasure ((cellLaw μ).map taggedCell) :=
    isProbabilityMeasure_map measurable_taggedCell.aemeasurable
  have h := mixed_marked_strip μ hbase hC h₀ h₁ hcap P.tag hab
  rcases hstrip with hleft | hright
  · exact (measureReal_mono (Set.prod_mono (Subset.rfl) hleft)).trans h.1
  · exact (measureReal_mono (Set.prod_mono (Subset.rfl) hright)).trans h.2

include hbase hC h₀ h₁ hJ hcap in
private theorem fixed_mixed_parent_mass {y s D : ℝ} (w : AnnularWindow y s D) (i : Fin 5) :
    ((cellLaw μ).map taggedCell).real (fixedParent w i).event ≤
      (4096*C)*s*(parentRadius (k := 0) (m := 0) s D (.inl i))^2 := by
  have hs := w.scale_pos
  have hlocal : y-3*s ≤ y+3*s := by linarith
  have hstrip := fun P => strip_parent_mass μ hbase hC h₀ h₁ hcap P hlocal
  have hcost : (3*C)*(y+3*s-(y-3*s)) ≤ 4096*C*s*1^2 := by
    nlinarith only [mul_nonneg hC hs.le]
  fin_cases i
  · have hw : y-8*s ≤ y+8*s := by linarith
    have hwidth : y+8*s-(y-8*s) ≤ 16*s := by linarith
    have h := mixed_middle_parent_mass μ hbase hJ (fixedParent w 0) rfl
      hC (by positivity : 0 ≤ 16*s) hw hw hwidth hwidth (fun p hp => by
        have hx : p.1 ∈ Icc (y-8*s) (y+8*s) := hp.2.1
        have hv : p.2 ∈ Icc (y-8*s) (y+8*s) := hp.2.2
        exact ⟨hcap p hp.1, by linarith [hx.1,hv.2]⟩)
    exact h.trans_eq (by change C*(16*s)*(16*s)*(16*s) = 4096*C*s*s^2; ring)
  · exact (hstrip (fixedParent w 1) (Or.inl fun _ hp => ⟨hp.1, mem_univ _⟩)).trans hcost
  · exact (hstrip (fixedParent w 2) (Or.inr fun _ hp => ⟨mem_univ _, hp.2⟩)).trans hcost
  · exact (hstrip (fixedParent w 3) (Or.inr fun _ hp => ⟨mem_univ _, hp.2⟩)).trans hcost
  · exact (hstrip (fixedParent w 4) (Or.inl fun _ hp => ⟨hp.1, mem_univ _⟩)).trans hcost

include hbase hC hJ hcap in
private theorem dyadic_mixed_parent_mass {y s D a b : ℝ} (w : AnnularWindow y s D)
    (hsa : 8*s ≤ a) (hab : a ≤ b) (hb : b ≤ D) (right : Bool) (i : ℕ) :
    ((cellLaw μ).map taggedCell).real
      (dyadicParent w (by linarith [w.scale_pos]) hab hb right i).event ≤
      (4096*C)*s*(a*2^i)^2 := by
  have hs := w.scale_pos
  have ha : 0 ≤ a := by linarith
  let r := a*(2 : ℝ)^i
  have hs' : 8*s ≤ r := hsa.trans (le_mul_of_one_le_right ha (one_le_pow₀ (by norm_num)))
  have hm := radialCut_mono (b := b) ha (Nat.le_succ i)
  have hlo := radialCut_nonneg ha hab i
  have hhi : radialCut a b (i+1) ≤ 2*r :=
    (min_le_right _ _).trans_eq (by rw [pow_succ]; dsimp [r]; ring)
  have hprod : 0 ≤ C*s*r^2 := by positivity
  have hlocal : y-3*s ≤ y+3*s := by linarith
  have hwidth : y+3*s-(y-3*s) ≤ 6*s := by linarith
  have hg : 0 ≤ 3*r := by positivity
  cases right
  · let P := dyadicParent w ha hab hb false i
    have h := mixed_middle_parent_mass μ hbase hJ P rfl hC hg
      (by change y-radialCut a b (i+1) ≤ y-radialCut a b i; linarith)
      hlocal (by change y-radialCut a b i-(y-radialCut a b (i+1)) ≤ 2*r; linarith)
      hwidth (fun p hp => ⟨hcap p hp.1, by
        have hx : p.1 ∈ Icc (y-radialCut a b (i+1)) (y-radialCut a b i) := hp.2.1
        have hv : p.2 ∈ Icc (y-3*s) (y+3*s) := hp.2.2
        linarith [hx.1,hv.2]⟩)
    exact h.trans (show C*(3*r)*(2*r)*(6*s) ≤ 4096*C*s*r^2 by nlinarith only [hprod])
  · let P := dyadicParent w ha hab hb true i
    have h := mixed_middle_parent_mass μ hbase hJ P rfl hC hg hlocal
      (by change y+radialCut a b i ≤ y+radialCut a b (i+1); linarith)
      hwidth (by change y+radialCut a b (i+1)-(y+radialCut a b i) ≤ 2*r; linarith)
      (fun p hp => ⟨hcap p hp.1, by
        have hx : p.1 ∈ Icc (y-3*s) (y+3*s) := hp.2.1
        have hv : p.2 ∈ Icc (y+radialCut a b i) (y+radialCut a b (i+1)) := hp.2.2
        linarith [hx.1,hv.2]⟩)
    exact h.trans (show C*(3*r)*(6*s)*(2*r) ≤ 4096*C*s*r^2 by nlinarith only [hprod])

include hbase hC h₀ h₁ hJ hcap in
/-- Both tails and the two far parents need only a local coordinate strip.
The near and dyadic middle parents also use the gap factor in the cell law. -/
theorem mixed_annular_parent_mass {y s b D : ℝ} {k m : ℕ} (w : AnnularWindow y s D)
    (hsb : 8*s ≤ b) (hbD : b ≤ D) (i : ParentIndex k m) :
    ((cellLaw μ).map taggedCell).real (annularParent w hsb hbD i).event ≤
      (4096*C)*s*(parentRadius s b i)^2 := by
  rcases i with i | ((i | i) | (i | i))
  · exact fixed_mixed_parent_mass μ hbase hC h₀ h₁ hJ hcap w i
  · exact dyadic_mixed_parent_mass μ hbase hC hJ hcap w le_rfl hsb hbD false i
  · exact dyadic_mixed_parent_mass μ hbase hC hJ hcap w hsb hbD le_rfl false i
  · exact dyadic_mixed_parent_mass μ hbase hC hJ hcap w le_rfl hsb hbD true i
  · exact dyadic_mixed_parent_mass μ hbase hC hJ hcap w hsb hbD le_rfl true i

end

#print axioms mixed_annular_parent_mass

end GW.LEANFULLA
