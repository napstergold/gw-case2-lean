import GW.LEANFULLC.RemovedMass

/-! The near-diagonal part of the removed pair density is uniformly
small, whichever endpoint has the small row. -/

open Set

namespace GW.LEANFULLC

private abbrev I := LEANANC.unitInterval
open private removedVisits_bounds from GW.LEANFULLC.RemovedMass

theorem removedVisits_near_bound {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M C γ d τ x v : ℝ} (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hsym : ∀ x u, J (x,u) = J (u,x)) (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (hreg : ∀ x ∈ I, ∀ u ∈ I, ∀ v ∈ I, |x-u| ≤ d → |x-v| ≤ d →
      |J (x,u)-J (x,v)| ≤ C*|u-v|^γ)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hx : x ∈ I) (hv : v ∈ I)
    (hnear : |x-v|+τ^(1/(1+γ) : ℝ) ≤ d) :
    removedVisits J τ (x,v) ≤ (1+C)*τ^(γ/(1+γ)) := by
  let r : ℝ := τ^(1/(1+γ) : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hτ _
  have hr₁ : r ≤ 1 := Real.rpow_le_one hτ.le hτ₁ (by positivity)
  have hdiv : τ/r = τ^(γ/(1+γ)) := by
    calc
      τ/r = τ^(1-1/(1+γ) : ℝ) := by rw [Real.rpow_sub hτ, Real.rpow_one]
      _ = _ := by congr 1; field_simp
  have hpow : r^γ = τ^(γ/(1+γ)) := by
    dsimp [r]
    rw [← Real.rpow_mul hτ.le]
    congr 1
    ring
  have hcap (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : |a-b|+r ≤ d)
      (hm : pooledRowMass J a ≤ 2*τ) : J (a,b) ≤ (1+C)*τ^(γ/(1+γ)) := by
    calc
      _ ≤ τ/r+C*r^γ := smallVisitRow_point_le hJ hM hsym hC hγ hreg ha hb hr hr₁ hab hm
      _ = _ := by rw [hdiv, hpow, add_mul, one_mul]
  have hle := (removedVisits_bounds (τ := τ) (hM (x,v) ⟨hx,hv⟩).1).2
  by_cases hmx : pooledRowMass J x < 2*τ
  · exact hle.trans (hcap x v hx hv hnear hmx.le)
  by_cases hmv : pooledRowMass J v < 2*τ
  · rw [hsym x v] at hle
    rw [abs_sub_comm x v] at hnear
    exact hle.trans (hcap v x hv hx hnear hmv.le)
  rw [removedVisits, trimmedVisits_preserved hτ (le_of_not_gt hmx) (le_of_not_gt hmv),
    sub_self]
  positivity

#print axioms removedVisits_near_bound

end GW.LEANFULLC
