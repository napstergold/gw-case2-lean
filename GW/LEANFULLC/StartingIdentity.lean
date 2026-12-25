import GW.LEANFULLC.Information
import GW.LEANFULLC.ResidualBound
import GW.LEANFULLC.RemovedPairs
import GW.LEANFULLC.RemovedMass

/-! The signed starting moment is the weak score minus the two residuals
from trimming and smoothing. -/

open Set MeasureTheory
open scoped NNReal

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval upperMass lowerMass)
private abbrev I := LEANANC.unitInterval
open private rough_density_row_integrable from GW.LEANFULLC.RoughCoefficients
open private visit_q_bounds visit_q_measurable from GW.LEANFULLC.JumpDisplacement

theorem rough_information_eq_beta_add_jump {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M : ℝ} (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    {u : ℝ → ℝ} {L : ℝ≥0} (hu : LipschitzWith L u)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    roughInformation J (fun v => GW.q v*u v) x =
      roughBeta J x*u x + roughJump J u 0 x := by
  let S (z v : ℝ) := J (z,v)
  have hconj := LEANANC.anchorOperator_zero_eq_infoOnProduct_of_lipschitz
    (J := S) (s₀ := upperMass S) (s₁ := lowerMass S) (f := u)
    (Ioo_subset_Icc_self hx) (rough_density_row_integrable hJ (Ioo_subset_Icc_self hx) hcap)
    (add_comm _ _) hu.lipschitzOnWith
  rw [LEANANC.anchorOperator] at hconj
  rw [LEANANC.infoOnProduct, ← LEANANC.tail_product_interior _ _ _ hx] at hconj
  simpa only [roughBeta, roughJump, roughInformation, zero_add, add_zero, S] using hconj.symm

set_option maxHeartbeats 450000 in
theorem rough_starting_pairing_identity {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M : ℝ} (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    {u e g : ℝ → ℝ} {L : ℝ≥0} {B τ : ℝ} (hu : LipschitzWith L u)
    (he : Measurable e) (hB : 0 ≤ B) (heb : ∀ x ∈ I, |e x| ≤ B)
    (hscore : Integrable (fun x => e x*roughInformation J (fun v => GW.q v*u v) x) rowMeasure)
    (hres : Integrable (fun x => e x*roughResidual J τ u g x) rowMeasure) :
    (∫ x, e x*g x ∂rowMeasure) =
      (∫ x, e x*roughInformation J (fun v => GW.q v*u v) x ∂rowMeasure) -
      (∫ x, e x*roughResidual J τ u g x ∂rowMeasure) -
      (∫ p : ℝ × ℝ, removedVisits J τ p*((u p.1-u p.2)/|p.1-p.2|)*(e p.1*GW.q p.2)
        ∂rowMeasure.prod rowMeasure) := by
  let R := removedVisits J τ
  let T := trimmedVisits J τ
  let D (x v : ℝ) := (u x-u v)/|x-v|
  let G (p : ℝ × ℝ) := R p*D p.1 p.2*(e p.1*GW.q p.2)
  have hT (p) (hp : p ∈ I ×ˢ I) : T p ∈ Icc 0 M :=
    ⟨(trimmedVisits_bounds τ (hcap p hp).1).1, (trimmedVisits_bounds τ (hcap p hp).1).2.trans (hcap p hp).2⟩
  have hRm : Measurable R := hJ.sub (trimmedVisits_measurable hJ τ)
  have hG : Integrable G (rowMeasure.prod rowMeasure) := by
    have h := removed_pair_integrable_of_bounds hRm he visit_q_measurable hu.continuous.measurable
      L.coe_nonneg hB (fun p hp => by
        have ht := trimmedVisits_bounds τ (hcap p hp).1
        exact (abs_of_nonneg (sub_nonneg.mpr ht.2)).trans_le
          ((sub_le_self _ ht.1).trans (hcap p hp).2))
      heb (fun v hv => (abs_of_nonneg (visit_q_bounds hv).1).trans_le (visit_q_bounds hv).2)
      (fun x _ v _ => by simpa only [Real.dist_eq] using hu.dist_le_mul x v)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  have hinner (x : ℝ) (hx : x ∈ I) : roughJump J u 0 x - roughJump T u 0 x =
      ∫ v, R (x,v)*GW.q v*D x v ∂rowMeasure := by
    have hJx := LEANANC.unregularized_jump_integrableOn (J := fun x v => J (x,v)) (f := u) hx
      (rough_density_row_integrable hJ hx hcap) hu.lipschitzOnWith
    have hTx := LEANANC.unregularized_jump_integrableOn (J := fun x v => T (x,v)) (f := u) hx
      (rough_density_row_integrable (trimmedVisits_measurable hJ τ) hx hT) hu.lipschitzOnWith
    simp only [roughJump, add_zero]
    rw [← integral_sub hJx hTx]
    apply integral_congr_ae
    exact ae_of_all _ fun v => by dsimp only [R, removedVisits, T, D]; ring
  have hinner' (x : ℝ) (hx : x ∈ I) :
      (∫ v, G (x,v) ∂rowMeasure) = e x*(roughJump J u 0 x-roughJump T u 0 x) := by
    rw [hinner x hx, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun v => by dsimp only [G]; ring
  have hIoo : ∀ᵐ x ∂rowMeasure, x ∈ Ioo (0 : ℝ) 1 := by
    rw [rowMeasure, LEANANC.unitInterval, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have heq : (fun x => e x*roughInformation J (fun v => GW.q v*u v) x -
        e x*roughResidual J τ u g x - ∫ v, G (x,v) ∂rowMeasure) =ᵐ[rowMeasure] fun x => e x*g x :=
    hIoo.mono fun x hx => by
      dsimp only
      rw [rough_information_eq_beta_add_jump hJ hcap hu hx, hinner' x (Ioo_subset_Icc_self hx), roughResidual]
      change _ - e x*(roughBeta J x*u x+roughJump T u 0 x-g x) - _ = _
      ring
  have hs₁ := integral_sub (hscore.sub hres) hG.integral_prod_left
  change (∫ x, e x*roughInformation J (fun v => GW.q v*u v) x -
      e x*roughResidual J τ u g x - ∫ v, G (x,v) ∂rowMeasure ∂rowMeasure) = _ at hs₁
  simp only [Pi.sub_apply] at hs₁
  have hs₂ := integral_sub hscore hres
  change (∫ x, e x*roughInformation J (fun v => GW.q v*u v) x -
      e x*roughResidual J τ u g x ∂rowMeasure) = _ at hs₂
  rw [← integral_congr_ae heq, hs₁, hs₂, ← integral_prod _ hG]

#print axioms rough_information_eq_beta_add_jump
#print axioms rough_starting_pairing_identity

end GW.LEANFULLC
