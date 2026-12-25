import GW.LEANFULLC.RemovedStrip
import GW.LEANFULLC.JumpDisplacement

/-! The part of the removed-pair energy in (R9) weighted by the visit
separation. A regularized reciprocal bounds the near part on either
side of the smoothing radius. -/

open Set MeasureTheory
open scoped NNReal

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval integral_inv_distance_le)
private abbrev I := LEANANC.unitInterval
open private removedVisits_bounds from GW.LEANFULLC.RemovedMass

private theorem distance_difference_bound {a d ε F L : ℝ} (hd : 0 ≤ d) (hε : 0 < ε)
    (hslope : |a| ≤ L*d) (hheight : |a| ≤ 2*F) :
    d*(a/d)^2 ≤ (2*(L*ε)^2+8*F^2)/(d+ε) := by
  have hden : 0 < d+ε := by positivity
  by_cases hdz : d = 0
  · simp only [hdz, zero_mul]
    positivity
  have hd' := lt_of_le_of_ne hd (Ne.symm hdz)
  by_cases h : d ≤ ε
  · have ha : |a/d| ≤ L := by
      rw [abs_div, abs_of_pos hd']
      exact (div_le_iff₀ hd').mpr hslope
    have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hs
    have hprod : d*(d+ε) ≤ 2*ε^2 := calc
      _ ≤ ε*(2*ε) := mul_le_mul h (by linarith only [h]) hden.le hε.le
      _ = _ := by ring
    rw [le_div_iff₀ hden]
    calc
      _ = d*(d+ε)*(a/d)^2 := by ring
      _ ≤ (2*ε^2)*L^2 := mul_le_mul hprod hs (sq_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg F]
  · have hn := pow_le_pow_left₀ (abs_nonneg _) hheight 2
    rw [sq_abs] at hn
    rw [le_div_iff₀ hden]
    calc
      _ = a^2*((d+ε)/d) := by field_simp [hd'.ne']; ring
      _ ≤ (2*F)^2*2 := mul_le_mul hn ((div_le_iff₀ hd').mpr (by linarith [le_of_not_ge h]))
        (by positivity) (sq_nonneg _)
      _ ≤ _ := by nlinarith only [sq_nonneg (L*ε)]

set_option maxHeartbeats 450000 in
theorem removedVisits_distance_energy {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {f : ℝ → ℝ} {L : ℝ≥0} {M C γ d τ ε F : ℝ}
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hsym : ∀ x v, J (x,v) = J (v,x))
    (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hd : 0 < d)
    (hreg : ∀ x ∈ I, ∀ u ∈ I, ∀ v ∈ I, |x-u| ≤ 2*d → |x-v| ≤ 2*d →
      |J (x,u)-J (x,v)| ≤ C*|u-v|^γ)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hr : τ^(1/(1+γ) : ℝ) ≤ d)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hf : LipschitzWith L f)
    (hfb : ∀ x ∈ I, |f x| ≤ F) :
    let H := Real.log (2/ε)
    (∫ p, removedVisits J τ p * |p.1-p.2| * ((f p.1-f p.2)/|p.1-p.2|)^2
      ∂rowMeasure.prod rowMeasure) ≤
      ((1+C)*τ^(γ/(1+γ)))*(2*((L : ℝ)*ε)^2+8*F^2)*(2*H) + (4*F^2/d)*(2*τ) := by
  intro H
  let μ := rowMeasure.prod rowMeasure
  let R := removedVisits J τ
  let dist' (p : ℝ × ℝ) := |p.1-p.2|
  let D (p : ℝ × ℝ) := (f p.1-f p.2)/dist' p
  let invD (p : ℝ × ℝ) := (dist' p+ε)⁻¹
  let B := ((1+C)*τ^(γ/(1+γ)))*(2*((L : ℝ)*ε)^2+8*F^2)
  let G := 4*F^2/d
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hR : Measurable R := hJ.sub (trimmedVisits_measurable hJ τ)
  have hdist : Continuous dist' := (continuous_fst.sub continuous_snd).abs
  have hInv : Continuous invD := (hdist.add continuous_const).inv₀
    (fun p => (add_pos_of_nonneg_of_pos (abs_nonneg (p.1-p.2)) hε).ne')
  have hfst : Measure.QuasiMeasurePreserving Prod.fst μ rowMeasure := Measure.quasiMeasurePreserving_fst
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd μ rowMeasure := Measure.quasiMeasurePreserving_snd
  have hSq : ∀ᵐ p ∂μ, p ∈ I ×ˢ I := by
    filter_upwards [hfst.ae ae_mem_interval, hsnd.ae ae_mem_interval] with p hp₁ hp₂
    exact ⟨hp₁,hp₂⟩
  have hRi : Integrable R μ := (integrable_const M).mono' hR.aestronglyMeasurable
    (hSq.mono fun p hp => by
      have h := removedVisits_bounds (τ := τ) (hM p hp).1
      exact (Real.norm_of_nonneg h.1).trans_le (h.2.trans (hM p hp).2))
  have hInvI : Integrable invD μ := (integrable_const ε⁻¹).mono' hInv.aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (by dsimp [invD,dist']; positivity)]
      exact (inv_le_inv₀ (add_pos_of_nonneg_of_pos (abs_nonneg _) hε) hε).mpr
        (le_add_of_nonneg_left (abs_nonneg (p.1-p.2))))
  have hInvBound : (∫ p, invD p ∂μ) ≤ 2*H := by
    rw [integral_prod _ hInvI]
    have hunit : (∫ _ : ℝ, 2*H ∂rowMeasure) = 2*H := by
      simp [rowMeasure, LEANANC.unitInterval, Real.volume_Icc]
    conv_rhs => rw [← hunit]
    exact integral_mono_ae hInvI.integral_prod_left (integrable_const _) (ae_mem_interval.mono
      fun x hx => integral_inv_distance_le hε hε₁ hx)
  have hp (p) (hp' : p ∈ I ×ˢ I) : R p*dist' p*(D p)^2 ≤ B*invD p+G*R p := by
    have hR₀ := (removedVisits_bounds (τ := τ) (hM p hp').1).1
    have hdist₀ : 0 ≤ dist' p := abs_nonneg _
    have hLip : |f p.1-f p.2| ≤ (L : ℝ)*dist' p := by
      simpa [dist', Real.dist_eq] using hf.dist_le_mul p.1 p.2
    have hheight : |f p.1-f p.2| ≤ 2*F := (abs_sub _ _).trans (by linarith [hfb p.1 hp'.1,hfb p.2 hp'.2])
    by_cases hnear : dist' p ≤ d
    · have hreg' : R p ≤ (1+C)*τ^(γ/(1+γ)) := removedVisits_near_bound
        hJ hM hsym hC hγ hreg hτ hτ₁ hp'.1 hp'.2 (by change dist' p+_ ≤ _; linarith only [hnear,hr])
      have h₁ := distance_difference_bound hdist₀ hε hLip hheight
      calc
        _ ≤ ((1+C)*τ^(γ/(1+γ)))*((2*((L : ℝ)*ε)^2+8*F^2)/(dist' p+ε)) := by
          rw [mul_assoc]
          exact mul_le_mul hreg' h₁ (mul_nonneg hdist₀ (sq_nonneg _)) (by positivity)
        _ = B*invD p := by dsimp [B,invD]; ring
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hG hR₀)
    · have hf' : d ≤ dist' p := le_of_not_ge hnear
      have hpos : 0 < dist' p := hd.trans_le hf'
      have hdiv : dist' p*(D p)^2 = (f p.1-f p.2)^2/dist' p := by
        dsimp only [D]
        field_simp [hpos.ne']
        ring
      have hs := pow_le_pow_left₀ (abs_nonneg _) hheight 2
      rw [sq_abs] at hs
      have hcap : dist' p*(D p)^2 ≤ G := calc
        _ ≤ (2*F)^2/dist' p := hdiv.le.trans (div_le_div_of_nonneg_right hs hpos.le)
        _ ≤ (2*F)^2/d := div_le_div_of_nonneg_left (sq_nonneg _) hd hf'
        _ = _ := by dsimp [G]; ring
      calc
        _ ≤ G*R p := by rw [mul_assoc,mul_comm G]; exact mul_le_mul_of_nonneg_left hcap hR₀
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hB (inv_nonneg.mpr (add_nonneg hdist₀ hε.le)))
  calc
    _ ≤ ∫ p, B*invD p+G*R p ∂μ :=
      integral_mono_of_nonneg (hSq.mono fun p hp' => mul_nonneg
        (mul_nonneg (removedVisits_bounds (τ := τ) (hM p hp').1).1 (abs_nonneg _)) (sq_nonneg _))
        ((hInvI.const_mul B).add (hRi.const_mul G)) (hSq.mono hp)
    _ = B*(∫ p, invD p ∂μ)+G*(∫ p, R p ∂μ) := by
      rw [integral_add (hInvI.const_mul B) (hRi.const_mul G), integral_const_mul, integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hInvBound hB)
      (mul_le_mul_of_nonneg_left (removedVisits_total_mass hJ hM hsym hτ) hG)

#print axioms removedVisits_distance_energy

end GW.LEANFULLC
