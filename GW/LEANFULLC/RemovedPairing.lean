import GW.LEANFULLC.RemovedCauchy
import GW.LEANFULLC.RemovedDistance
import GW.LEANFULLC.RemovedPairs
import GW.LEANFULLC.PooledEnergy

/-! Integrate the two terms in (R9) against the original fitting energies. -/

open Set MeasureTheory
open scoped NNReal

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval)
private abbrev I := LEANANC.unitInterval
open private removedVisits_bounds from GW.LEANFULLC.RemovedMass
open private removedVisits_symm from GW.LEANFULLC.RemovedMoment

private theorem square_div_distance_le_abs {w d : ℝ} (hd : 0 ≤ d) :
    w^2/(d+|w|) ≤ |w| := by
  by_cases hw : w = 0
  · simp [hw]
  have hpos := add_pos_of_nonneg_of_pos hd (abs_pos.mpr hw)
  apply (div_le_iff₀ hpos).mpr
  rw [← sq_abs w]
  nlinarith only [mul_nonneg hd (abs_nonneg w)]

set_option maxHeartbeats 800000 in
/-- The first term uses the midpoint middle energy and the second uses the
original pooled fitting energy. Only the distance part of the removed
energy requires the strip regularity. -/
theorem removed_pairing_le {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x v, J (x,v) = J (v,x)) {M τ B E W U F : ℝ} {L : ℝ≥0}
    {e q f : ℝ → ℝ} (he : Measurable e) (hq : Measurable q) (hf : LipschitzWith L f)
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hτ : 0 < τ)
    (hB : ∀ v ∈ I, |e v| ≤ B) (hQ : ∀ v ∈ I, |q v| ≤ 1)
    (hqL : ∀ x ∈ I, ∀ v ∈ I, |q x-q v| ≤ |x-v|)
    (hF : ∀ v ∈ I, |f v| ≤ F) (hW : 0 ≤ W)
    (heLp : MemLp (fun x => e x*Real.sqrt (pooledRowMass J x)) 2 rowMeasure)
    (hE : Real.sqrt (∫ x, (e x*Real.sqrt (pooledRowMass J x))^2 ∂rowMeasure) ≤ E) :
    let μ := rowMeasure.prod rowMeasure
    let R := removedVisits J τ
    let d := fun p : ℝ × ℝ => |p.1-p.2|
    let w := fun p : ℝ × ℝ => e p.1-e p.2
    let D := fun p : ℝ × ℝ => (f p.1-f p.2)/d p
    (∫ p, J p*(w p)^2/(d p+|w p|) ∂μ) ≤ W^2 →
    (∫ p, R p*d p*(D p)^2 ∂μ) ≤ U →
    |∫ p, R p*D p*(e p.1*q p.2) ∂μ| ≤
      (W*Real.sqrt (U+(L : ℝ)^2*(Real.sqrt (2*M)*E)) +
        2*F*(Real.sqrt τ*E))/2 := by
  intro μ R d w D hmid hdist
  let a (p : ℝ × ℝ) := Real.sqrt (J p*((w p)^2/(d p+|w p|)))
  let b (p : ℝ × ℝ) := Real.sqrt (R p*(d p+|w p|)*(D p)^2)
  let c (p : ℝ × ℝ) := R p* |e p.2|
  let G (p : ℝ × ℝ) := R p*D p*(e p.1*q p.2)
  let Y (p : ℝ × ℝ) := R p*D p*(q p.2*w p+e p.2*(q p.2-q p.1))
  have hfst : Measure.QuasiMeasurePreserving Prod.fst μ rowMeasure := Measure.quasiMeasurePreserving_fst
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd μ rowMeasure := Measure.quasiMeasurePreserving_snd
  have hSq : ∀ᵐ p ∂μ, p ∈ I ×ˢ I := by
    filter_upwards [hfst.ae ae_mem_interval, hsnd.ae ae_mem_interval] with p hp₁ hp₂
    exact ⟨hp₁,hp₂⟩
  have hR (p : ℝ × ℝ) (hp : p ∈ I ×ˢ I) : R p ∈ Icc 0 M := by
    have h := removedVisits_bounds (τ := τ) (hM p hp).1
    exact ⟨h.1,h.2.trans (hM p hp).2⟩
  have hRm : Measurable R := hJ.sub (trimmedVisits_measurable hJ τ)
  have hdm : Measurable d := (measurable_fst.sub measurable_snd).abs
  have hwm : Measurable w := (he.comp measurable_fst).sub (he.comp measurable_snd)
  have hfm := hf.continuous.measurable
  have hDm : Measurable D := ((hfm.comp measurable_fst).sub (hfm.comp measurable_snd)).div hdm
  have ham : Measurable a := (hJ.mul ((hwm.pow_const 2).div (hdm.add hwm.abs))).sqrt
  have hbm : Measurable b := ((hRm.mul (hdm.add hwm.abs)).mul (hDm.pow_const 2)).sqrt
  have hLip (p : ℝ × ℝ) : |f p.1-f p.2| ≤ (L : ℝ)*d p := by
    simpa [d, Real.dist_eq] using hf.dist_le_mul p.1 p.2
  have hDb (p : ℝ × ℝ) : |D p| ≤ (L : ℝ) := by
    by_cases hz : d p = 0
    · simp [D, hz]
    have hd₀ : 0 < d p := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
    change |(f p.1-f p.2)/d p| ≤ (L : ℝ)
    rw [abs_div, abs_of_pos hd₀]
    exact (div_le_iff₀ hd₀).mpr (hLip p)
  have hwb (p : ℝ × ℝ) (hp : p ∈ I ×ˢ I) : |w p| ≤ 2*B :=
    (abs_sub _ _).trans (by linarith only [hB p.1 hp.1,hB p.2 hp.2])
  have hdb (p : ℝ × ℝ) (hp : p ∈ I ×ˢ I) : d p ≤ 1 := by
    have hx := hp.1
    have hv := hp.2
    exact abs_le.mpr ⟨by linarith only [hx.1,hv.2], by linarith only [hx.2,hv.1]⟩
  have ha : MemLp a 2 μ := MemLp.of_bound ham.aestronglyMeasurable (Real.sqrt (M*(2*B)))
    (hSq.mono fun p hp => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (mul_le_mul (hM p hp).2
        ((square_div_distance_le_abs (d := d p) (abs_nonneg _)).trans (hwb p hp))
        (by positivity) ((hM p hp).1.trans (hM p hp).2)))
  have hb : MemLp b 2 μ := MemLp.of_bound hbm.aestronglyMeasurable
    (Real.sqrt (M*(1+2*B)*(L : ℝ)^2)) (hSq.mono fun p hp => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_sqrt
      exact mul_le_mul
        (mul_le_mul (hR p hp).2 (add_le_add (hdb p hp) (hwb p hp))
          (add_nonneg (abs_nonneg _) (abs_nonneg _)) ((hR p hp).1.trans (hR p hp).2))
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hDb p) 2)
        (sq_nonneg _) (mul_nonneg ((hR p hp).1.trans (hR p hp).2)
          (add_nonneg zero_le_one (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hB p.2 hp.2))))))
  have hc : Integrable c μ := (integrable_const (M*B)).mono'
    (hRm.mul (he.abs.comp measurable_snd)).aestronglyMeasurable (hSq.mono fun p hp => by
      rw [Real.norm_of_nonneg (mul_nonneg (hR p hp).1 (abs_nonneg _))]
      exact mul_le_mul (hR p hp).2 (hB p.2 hp.2) (abs_nonneg _) ((hR p hp).1.trans (hR p hp).2))
  have hab : Integrable (fun p => a p*b p) μ := memLp_one_iff_integrable.mp (hb.mul' ha)
  have habcs := integral_mul_le_Lp_mul_Lq_of_nonneg (f := a) (g := b)
    Real.HolderConjugate.two_two (ae_of_all _ fun _ => Real.sqrt_nonneg _)
    (ae_of_all _ fun _ => Real.sqrt_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using ha) (by simpa only [ENNReal.ofReal_ofNat] using hb)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at habcs
  have ha2 : (fun p => a p^2) =ᵐ[μ] fun p => J p*(w p)^2/(d p+|w p|) :=
    hSq.mono fun p hp => (Real.sq_sqrt (mul_nonneg (hM p hp).1 (by positivity))).trans (by ring)
  have hb2 : (fun p => b p^2) =ᵐ[μ] fun p => R p*(d p+|w p|)*(D p)^2 :=
    hSq.mono fun p hp => Real.sq_sqrt (mul_nonneg (mul_nonneg (hR p hp).1 (add_nonneg (abs_nonneg _) (abs_nonneg _))) (sq_nonneg _))
  have hdi : Integrable (fun p => R p*d p*(D p)^2) μ := by
    refine (integrable_const (M*(L : ℝ)^2)).mono'
      ((hRm.mul hdm).mul (hDm.pow_const 2)).aestronglyMeasurable (hSq.mono fun p hp => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hR p hp).1 (abs_nonneg _)) (sq_nonneg _))]
    exact mul_le_mul (by simpa only [mul_one] using mul_le_mul (hR p hp).2 (hdb p hp) (abs_nonneg _) ((hR p hp).1.trans (hR p hp).2))
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hDb p) 2)
      (sq_nonneg _) ((hR p hp).1.trans (hR p hp).2)
  have hwi : Integrable (fun p => R p* |w p|) μ :=
    (integrable_const (M*(2*B))).mono' (hRm.mul hwm.abs).aestronglyMeasurable (hSq.mono fun p hp => by
      rw [Real.norm_of_nonneg (mul_nonneg (hR p hp).1 (abs_nonneg _))]
      exact mul_le_mul (hR p hp).2 (hwb p hp) (abs_nonneg _) ((hR p hp).1.trans (hR p hp).2))
  have hwD : (∫ p, R p* |w p| *(D p)^2 ∂μ) ≤ (L : ℝ)^2*(Real.sqrt (2*M)*E) := calc
    _ ≤ ∫ p, (L : ℝ)^2*(R p* |w p|) ∂μ := by
      refine integral_mono_of_nonneg
        (hSq.mono fun p hp => mul_nonneg (mul_nonneg (hR p hp).1 (abs_nonneg _)) (sq_nonneg _))
        (hwi.const_mul _) (hSq.mono fun p hp => ?_)
      change R p* |w p| *(D p)^2 ≤ (L : ℝ)^2*(R p* |w p|)
      rw [mul_comm ((L : ℝ)^2)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hDb p) 2)
        (mul_nonneg (hR p hp).1 (abs_nonneg _))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((removedVisits_error_difference_le hJ hsym he hM hB).trans
        (rough_pooled_abs_error_le hJ hM heLp hE).2) (sq_nonneg _)
  have hbU : (∫ p, b p^2 ∂μ) ≤ U+(L : ℝ)^2*(Real.sqrt (2*M)*E) := by
    have hbi := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mp hb
    have hweq : (fun p => b p^2-R p*d p*(D p)^2) =ᵐ[μ] fun p => R p* |w p| *(D p)^2 := by
      refine hb2.mono fun p hp => ?_
      change b p^2 = R p*(d p+|w p|)*(D p)^2 at hp
      change b p^2-R p*d p*(D p)^2 = R p* |w p| *(D p)^2
      rw [hp]
      ring
    rw [← integral_congr_ae hweq, integral_sub hbi hdi] at hwD
    linarith only [hwD, hdist]
  have habU : (∫ p, a p*b p ∂μ) ≤ W*Real.sqrt (U+(L : ℝ)^2*(Real.sqrt (2*M)*E)) := by
    refine habcs.trans (mul_le_mul ?_ (Real.sqrt_le_sqrt hbU) (Real.sqrt_nonneg _) hW)
    rw [integral_congr_ae ha2]
    exact (Real.sqrt_le_sqrt hmid).trans_eq (Real.sqrt_sq hW)
  have hG : Integrable G μ := by
    have hG' := removed_pair_integrable_of_bounds hRm he hq hfm
      (show (0 : ℝ) ≤ (L : ℝ) from L.coe_nonneg) ((abs_nonneg _).trans (hB 0 (by simp [I, LEANANC.unitInterval])))
      (fun p hp => (abs_of_nonneg (hR p hp).1).trans_le (hR p hp).2) hB hQ
      (fun x _ v _ => hLip (x,v))
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hG'
  have hYeq : (∫ p, G p ∂μ) = (1/2 : ℝ)*∫ p, Y p ∂μ := by
    have hG' := hG
    change Integrable G ((volume.restrict I).prod (volume.restrict I)) at hG'
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hG'
    have hs := removed_pair_symmetrization (removedVisits_symm (τ := τ) hsym) hG'
    dsimp only at hs
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hs
    exact hs
  have hYb : ∀ᵐ p ∂μ, |Y p| ≤ a p*b p+2*F*c p := hSq.mono fun p hp => by
    have hr := removedVisits_bounds (τ := τ) (hM p hp).1
    have hheight := (abs_sub (f p.1) (f p.2)).trans (show |f p.1|+|f p.2| ≤ 2*F by
      linarith only [hF p.1 hp.1,hF p.2 hp.2])
    change |R p*D p*(q p.2*w p+e p.2*(q p.2-q p.1))| ≤ _
    rw [mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact removed_pair_difference_domination hr.1 hr.2 (abs_nonneg _) (hQ p.2 hp.2)
    · calc
        _ ≤ R p* |f p.1-f p.2| * |e p.2| :=
          removed_pair_endpoint_domination hr.1 (abs_nonneg _) ((hqL p.2 hp.2 p.1 hp.1).trans_eq (abs_sub_comm _ _))
        _ ≤ R p*(2*F)* |e p.2| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hheight hr.1) (abs_nonneg _)
        _ = _ := by dsimp only [c]; ring
  change |∫ p, G p ∂μ| ≤ _
  rw [hYeq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  have hnorm : |∫ p, Y p ∂μ| ≤ ∫ p, |Y p| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) Y
  have hYint := integral_mono_of_nonneg (ae_of_all _ fun p => abs_nonneg (Y p))
    (hab.add (hc.const_mul (2*F))) hYb
  change (∫ p, |Y p| ∂μ) ≤ ∫ p, a p*b p+2*F*c p ∂μ at hYint
  rw [integral_add hab (hc.const_mul (2*F)), integral_const_mul] at hYint
  have hF₀ := (abs_nonneg _).trans (hF 0 (by simp [I, LEANANC.unitInterval]))
  have hpartner := removedVisits_weighted_partner_error hJ hsym he hM hB hτ hE
  have hfinal := hnorm.trans (hYint.trans (add_le_add habU
    (mul_le_mul_of_nonneg_left hpartner (by positivity : 0 ≤ 2*F))))
  linarith only [hfinal]

#print axioms removed_pairing_le

end GW.LEANFULLC
