import GW.LEANFULLC.RemovedMoment

/-! Scalar bounds for the two terms in the symmetrized pairing (R9). -/

open Set MeasureTheory

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval)
private abbrev I := LEANANC.unitInterval
open private removedVisits_bounds from GW.LEANFULLC.RemovedMass

/-- At the diagonal the middle-energy denominator can be zero. In that
case the error difference is zero and the same bound applies. -/
theorem removed_pair_difference_domination {j r d w D q : ℝ}
    (hr : 0 ≤ r) (hrj : r ≤ j) (hd : 0 ≤ d) (hq : |q| ≤ 1) :
    |r*D*(q*w)| ≤ Real.sqrt (j*(w^2/(d+|w|))) * Real.sqrt (r*(d+|w|)*D^2) := by
  have hb : 0 ≤ d+|w| := add_nonneg hd (abs_nonneg _)
  by_cases hb₀ : d+|w| = 0
  · have hw : |w| = 0 := by linarith only [hb₀, hd, abs_nonneg w]
    have hw₀ := abs_eq_zero.mp hw
    simp [hw₀]
  have hj : 0 ≤ j := hr.trans hrj
  have hR : 0 ≤ Real.sqrt (j*(w^2/(d+|w|))) * Real.sqrt (r*(d+|w|)*D^2) := by positivity
  apply le_of_pow_le_pow_left₀ two_ne_zero hR
  rw [sq_abs]
  conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hq₂ := pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [sq_abs, one_pow] at hq₂
  have hres : r^2 ≤ j*r := by simpa [pow_two] using mul_le_mul_of_nonneg_right hrj hr
  calc
    _ = r^2*(D^2*w^2)*q^2 := by ring
    _ ≤ r^2*(D^2*w^2) := mul_le_of_le_one_right (by positivity) hq₂
    _ ≤ (j*r)*(D^2*w^2) := mul_le_mul_of_nonneg_right hres (by positivity)
    _ = _ := by field_simp [hb₀]; ring

/-- The other endpoint term can use the height of the test because the
increment in the quadratic cancels the singular denominator. -/
theorem removed_pair_endpoint_domination {r a b e d : ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hb : |b| ≤ d) :
    |r*(a/d)*(e*b)| ≤ r* |a| * |e| := by
  by_cases hz : d = 0
  · rw [hz, div_zero, mul_zero, zero_mul, abs_zero]
    positivity
  have hd' := lt_of_le_of_ne hd (Ne.symm hz)
  simp only [abs_mul, abs_div, abs_of_nonneg hr, abs_of_nonneg hd]
  calc
    _ = (r* |a| * |e|)*(|b|/d) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hd').mpr hb)

set_option maxHeartbeats 400000 in
/-- The weighted absolute partner error on the removed law gains a factor
of the square root of the mass cutoff. -/
theorem removedVisits_weighted_partner_error {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x v, J (x,v) = J (v,x)) {M τ B E : ℝ} {e : ℝ → ℝ} (he : Measurable e)
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hB : ∀ v ∈ I, |e v| ≤ B) (hτ : 0 < τ)
    (hE : Real.sqrt (∫ x, (e x*Real.sqrt (pooledRowMass J x))^2 ∂rowMeasure) ≤ E) :
    (∫ p, removedVisits J τ p * |e p.2| ∂rowMeasure.prod rowMeasure) ≤ Real.sqrt τ*E := by
  let μ := rowMeasure.prod rowMeasure
  let R := removedVisits J τ
  let a (p : ℝ × ℝ) := Real.sqrt (R p)
  let b (p : ℝ × ℝ) := |e p.2| * a p
  have hfst : Measure.QuasiMeasurePreserving Prod.fst μ rowMeasure := Measure.quasiMeasurePreserving_fst
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd μ rowMeasure := Measure.quasiMeasurePreserving_snd
  have hSq : ∀ᵐ p ∂μ, p ∈ I ×ˢ I := by
    filter_upwards [hfst.ae ae_mem_interval, hsnd.ae ae_mem_interval] with p hp₁ hp₂
    exact ⟨hp₁,hp₂⟩
  have hR (p : ℝ × ℝ) (hp : p ∈ I ×ˢ I) : R p ∈ Icc 0 M := by
    have h := removedVisits_bounds (τ := τ) (hM p hp).1
    exact ⟨h.1,h.2.trans (hM p hp).2⟩
  have ham : Measurable a := (hJ.sub (trimmedVisits_measurable hJ τ)).sqrt
  have hb0 (p) : 0 ≤ b p := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have ha : MemLp a 2 μ := MemLp.of_bound ham.aestronglyMeasurable (Real.sqrt M)
    (hSq.mono fun p hp => (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_sqrt (hR p hp).2))
  have hb : MemLp b 2 μ := MemLp.of_bound ((he.abs.comp measurable_snd).mul ham).aestronglyMeasurable
    (B*Real.sqrt M) (hSq.mono fun p hp => by
      rw [Real.norm_of_nonneg (hb0 p)]
      exact mul_le_mul (hB _ hp.2) (Real.sqrt_le_sqrt (hR p hp).2) (Real.sqrt_nonneg _)
        ((abs_nonneg _).trans (hB _ hp.2)))
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (f := a) (g := b)
    Real.HolderConjugate.two_two (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ hb0)
    (by simpa only [ENNReal.ofReal_ofNat] using ha) (by simpa only [ENNReal.ofReal_ofNat] using hb)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hap : (fun p => a p^2) =ᵐ[μ] R := hSq.mono fun p hp => Real.sq_sqrt (hR p hp).1
  have hbp : (fun p : ℝ × ℝ => b p^2) =ᵐ[μ] fun p => R p * (e p.2)^2 := by
    refine hSq.mono fun p hp => ?_
    dsimp only [b, a]
    rw [mul_pow, sq_abs, Real.sq_sqrt (hR p hp).1, mul_comm]
  have hmul : (fun p => a p*b p) =ᵐ[μ] fun p : ℝ × ℝ => R p* |e p.2| := by
    refine hSq.mono fun p hp => ?_
    dsimp only [a,b]
    rw [mul_left_comm, Real.mul_self_sqrt (hR p hp).1, mul_comm]
  rw [integral_congr_ae hap, integral_congr_ae hbp, integral_congr_ae hmul] at hcs
  have hbE : (∫ p : ℝ × ℝ, R p*(e p.2)^2 ∂μ) ≤ E^2/2 := by
    have h := removedVisits_partner_moment_le (τ := τ) hJ (he.pow_const 2) hM (B := B^2)
      (fun v hv => ⟨sq_nonneg _, by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB v hv) 2⟩)
    have hm (x) (hx : x ∈ I) : 0 ≤ pooledRowMass J x := mul_nonneg (by norm_num)
      (setIntegral_nonneg measurableSet_Icc fun v hv => (hM (v,x) ⟨hv,hx⟩).1)
    have hsq : (∫ x, pooledRowMass J x*(e x)^2 ∂rowMeasure) =
        ∫ x, (e x*Real.sqrt (pooledRowMass J x))^2 ∂rowMeasure := by
      apply integral_congr_ae
      refine ae_mem_interval.mono fun x hx => ?_
      change pooledRowMass J x*(e x)^2 = (e x*Real.sqrt (pooledRowMass J x))^2
      rw [mul_pow, Real.sq_sqrt (hm x hx), mul_comm]
    have hn : 0 ≤ ∫ x, (e x*Real.sqrt (pooledRowMass J x))^2 ∂rowMeasure :=
      integral_nonneg fun _ => sq_nonneg _
    have hE₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hE 2
    rw [Real.sq_sqrt hn] at hE₂
    rw [hsq] at h
    exact h.trans (div_le_div_of_nonneg_right hE₂ (by norm_num))
  have hEn := (Real.sqrt_nonneg _).trans hE
  calc
    _ ≤ _ := hcs
    _ ≤ Real.sqrt (2*τ)*Real.sqrt (E^2/2) := mul_le_mul
      (Real.sqrt_le_sqrt (removedVisits_total_mass hJ hM hsym hτ)) (Real.sqrt_le_sqrt hbE)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 2*τ), show 2*τ*(E^2/2) = τ*E^2 by ring,
        Real.sqrt_mul hτ.le, Real.sqrt_sq hEn]

#print axioms removed_pair_difference_domination
#print axioms removed_pair_endpoint_domination

#print axioms removedVisits_weighted_partner_error

end GW.LEANFULLC
