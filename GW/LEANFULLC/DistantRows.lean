import GW.LEANFULLC.RowCriterion
import GW.LEANUNIF.Energy

/-! Weighted row estimates for the distant partners in ESM (R4). -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANFBALL LEANUNIF LEANJ4A

private abbrev I := Icc (0 : ℝ) 1
private noncomputable abbrev V := (volume : Measure ℝ).restrict I

private theorem measurable_pooledRowMass {J : ℝ × ℝ → ℝ} (hJ : Measurable J) :
    Measurable (pooledRowMass J) := by
  unfold pooledRowMass
  exact measurable_const.mul (hJ.stronglyMeasurable.integral_prod_left').measurable

open private ordered rowKernel from GW.LEANUNIF.Energy

/-- The normalization in (R2) is twice the marginal visit weight. -/
theorem pooledRowMass_eq_two_visitWeight {J : ℝ × ℝ → ℝ}
    (hsym : ∀ x u, J (x,u) = J (u,x))
    (hnonneg : ∀ p ∈ I ×ˢ I, 0 ≤ J p) {u : ℝ} (hu : u ∈ I) :
    pooledRowMass J u = 2 * visitWeight J u := by
  unfold pooledRowMass visitWeight
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0 : ℝ) 1 =ᵐ[volume] I)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  rcases le_total u x with h | h
  · change J (x,u) = max 0 (J (min u x, max u x))
    rw [min_eq_left h, max_eq_right h, max_eq_right (hnonneg (u,x) ⟨hu, hx⟩), hsym u x]
  · change J (x,u) = max 0 (J (min u x, max u x))
    rw [min_eq_right h, max_eq_left h, max_eq_right (hnonneg (x,u) ⟨hx, hu⟩)]

/-- For almost every row, the density vanishes at almost every partner
whose pooled mass is zero. The argument uses boundedness and measurability. -/
theorem ae_zero_partner_rows {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {K : ℝ}
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K) :
    ∀ᵐ x ∂V, ∀ᵐ u ∂V, pooledRowMass J u = 0 → J (x,u) = 0 := by
  have hset : MeasurableSet {p : ℝ × ℝ | pooledRowMass J p.2 = 0 → J p = 0} := by
    simp only [imp_iff_not_or, setOf_or, ← compl_setOf]
    exact (measurableSet_eq_fun ((measurable_pooledRowMass hJ).comp measurable_snd)
      measurable_const).compl.union (measurableSet_eq_fun hJ measurable_const)
  apply (Measure.ae_ae_comm hset).2
  filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with u hu
  by_cases hmass : pooledRowMass J u = 0
  · have hnon : ∀ᵐ x ∂V, 0 ≤ J (x,u) :=
      (ae_restrict_mem measurableSet_Icc).mono fun x hx => (hcap _ ⟨hx, hu⟩).1
    have hrow : Integrable (fun x => J (x,u)) V := by
      refine (integrable_const K).mono'
        (hJ.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      obtain ⟨hn, hb⟩ := hcap (x,u) ⟨hx, hu⟩
      simpa only [Real.norm_of_nonneg hn] using hb
    have hi : (∫ x, J (x,u) ∂V) = 0 := by
      change 2 * (∫ x, J (x,u) ∂V) = 0 at hmass
      linarith
    exact ((integral_eq_zero_iff_of_nonneg_ae hnon hrow).1 hi).mono fun _ h _ => h
  · exact ae_of_all _ fun _ h => (hmass h).elim

private theorem row_quotient_l2 {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {x C : ℝ}
    (hrow : RowIntegralBound J x C) :
    let k := fun u => J (x,u) / Real.sqrt (pooledRowMass J u)
    MemLp k 2 V ∧ (∫ u, k u ^ 2 ∂V) ≤ C := by
  intro k
  let m := pooledRowMass J
  let s := {u | 0 < m u}
  have hm : Measurable m := measurable_pooledRowMass hJ
  have hs : MeasurableSet s := measurableSet_lt measurable_const hm
  have hk : Measurable k := (hJ.comp (measurable_const.prodMk measurable_id)).div
    (Real.continuous_sqrt.measurable.comp hm)
  have hksq : (fun u => k u ^ 2) = s.indicator (fun u => J (x,u)^2 / m u) := by
    funext u
    by_cases hpos : 0 < m u
    · rw [indicator_of_mem (show u ∈ s from hpos)]
      change (J (x,u) / Real.sqrt (m u)) ^ 2 = J (x,u)^2 / m u
      rw [div_pow, Real.sq_sqrt hpos.le]
    · rw [indicator_of_not_mem (show u ∉ s from hpos)]
      change (J (x,u) / Real.sqrt (m u)) ^ 2 = 0
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hpos), div_zero, zero_pow (by decide)]
  have hrestrict : V.restrict s = (volume : Measure ℝ).restrict (I ∩ s) := by
    rw [Measure.restrict_restrict hs, inter_comm]
  obtain ⟨hrowInt, hrowBound⟩ := hrow
  have hqi : IntegrableOn (fun u => J (x,u)^2 / m u) s V := by
    unfold IntegrableOn
    rw [hrestrict]
    exact hrowInt
  have hki : Integrable (fun u => k u ^ 2) V := by
    rw [hksq]
    exact (integrable_indicator_iff hs).2 hqi
  refine ⟨(memLp_two_iff_integrable_sq hk.aestronglyMeasurable).2 hki, ?_⟩
  rw [integral_congr_ae (ae_of_all _ fun u => congrFun hksq u), integral_indicator hs, hrestrict]
  exact hrowBound

private theorem weighted_factors_mul {j m e : ℝ} (hm : 0 ≤ m)
    (hzero : m = 0 → j = 0) :
    j / Real.sqrt m * (|e| * Real.sqrt m) = j * |e| := by
  rcases hm.eq_or_lt with h | h
  · rw [hzero h.symm, zero_div, zero_mul, zero_mul]
  · calc
      _ = (j / Real.sqrt m * Real.sqrt m) * |e| := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 h).ne']

private theorem mul_integral_l2 {k b : ℝ → ℝ}
    (hk : MemLp k 2 V) (hb : MemLp b 2 V)
    (hk₀ : ∀ᵐ u ∂V, 0 ≤ k u) (hb₀ : ∀ᵐ u ∂V, 0 ≤ b u) :
    Integrable (fun u => k u * b u) V ∧
      (∫ u, k u * b u ∂V) ≤
        Real.sqrt (∫ u, k u ^ 2 ∂V) * Real.sqrt (∫ u, b u ^ 2 ∂V) := by
  have hprod : MemLp (fun u => k u * b u) 1 V := hb.mul' hk
  refine ⟨memLp_one_iff_integrable.1 hprod, ?_⟩
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (f := k) (g := b)
    Real.HolderConjugate.two_two hk₀ hb₀
    (by simpa only [ENNReal.ofReal_ofNat] using hk)
    (by simpa only [ENNReal.ofReal_ofNat] using hb)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hCS

/-- Cauchy–Schwarz on the positive-mass partners, extended across the
zero rows by the almost-everywhere identity. -/
theorem weighted_row_abs_le {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {x C E : ℝ}
    (hrow : RowIntegralBound J x C) (hzero : ∀ᵐ u ∂V, pooledRowMass J u = 0 → J (x,u) = 0)
    (hJ₀ : ∀ᵐ u ∂V, 0 ≤ J (x,u)) (hm₀ : ∀ᵐ u ∂V, 0 ≤ pooledRowMass J u)
    {e : ℝ → ℝ}
    (he : MemLp (fun u => e u * Real.sqrt (pooledRowMass J u)) 2 V)
    (hE : Real.sqrt (∫ u, (e u * Real.sqrt (pooledRowMass J u)) ^ 2 ∂V) ≤ E) :
    Integrable (fun u => J (x,u) * |e u|) V ∧
      (∫ u, J (x,u) * |e u| ∂V) ≤ Real.sqrt C * E := by
  let m := pooledRowMass J
  let k (u : ℝ) := J (x,u) / Real.sqrt (m u)
  let b (u : ℝ) := |e u| * Real.sqrt (m u)
  have hk₀ : ∀ᵐ u ∂V, 0 ≤ k u :=
    hJ₀.mono fun u hu => div_nonneg hu (Real.sqrt_nonneg _)
  have hb₀ : ∀ᵐ u ∂V, 0 ≤ b u :=
    ae_of_all _ fun u => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hbabs (u : ℝ) : b u = |e u * Real.sqrt (m u)| := by
    change |e u| * Real.sqrt (m u) = |e u * Real.sqrt (m u)|
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hb : MemLp b 2 V :=
    he.norm.ae_eq (ae_of_all _ fun u => (Real.norm_eq_abs _).trans (hbabs u).symm)
  have heq : (fun u => k u * b u) =ᵐ[V] fun u => J (x,u) * |e u| := by
    filter_upwards [hzero, hm₀] with u hz hu
    exact weighted_factors_mul hu hz
  have hbSq : (fun u => b u ^ 2) = fun u => (e u * Real.sqrt (m u)) ^ 2 := by
    funext u
    rw [hbabs, sq_abs]
  have hbE : Real.sqrt (∫ u, b u ^ 2 ∂V) ≤ E := by
    rw [integral_congr_ae (ae_of_all _ fun u => congrFun hbSq u)]
    exact hE
  obtain ⟨hk, hkE⟩ : MemLp k 2 V ∧ (∫ u, k u ^ 2 ∂V) ≤ C := row_quotient_l2 hJ hrow
  obtain ⟨hi, hCS⟩ := mul_integral_l2 hk hb hk₀ hb₀
  refine ⟨hi.congr heq, ?_⟩
  calc
    _ = ∫ u, k u * b u ∂V := integral_congr_ae heq.symm
    _ ≤ _ := hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hkE) hbE (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))

/-- The ordinary weighted fitting ball supplies the energy in (R2).
The estimate is valid for almost every local row, including for designs
with vanishing visit density on part of the probability interval. -/
theorem distant_rows_of_weighted_ball
    (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K C : ℝ} (hK : 0 ≤ K) (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K) {U : Set ℝ}
    (hR2 : ∀ᵐ x ∂V, x ∈ U → RowIntegralBound J x C)
    {F : ℝ → ℝ} (hF : ValidCDF F) {E : ℝ} (hE : weightedError (twoVisitDesign μ) F ≤ E) :
    ∀ᵐ x ∂V, x ∈ U →
      Integrable (fun u => J (x,u) * |F u - u|) V ∧
      (∫ u, J (x,u) * |F u - u| ∂V) ≤ Real.sqrt C * (Real.sqrt 2 * E) := by
  obtain ⟨he, hnorm⟩ := remote_energy_of_weighted_ball μ hJ hμ hK
    (fun p hp => (hcap p ⟨hp.1, hp.2.1⟩).2) hF hE
  have hv : (volume : Measure ℝ).restrict (Ioo 0 1) = V :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  change MemLp (fun u => (F u-u) * Real.sqrt (visitWeight J u)) 2
    (volume.restrict (Ioo 0 1)) at he
  change Real.sqrt (∫ u in Ioo (0 : ℝ) 1, ((F u-u) * Real.sqrt (visitWeight J u)) ^ 2) ≤ E at hnorm
  rw [hv] at he hnorm
  have hscale : (fun u => Real.sqrt 2 * ((F u-u) * Real.sqrt (visitWeight J u))) =ᵐ[V]
      fun u => (F u-u) * Real.sqrt (pooledRowMass J u) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [pooledRowMass_eq_two_visitWeight hsym (fun p hp => (hcap p hp).1) hu,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have he' := (he.const_mul (Real.sqrt 2)).ae_eq hscale
  have heNorm : Real.sqrt (∫ u, ((F u-u) * Real.sqrt (pooledRowMass J u)) ^ 2 ∂V) ≤
      Real.sqrt 2 * E := by
    rw [← integral_congr_ae (hscale.mono fun u hu => congrArg (fun z : ℝ => z ^ 2) hu)]
    simp_rw [mul_pow (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [integral_const_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
  have hm₀ : ∀ᵐ u ∂V, 0 ≤ pooledRowMass J u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact mul_nonneg (by norm_num)
      (setIntegral_nonneg measurableSet_Icc fun x hx => (hcap _ ⟨hx, hu⟩).1)
  filter_upwards [hR2, ae_zero_partner_rows hJ hcap, ae_restrict_mem measurableSet_Icc]
    with x hx hz hxI
  intro hxU
  have hJ₀ : ∀ᵐ u ∂V, 0 ≤ J (x,u) :=
    (ae_restrict_mem measurableSet_Icc).mono fun u hu => (hcap _ ⟨hxI, hu⟩).1
  exact weighted_row_abs_le hJ (hx hxU) hz hJ₀ hm₀ he' heNorm

/-- A nonsingular middle-score term is bounded by integrating the
absolute partner error before integrating over the local window. -/
theorem far_middle_of_integrated_rows
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {J q : ℝ × ℝ → ℝ} {e f : ℝ → ℝ} {s Δ B C R : ℝ}
    (hs : 0 < s) (hW : μ.real univ ≤ 6 * s)
    (hΔ : 0 ≤ Δ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hi : Integrable (fun p => J p * (e p.1 - f p.2) * q p) (μ.prod ν))
    (hpoint : ∀ᵐ p ∂μ.prod ν, |q p| ≤ B ∧ |e p.1| ≤ Δ ∧ J p ∈ Icc 0 C)
    (hrows : ∀ᵐ x ∂μ, Integrable (fun u => J (x,u) * |f u|) ν ∧
      (∫ u, J (x,u) * |f u| ∂ν) ≤ R) :
    |(∫ p, J p * (e p.1 - f p.2) * q p ∂μ.prod ν) / s| ≤ 6 * B * (C * Δ + R) := by
  let g : ℝ × ℝ → ℝ := fun p => J p * (e p.1 - f p.2) * q p
  have hinner : ∀ᵐ x ∂μ, (∫ u, ‖g (x,u)‖ ∂ν) ≤ B * (C * Δ + R) := by
    filter_upwards [hi.prod_right_ae, Measure.ae_ae_of_ae_prod hpoint, hrows] with x hx hp hr
    rcases hr with ⟨hJf, hrow⟩
    have hdom : ∀ᵐ u ∂ν, ‖g (x,u)‖ ≤ B * (C * Δ + J (x,u) * |f u|) := by
      filter_upwards [hp] with u hu
      obtain ⟨hq, he, hJ⟩ := hu
      rw [Real.norm_eq_abs, show g (x,u) =
        q (x,u) * (J (x,u) * e x - J (x,u) * f u) by dsimp [g]; ring, abs_mul]
      apply (mul_le_mul hq (abs_sub _ _) (abs_nonneg _) hB).trans
      simp only [abs_mul, abs_of_nonneg hJ.1]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul hJ.2 he (abs_nonneg _) hC) _) hB
    have hdomInt := ((integrable_const (μ := ν) (C * Δ)).add hJf).const_mul B
    apply (integral_mono_ae hx.norm hdomInt hdom).trans
    rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hJf, integral_const, measureReal_univ_eq_one, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hrow _) hB
  have hnorm := norm_integral_le_integral_norm (μ := μ.prod ν) g
  rw [integral_prod _ hi.norm] at hnorm
  rw [abs_div, abs_of_pos hs]
  apply (div_le_iff₀ hs).2
  calc
    _ ≤ ∫ x, ∫ u, ‖g (x,u)‖ ∂ν ∂μ := hnorm
    _ ≤ ∫ _x, B * (C * Δ + R) ∂μ :=
      integral_mono_ae hi.integral_norm_prod_left (integrable_const _) hinner
    _ = μ.real univ * (B * (C * Δ + R)) := by rw [integral_const, smul_eq_mul]
    _ ≤ (6 * s) * (B * (C * Δ + R)) := mul_le_mul_of_nonneg_right hW (by positivity)
    _ = _ := by ring

#print axioms pooledRowMass_eq_two_visitWeight
#print axioms ae_zero_partner_rows
#print axioms weighted_row_abs_le
#print axioms distant_rows_of_weighted_ball
#print axioms far_middle_of_integrated_rows

end GW.LEANFULLC
