import GW.LEANINT9.WeakScore
import GW.LEANANCH.Equation

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANANCH2

open LEANG1 LEANMIX LEANANC LEANQR LEANUNIF LEANPEEL2 LEANJ4A LEANFBALL

open private ordered_mem ordered_dist from GW.LEANUNIF.Energy

noncomputable section

private abbrev I := Icc (0 : ℝ) 1

/-- The Lebesgue row mass of the symmetrized adjacent density equals the
two-visit marginal density used by the finite-row fitting ball. -/
theorem visit_weight_eq_mass {J : ℝ × ℝ → ℝ} (hJ₀ : ∀ p, 0 ≤ J p) (x : ℝ) :
    visitWeight J x = ∫ v, symmetricRow J x v ∂LEANANC.rowMeasure := by
  have heq : (volume : Measure ℝ).restrict (Ioo 0 1) = LEANANC.rowMeasure :=
    Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0:ℝ) 1 =ᵐ[volume] I)
  unfold visitWeight
  rw [heq]
  apply integral_congr_ae
  exact ae_of_all _ fun v => max_eq_right (hJ₀ (min x v, max x v))

/-- The anchor can take its weighted energy directly from the compact fitting ball. -/
theorem anchor_energy_of_fitting
    (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hJ₀ : ∀ p, 0 ≤ J p) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : 0 ≤ K) (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    {F : ℝ → ℝ} (hF : ValidCDF F) {E : ℝ}
    (hE : weightedError (twoVisitDesign μ) F ≤ E) :
    let m := fun x => ∫ v, symmetricRow J x v ∂LEANANC.rowMeasure
    MemLp (fun x => (F x-x) * Real.sqrt (m x)) 2 LEANANC.rowMeasure ∧
      Real.sqrt (∫ x, ((F x-x) * Real.sqrt (m x))^2 ∂LEANANC.rowMeasure) ≤ E := by
  have heq : (volume : Measure ℝ).restrict (Ioo 0 1) = LEANANC.rowMeasure :=
    Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0:ℝ) 1 =ᵐ[volume] I)
  have h := remote_energy_of_weighted_ball μ hJ hμ hK hcap hF hE
  simpa only [visit_weight_eq_mass hJ₀, heq] using h

/-- Square-root domination on the whole closed square, including its
diagonal and the endpoints. A zero row therefore vanishes pointwise. -/
theorem compact_row_sqrt_bound {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hJ₀ : ∀ p, 0 ≤ J p) {K : ℝ} (hK : 0 < K)
    (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p - J q| ≤ K * dist p q)
    {x v : ℝ} (hx : x ∈ I) (hv : v ∈ I) :
    symmetricRow J x v ≤ Real.sqrt (4*K) * Real.sqrt (visitWeight J x) := by
  let f := symmetricRow J x
  have hf : Measurable f :=
    hJ.comp ((measurable_const.min measurable_id).prodMk (measurable_const.max measurable_id))
  have hrow := row_height_sq_le_mass hf hv hK
    (fun t _ => hJ₀ (min x t,max x t))
    (fun t ht => hcap _ (ordered_mem hx ht))
    (fun t ht => (hLip _ (ordered_mem hx ht) _ (ordered_mem hx hv)).trans
      (mul_le_mul_of_nonneg_left (ordered_dist x t v) hK.le))
  change (f v)^2 ≤ 4*K * (∫ t, f t ∂LEANANC.rowMeasure) at hrow
  rw [← visit_weight_eq_mass hJ₀] at hrow
  have h := Real.sqrt_le_sqrt hrow
  rw [Real.sqrt_sq (show 0 ≤ f v from hJ₀ _), Real.sqrt_mul (by positivity : 0 ≤ 4*K)] at h
  exact h

/-- For two visits the two tail marginals are the opposite parts of the
adjacent row. Its regularized multiplication coefficient lies in [0,m]. -/
theorem compact_beta_bounds {S : ℝ → ℝ → ℝ} {x : ℝ}
    (hx : x ∈ I) (hS : Integrable (S x) LEANANC.rowMeasure)
    (hS₀ : ∀ v ∈ I, 0 ≤ S x v) :
    0 ≤ anchorBeta S (upperMass S) (lowerMass S) x ∧
      anchorBeta S (upperMass S) (lowerMass S) x ≤ ∫ v, S x v ∂LEANANC.rowMeasure := by
  have hL := hS.indicator (measurableSet_Iio (a := x))
  have hU := hS.indicator (measurableSet_Ioi (a := x))
  have hLa : 0 ≤ lowerMass S x := integral_nonneg_of_ae (ae_mem_interval.mono fun v hv =>
    (by
      by_cases h : v < x
      · simpa [h] using hS₀ v hv
      · simp [indicator_of_not_mem (show v ∉ Iio x from h)]))
  have hUa : 0 ≤ upperMass S x := integral_nonneg_of_ae (ae_mem_interval.mono fun v hv =>
    (by
      by_cases h : x < v
      · simpa [h] using hS₀ v hv
      · simp [indicator_of_not_mem (show v ∉ Ioi x from h)]))
  constructor
  · unfold anchorBeta
    exact add_nonneg (add_nonneg (mul_nonneg hx.1 hUa) (mul_nonneg (sub_nonneg.mpr hx.2) hLa))
      (integral_nonneg_of_ae (ae_mem_interval.mono fun v hv => mul_nonneg (hS₀ v hv) (abs_nonneg _)))
  · have hmul : Integrable (fun v => S x v * |x-v|) LEANANC.rowMeasure :=
    hS.norm.mono' (hS.aestronglyMeasurable.mul
      (continuous_const.sub continuous_id).abs.aestronglyMeasurable)
      (ae_mem_interval.mono fun v hv => by
        have ha : |x-v| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hv.2], by linarith [hx.2,hv.1]⟩
        rw [norm_mul, Real.norm_eq_abs |x-v|, abs_abs]
        exact mul_le_of_le_one_right (norm_nonneg _) ha)
    unfold anchorBeta
    change x * (∫ v, (Ioi x).indicator (S x) v ∂LEANANC.rowMeasure) +
      (1-x) * (∫ v, (Iio x).indicator (S x) v ∂LEANANC.rowMeasure) + _ ≤ _
    have hUL : Integrable (fun v => x * (Ioi x).indicator (S x) v +
        (1-x) * (Iio x).indicator (S x) v) LEANANC.rowMeasure :=
      (hU.const_mul x).add (hL.const_mul (1-x))
    have hm : Integrable (fun v => (x * (Ioi x).indicator (S x) v +
        (1-x) * (Iio x).indicator (S x) v) + S x v * |x-v|) LEANANC.rowMeasure :=
      hUL.add hmul
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hU.const_mul x) (hL.const_mul (1-x)), ← integral_add hUL hmul]
    apply integral_mono_ae hm hS
    filter_upwards [ae_mem_interval] with v hv
    rcases lt_trichotomy x v with h | rfl | h
    · simp only [Pi.add_apply, mem_Ioi.mpr h, indicator_of_mem, indicator_of_not_mem
        (show v ∉ Iio x from not_lt_of_ge h.le), mul_zero, add_zero, abs_of_neg (sub_neg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (hS₀ v hv)]
    · simp [hS₀ x hv]
    · simp only [Pi.add_apply, mem_Iio.mpr h, indicator_of_mem, indicator_of_not_mem
        (show v ∉ Ioi x from not_lt_of_ge h.le), mul_zero, zero_add, abs_of_pos (sub_pos.mpr h)]
      nlinarith [mul_nonneg hv.1 (hS₀ v hv)]

#print axioms visit_weight_eq_mass
#print axioms anchor_energy_of_fitting
#print axioms compact_row_sqrt_bound
#print axioms compact_beta_bounds

end
end GW.LEANANCH2
