import GW.LEANFULLC.RowControl
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.MetricSpace.Holder

/-! The translation and row bounds (R1) and (R2) on the probability square. -/

open MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

private abbrev unitInterval := Icc (0 : ℝ) 1

/-- Twice the mass of the row of the symmetric density. -/
noncomputable def pooledRowMass (J : ℝ × ℝ → ℝ) (u : ℝ) : ℝ :=
  2 * ∫ t in unitInterval, J (t,u)

/-- The real-integral form of (R2) includes finiteness of the integral. -/
def RowIntegralBound (J : ℝ × ℝ → ℝ) (x C : ℝ) : Prop :=
  let s := unitInterval ∩ {u | 0 < pooledRowMass J u}
  let q := fun u => J (x,u)^2 / pooledRowMass J u
  IntegrableOn q s ∧ (∫ u in s, q u) ≤ C

/-- A symmetric Lipschitz density satisfies (R2) at each point of the
unit interval, including when some partner rows have zero mass. -/
theorem integrated_row_control_of_lipschitz {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {L : ℝ≥0} (hLip : LipschitzOnWith L J (unitInterval ×ˢ unitInterval))
    (hnonneg : ∀ p ∈ unitInterval ×ˢ unitInterval, 0 ≤ J p)
    {K : ℝ} (hK : 0 < K) (hcap : ∀ p ∈ unitInterval ×ˢ unitInterval, J p ≤ K)
    (hLK : (L : ℝ) ≤ K) {x : ℝ} (hx : x ∈ unitInterval) :
    RowIntegralBound J x (2 * K) := by
  let s := unitInterval ∩ {u | 0 < pooledRowMass J u}
  let q (u : ℝ) := J (x,u) ^ 2 / pooledRowMass J u
  have hmass : Measurable (pooledRowMass J) := by
    unfold pooledRowMass
    exact measurable_const.mul (hJ.stronglyMeasurable.integral_prod_left').measurable
  have hs : MeasurableSet s := measurableSet_Icc.inter (measurableSet_lt measurable_const hmass)
  have hq : Measurable q :=
    ((hJ.comp (measurable_const.prodMk measurable_id)).pow_const 2).div hmass
  have hqbound (u : ℝ) (hu : u ∈ s) : ‖q u‖ ≤ 2 * K := by
    have hu' : u ∈ unitInterval := hu.1
    have hrow : LipschitzOnWith L (fun t => J (t,u)) unitInterval := by
      simpa only [mul_one] using hLip.comp (LipschitzWith.prodMk_right u).lipschitzOnWith
        (fun t ht => ⟨ht, hu'⟩ : MapsTo (fun t => (t,u)) unitInterval (unitInterval ×ˢ unitInterval))
    have hint : IntegrableOn (fun t => J (t,u)) unitInterval :=
      hrow.continuousOn.integrableOn_compact isCompact_Icc
    have hnon (t : ℝ) (ht : t ∈ unitInterval) : 0 ≤ J (t,u) := hnonneg _ ⟨ht, hu'⟩
    have hsec (t : ℝ) (ht : t ∈ unitInterval) : |J (t,u) - J (x,u)| ≤ K * |t - x| := by
      have h := hrow.dist_le_mul t ht x hx
      rw [Real.dist_eq, Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_right hLK (abs_nonneg _))
    have hmu : 0 < pooledRowMass J u := hu.2
    unfold q
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hmu.le)]
    exact lipschitz_row_R2_integrand_le hx hK hint hnon (hcap _ ⟨hx, hu'⟩) hsec
  have hunit : volume unitInterval = 1 := by simp [unitInterval, Real.volume_Icc]
  have hvol : volume s ≤ 1 := (measure_mono inter_subset_left : volume s ≤ volume unitInterval).trans_eq hunit
  have hfin : volume s < ⊤ := hvol.trans_lt ENNReal.one_lt_top
  have hconst : IntegrableOn (fun _ : ℝ => 2 * K) s := integrableOn_const.2 (Or.inr hfin)
  have hqint : IntegrableOn q s := hconst.mono' hq.aestronglyMeasurable
    ((ae_restrict_mem hs).mono fun u hu => hqbound u hu)
  refine ⟨hqint, ?_⟩
  calc
    _ ≤ ∫ _ in s, 2 * K :=
      setIntegral_mono_on hqint hconst hs fun u hu => (le_abs_self _).trans (hqbound u hu)
    _ = (2 * K) * volume.real s := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * K := mul_le_of_le_one_right (by positivity) (by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hvol)

/-- Global Hölder control of the symmetric density gives (R1) by
integrating its pointwise modulus over the shifted rectangle. -/
theorem integrated_shift_control_of_holder {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {C γ : ℝ≥0} (hreg : HolderOnWith C γ J (unitInterval ×ˢ unitInterval))
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (∫ x in Icc (0 : ℝ) (1 - t), ∫ v in unitInterval,
      |J (x+t,v) - J (x,v)|) ≤ (C : ℝ) * t ^ (γ : ℝ) := by
  let s := Icc (0 : ℝ) (1 - t) ×ˢ unitInterval
  let q (p : ℝ × ℝ) := |J (p.1+t,p.2) - J p|
  let B := (C : ℝ) * t ^ (γ : ℝ)
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  have hs : MeasurableSet s := measurableSet_Icc.prod measurableSet_Icc
  have hq : Measurable q :=
    continuous_abs.measurable.comp ((hJ.comp ((measurable_fst.add_const t).prodMk measurable_snd)).sub hJ)
  have hbound (p : ℝ × ℝ) (hp : p ∈ s) : q p ≤ B := by
    rcases p with ⟨x, v⟩
    have hx : x ∈ Icc (0 : ℝ) (1 - t) := hp.1
    have hp₁ : (x,v) ∈ unitInterval ×ˢ unitInterval := ⟨⟨hx.1, by linarith [hx.2]⟩, hp.2⟩
    have hx' : x + t ∈ unitInterval := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hp₂ : (x+t,v) ∈ unitInterval ×ˢ unitInterval := ⟨hx', hp.2⟩
    have h := hreg.dist_le hp₂ hp₁
    simpa [q, B, dist_prod_same_right, Real.dist_eq, abs_of_pos ht] using h
  have hμs : μ s = ENNReal.ofReal (1 - t) := by
    change (volume.prod volume) (Icc (0 : ℝ) (1 - t) ×ˢ unitInterval) = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    simp
  have hfin : μ s < ⊤ := by rw [hμs]; exact ENNReal.ofReal_lt_top
  have hconst : IntegrableOn (fun _ : ℝ × ℝ => B) s μ := integrableOn_const.2 (Or.inr hfin)
  have hqint : IntegrableOn q s μ := hconst.mono' hq.aestronglyMeasurable
    ((ae_restrict_mem hs).mono fun p hp => by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact hbound p hp)
  rw [← setIntegral_prod q hqint]
  calc
    _ ≤ ∫ _ in s, B ∂μ := setIntegral_mono_on hqint hconst hs hbound
    _ = B * (1 - t) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def, hμs,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht'.le)]
    _ ≤ B := mul_le_of_le_one_right (by dsimp [B]; positivity) (by linarith)

#print axioms integrated_row_control_of_lipschitz
#print axioms integrated_shift_control_of_holder

end GW.LEANFULLC
