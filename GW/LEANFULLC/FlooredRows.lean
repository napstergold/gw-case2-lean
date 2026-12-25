import GW.LEANFULLC.VisitMarginals

/-! The lower bound for the pooled visit density transfers through the
clock and controls the distant-partner integral. -/

open MeasureTheory Set

namespace GW.LEANFULLC

private abbrev unitInterval := Icc (0 : ℝ) 1

/-- The pooled floor only needs to hold almost everywhere. -/
theorem pooled_floor_quantile {a b : ℝ} {Q : ℝ ≃o ℝ} (ha : Q 0 = a) (hb : Q 1 = b)
    {f w : ℝ → ℝ} {k : ℝ × ℝ → ℝ} (hw : Continuous w)
    (hQ' : ∀ x ∈ unitInterval, HasDerivAt Q (w x) x)
    (hwEq : ∀ x ∈ unitInterval, w x = (f (Q x))⁻¹)
    {c : ℝ} (hc : 0 < c) (hfloor : ∀ x, c ≤ w x)
    (hpool : pooledFloor a b k)
    (hrows : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      IntegrableOn (fun t => k (sortVisits (t,Q u))) (Icc a b)) :
    ∃ d > (0 : ℝ), ∀ᵐ u ∂volume.restrict unitInterval,
      d ≤ pooledRowMass (reflectedQuantileDensity Q f k) u := by
  obtain ⟨d, hd, hdFloor⟩ := hpool
  refine ⟨2 * c * d, by positivity, ?_⟩
  have hphysical := ae_comp_clock ha hb hw
    (fun x hx => hQ' x (Ioo_subset_Icc_self hx)) (fun x => hc.trans_le (hfloor x)) hdFloor
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 1))]
  filter_upwards [hrows, hphysical, ae_restrict_mem measurableSet_Ioo] with u hu hp huI
  rw [pooled_row_clock ha hb hQ' (fun x hx => ⟨hwEq x hx, hc.le.trans (hfloor x)⟩) huI hu]
  have h₁ : 2 * c ≤ 2 * w u := mul_le_mul_of_nonneg_left (hfloor u) (by norm_num)
  exact mul_le_mul h₁ hp hd.le (mul_nonneg (by norm_num) (hc.le.trans (hfloor u)))

/-- A bounded density and an almost-everywhere floor on its pooled rows
imply (R2) uniformly over the entire probability interval. -/
theorem integrated_row_control_of_floor {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {B d : ℝ} (hd : 0 < d) (hB : ∀ p ∈ unitInterval ×ˢ unitInterval, |J p| ≤ B)
    (hf : ∀ᵐ u ∂volume.restrict unitInterval, d ≤ pooledRowMass J u)
    {x : ℝ} (hx : x ∈ unitInterval) :
    RowIntegralBound J x (B^2 / d) := by
  let s := unitInterval ∩ {u | 0 < pooledRowMass J u}
  let q (u : ℝ) := J (x,u)^2 / pooledRowMass J u
  have hm : Measurable (pooledRowMass J) := by
    unfold pooledRowMass
    exact measurable_const.mul (hJ.stronglyMeasurable.integral_prod_left').measurable
  have hs : MeasurableSet s := measurableSet_Icc.inter (measurableSet_lt measurable_const hm)
  have hq : Measurable q :=
    ((hJ.comp (measurable_const.prodMk measurable_id)).pow_const 2).div hm
  have hb (u : ℝ) (hu : u ∈ unitInterval) (hd' : d ≤ pooledRowMass J u) : q u ≤ B^2 / d := by
    have h := hB (x,u) ⟨hx, hu⟩
    have hsq : J (x,u)^2 ≤ B^2 := by
      calc
        _ = |J (x,u)| ^ 2 := (sq_abs _).symm
        _ ≤ B^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    exact div_le_div₀ (sq_nonneg _) hsq hd hd'
  have hbound : ∀ᵐ u ∂volume.restrict s, ‖q u‖ ≤ B^2 / d := by
    filter_upwards [hf.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
      ae_restrict_mem hs] with u hd' hu
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hd.le.trans hd'))]
    exact hb u hu.1 hd'
  have hsvol : volume s ≤ 1 :=
    (measure_mono inter_subset_left : volume s ≤ volume unitInterval).trans_eq (by simp [unitInterval])
  have hfin : volume s < ⊤ := hsvol.trans_lt ENNReal.one_lt_top
  have hconst : IntegrableOn (fun _ : ℝ => B^2 / d) s := integrableOn_const.2 (Or.inr hfin)
  have hqi : IntegrableOn q s := hconst.mono' hq.aestronglyMeasurable hbound
  refine ⟨hqi, ?_⟩
  calc
    _ ≤ ∫ _ in s, B^2 / d := integral_mono_ae hqi hconst
      (hbound.mono fun _ hu => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hu))
    _ = (B^2 / d) * volume.real s := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ B^2 / d := mul_le_of_le_one_right (by positivity) (by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hsvol)

#print axioms pooled_floor_quantile
#print axioms integrated_row_control_of_floor

end GW.LEANFULLC
