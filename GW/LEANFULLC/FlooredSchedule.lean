import GW.LEANFULLC.MarginalVersion
import GW.LEANFULLC.VisitRepresentative

/-! Quantile schedule bounds shared by the two positive-floor cases in S6.3. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GW.LEANFULLC

open LEANG1

private abbrev unitInterval := Icc (0 : ℝ) 1
private abbrev square := unitInterval ×ˢ unitInterval

/-- Use a measurable visit representative and the continuous extension of the
clock density. This gives the exact schedule law and (R2), as well as the
pointwise density formula on the whole probability square. -/
theorem floored_schedule_clock {a b target : ℝ} (ht : target ∈ Ioo a b)
    {f : ℝ → ℝ} {k k' : ℝ × ℝ → ℝ} {c : ℝ≥0}
    (hf : ContinuousOn f (Icc a b)) (hc : 0 < c) (hfloor : ∀ x ∈ Icc a b, (c : ℝ) ≤ f x)
    (hpool : pooledFloor a b k) (hversion : k' =ᵐ[volume.restrict (orderedTriangle a b)] k)
    (hk' : Measurable k') {B : ℝ} (hcap : ∀ p, 0 ≤ k' p ∧ k' p ≤ B)
    (hdiag : k' (target,target) = k (target,target))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure (originalDesign a b k)]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f)) :
    let μ := compactScheduleLaw a b k (cdf ν)
    let y := cdf ν target
    IsProbabilityMeasure μ ∧ y ∈ Ioo 0 1 ∧
    ∃ (Q : ℝ ≃o ℝ) (w : ℝ → ℝ) (J : ℝ × ℝ → ℝ) (K : ℝ),
      LipschitzWith c⁻¹ Q ∧ Q 0 = a ∧ Q 1 = b ∧ MapsTo Q unitInterval (Icc a b) ∧
      Continuous w ∧ (∃ d > (0 : ℝ), ∀ x, d ≤ w x) ∧
      (∀ x, HasDerivAt Q (w x) x) ∧ (∀ x ∈ unitInterval, w x = (f (Q x))⁻¹) ∧
      Measurable J ∧ EqOn J (reflectedQuantileDensity Q f k') square ∧ 0 < K ∧
      (∀ p ∈ square, 0 ≤ J p ∧ J p ≤ K) ∧
      (∀ x u, J (x,u) = J (u,x)) ∧ μ.map visitPair = originalDesign 0 1 J ∧
      J (y,y) = k (target,target) / f target ^ 2 ∧
      ∀ x ∈ unitInterval, RowIntegralBound J x K := by
  intro μ y
  obtain ⟨e, g, M, he, ha, hb, hg, hgf, hgBounds, _, hInv, _, hQLip⟩ :=
    continuous_compact_clock (ht.1.trans ht.2) hf hc hfloor ν hν
  let Q := e.symm
  have ha' : Q 0 = a := e.symm_apply_eq.mpr ha.symm
  have hb' : Q 1 = b := e.symm_apply_eq.mpr hb.symm
  have hQmap : MapsTo Q unitInterval (Icc a b) := by
    intro x hx
    exact ⟨ha' ▸ Q.monotone hx.1, hb' ▸ Q.monotone hx.2⟩
  have hpos (x : ℝ) (hx : x ∈ Icc a b) : 0 < f x :=
    (NNReal.coe_pos.mpr hc).trans_le (hfloor x hx)
  have hdesign : originalDesign a b k' = originalDesign a b k :=
    withDensity_congr_ae (hversion.fun_comp ENNReal.ofReal)
  haveI : IsProbabilityMeasure (originalDesign a b k') := by rw [hdesign]; infer_instance
  obtain ⟨hpair, _, hprob, hy, hd, _⟩ := clock_schedule_transport ht hf hpos ν hν k' e he ha hb
  rw [hdiag] at hd
  have hsched : compactScheduleLaw a b k' (cdf ν) = μ := by
    unfold compactScheduleLaw
    rw [hdesign]
    rfl
  rw [hsched] at hpair hprob
  let w (x : ℝ) := (g (Q x))⁻¹
  let J := reflectedQuantileDensity Q g k'
  have hgPos (x : ℝ) : 0 < g x := (NNReal.coe_pos.mpr hc).trans_le (hgBounds x).1
  have hw : Continuous w := (hg.comp Q.continuous).inv₀ fun x => (hgPos (Q x)).ne'
  have hwFloor (x : ℝ) : (M : ℝ)⁻¹ ≤ w x :=
    (inv_le_inv₀ ((hgPos (Q x)).trans_le (hgBounds (Q x)).2) (hgPos (Q x))).mpr
      (hgBounds (Q x)).2
  have hwCap (x : ℝ) : w x ≤ (c : ℝ)⁻¹ :=
    (inv_le_inv₀ (hgPos (Q x)) (NNReal.coe_pos.mpr hc)).mpr (hgBounds (Q x)).1
  have hwNonneg (x : ℝ) : 0 ≤ w x := inv_nonneg.mpr (hgPos (Q x)).le
  have hJ : Measurable J :=
    (hk'.comp (lipschitzWith_sortVisits.continuous.measurable.comp
      (Q.continuous.measurable.prodMap Q.continuous.measurable))).mul
      ((hw.measurable.comp measurable_fst).mul (hw.measurable.comp measurable_snd))
  have hEq : EqOn J (reflectedQuantileDensity Q f k') square := by
    intro p hp
    simp only [J, reflectedQuantileDensity, hgf (hQmap hp.1), hgf (hQmap hp.2)]
  have hD (p : ℝ × ℝ) (hp : p ∈ square) (hord : p.1 ≤ p.2) :
      J p = quantileDensity Q f k' p :=
    (hEq hp).trans (reflectedQuantileDensity_eq_ordered Q.monotone hord)
  have hLaw : originalDesign 0 1 (quantileDensity Q f k') = originalDesign 0 1 J := by
    have hs : MeasurableSet (orderedTriangle 0 1) :=
      (measurable_fst measurableSet_Ioo).inter
        ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hs] with p hp
    simp only [comp_apply, hD p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1⟩ hp.2.2.le]
  let B' := B * ((c : ℝ)⁻¹ * (c : ℝ)⁻¹)
  have hJbound (p : ℝ × ℝ) : 0 ≤ J p ∧ J p ≤ B' := by
    have hp := hcap (sortVisits (Prod.map Q Q p))
    change 0 ≤ _ * (w p.1 * w p.2) ∧ _ * (w p.1 * w p.2) ≤ B'
    exact ⟨mul_nonneg hp.1 (mul_nonneg (hwNonneg _) (hwNonneg _)),
      mul_le_mul hp.2 (mul_le_mul (hwCap _) (hwCap _) (hwNonneg _) (by positivity))
        (mul_nonneg (hwNonneg _) (hwNonneg _)) (hp.1.trans hp.2)⟩
  have hwFloorPos : 0 < (M : ℝ)⁻¹ := inv_pos.mpr ((hgPos a).trans_le (hgBounds a).2)
  have hwEq (x : ℝ) (hx : x ∈ unitInterval) : w x = (f (Q x))⁻¹ := by
    dsimp only [w]
    rw [hgf (hQmap hx)]
  obtain ⟨d, hdPos, hdFloor⟩ := quantile_floor_of_measurable_version ha' hb' hw
    (fun x _ => hInv x) (fun _ _ => rfl) hwFloorPos hwFloor
    hpool hversion.symm hk' (fun p => by simpa only [abs_of_nonneg (hcap p).1] using (hcap p).2)
  let K := max 1 (max B' (B'^2/d))
  refine ⟨hprob, hy, Q, w, J, K, hQLip, ha', hb', hQmap, hw, ⟨_, hwFloorPos, hwFloor⟩, hInv, hwEq,
    hJ, hEq, zero_lt_one.trans_le (le_max_left _ _),
    fun p _ => ⟨(hJbound p).1, (hJbound p).2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩,
    reflectedQuantileDensity_symmetric Q g k', hpair.trans hLaw,
    (hD (y,y) ⟨Ioo_subset_Icc_self hy, Ioo_subset_Icc_self hy⟩ le_rfl).trans hd, ?_⟩
  intro x hx
  obtain ⟨hint, hbound⟩ := integrated_row_control_of_floor hJ hdPos
    (fun p _ => by simpa only [abs_of_nonneg (hJbound p).1] using (hJbound p).2) hdFloor hx
  exact ⟨hint, hbound.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

#print axioms floored_schedule_clock

end GW.LEANFULLC
