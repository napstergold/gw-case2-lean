import GW.LEANFULLA.Information
import GW.LEANFULLA.ScoreBound
import GW.LEANANC.Identities
import GW.LEANQR.Tilt

/-! Collect the coefficient of each visit in the linearized cell score.
The two tail intensities enter independently of the adjacent-pair kernel. -/

open Filter Function MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANK1B
open LEANG1 (orderedTriangle originalDesign)
open LEANANC (infoOnProduct)
open LEANQR (symmetricRow)

open private dividedDifference_bound dividedDifference_measurable from GW.LEANK1B.WeakScore

private abbrev I := Icc (0 : ℝ) 1
private abbrev U := Ioo (0 : ℝ) 1
private abbrev V := LEANANC.rowMeasure
private abbrev T := orderedTriangle 0 1

private theorem measurableSet_triangle : MeasurableSet T :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))

private theorem ae_open_unit : ∀ᵐ x ∂V, x ∈ U := by
  rw [show V = volume.restrict U from (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm]
  exact ae_restrict_mem measurableSet_Ioo

private theorem triangle_restrict : (V.prod V).restrict T = (volume : Measure (ℝ × ℝ)).restrict T := by
  change ((volume.restrict I).prod (volume.restrict I)).restrict T = _
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.restrict_restrict measurableSet_triangle,
    inter_eq_left.mpr (show T ⊆ I ×ˢ I from fun _ h => ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1⟩)]

private theorem integrable_of_abs_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ᵐ x ∂ν, |f x| ≤ M) : Integrable f ν :=
  (integrable_const M).mono' hf.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hM)

private theorem integral_tailDensity {s : ℝ → ℝ} (hs : Measurable s)
    (hs₀ : ∀ x ∈ U, 0 ≤ s x) (f : ℝ → ℝ) :
    (∫ x, f x ∂tailDensity s) = ∫ x, s x * f x ∂V := by
  have hm : Measurable (ENNReal.ofReal ∘ s) := hs.ennreal_ofReal
  rw [tailDensity, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : volume.restrict U = V := Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [heq]
  apply integral_congr_ae
  filter_upwards [ae_open_unit] with x hx
  rw [Function.comp_apply, ENNReal.toReal_ofReal (hs₀ x hx), smul_eq_mul]

set_option maxHeartbeats 1000000 in
/-- The mixed signed weak-score pairing equals the information operator
paired with the fit error, with its true first and last visit densities. -/
theorem mixed_signed_fubini (μ : Design) [IsFiniteMeasure (cellBase μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hs₀ : Measurable s₀) (hs₁ : Measurable s₁) (hJ : Measurable J)
    {K : ℝ} (hK : 0 ≤ K) (h₀ : ∀ x ∈ U, s₀ x ∈ Icc 0 K)
    (h₁ : ∀ x ∈ U, s₁ x ∈ Icc 0 K) (hJb : ∀ p ∈ T, J p ∈ Icc 0 K)
    {F u : ℝ → ℝ} (hF : ValidCDF F)
    (hφ : ContDiff ℝ 1 (fun x => GW.q x * u x))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x ∈ I, |deriv (fun y => GW.q y * u y) x| ≤ C) :
    let S := symmetricRow J
    let e (x : ℝ) := F x - x
    Integrable (fun x => e x * infoOnProduct S s₀ s₁ u x) V ∧
      (∫ c, (density F c - density id c) *
        weakScore (dividedDifference (deriv (fun x => GW.q x * u x))) id c ∂cellBase μ) =
      ∫ x, e x * infoOnProduct S s₀ s₁ u x ∂V := by
  let S := symmetricRow J
  let e (x : ℝ) := F x - x
  let φ (x : ℝ) := GW.q x * u x
  let g := deriv φ
  let d := dividedDifference g
  let qm (x : ℝ) := ∫ v, S x v * ((φ x - φ v) / |x-v|) ∂V
  let A : ℝ × ℝ → ℝ := T.indicator (fun p => J p * (-(e p.1) * d p.1 p.2))
  let B : ℝ × ℝ → ℝ := T.indicator (fun p => J p * (e p.2 * d p.1 p.2))
  let H (p : ℝ × ℝ) := A p + B p.swap
  let L (x : ℝ) := s₀ x * (e x * d 0 x)
  let R (x : ℝ) := s₁ x * (-(e x) * d x 1)
  change Integrable (fun x => e x * infoOnProduct S s₀ s₁ u x) V ∧
    (∫ c, (density F c - density id c) * weakScore d id c ∂cellBase μ) = _
  letI : IsFiniteMeasure V := Real.isFiniteMeasure_restrict_Icc 0 1
  have hg : Continuous g := hφ.continuous_deriv (by norm_num)
  have hd : Measurable (fun p : ℝ × ℝ => d p.1 p.2) := dividedDifference_measurable hg
  have hdb {a b : ℝ} (ha : a ∈ I) (hb' : b ∈ I) : |d a b| ≤ C :=
    dividedDifference_bound hb ha hb'
  have he : Measurable e := hF.1.measurable.sub measurable_id
  have hbe {x : ℝ} (hx : x ∈ U) : |e x| ≤ 1 := by
    obtain ⟨h₀,h₁⟩ := hF.2 x hx
    exact abs_le.mpr ⟨by dsimp [e]; linarith [hx.2], by dsimp [e]; linarith [hx.1]⟩
  have hm {k x z : ℝ} (hk : k ∈ Icc 0 K) (hx : x ∈ U) (hz : |z| ≤ C) :
      |k * (e x * z)| ≤ K*C := by
    rw [abs_mul, abs_mul, abs_of_nonneg hk.1]
    have hez := mul_le_mul (hbe hx) hz (abs_nonneg z) zero_le_one
    rw [one_mul] at hez
    exact mul_le_mul hk.2 hez (by positivity) hK
  have hAm : Measurable A :=
    (hJ.mul (((he.comp measurable_fst).neg).mul hd)).indicator measurableSet_triangle
  have hBm : Measurable B :=
    (hJ.mul ((he.comp measurable_snd).mul hd)).indicator measurableSet_triangle
  have hAi : Integrable A (V.prod V) := integrable_of_abs_le hAm (M := K*C) (ae_of_all _ fun p => by
    by_cases hp : p ∈ T
    · simp only [A, indicator_of_mem hp, neg_mul, mul_neg, abs_neg]
      exact hm (hJb p hp) hp.1 (hdb (Ioo_subset_Icc_self hp.1) (Ioo_subset_Icc_self hp.2.1))
    · simp [A, hp, mul_nonneg hK hC])
  have hBi : Integrable B (V.prod V) := integrable_of_abs_le hBm (M := K*C) (ae_of_all _ fun p => by
    by_cases hp : p ∈ T
    · simp only [B, indicator_of_mem hp]
      exact hm (hJb p hp) hp.2.1 (hdb (Ioo_subset_Icc_self hp.1) (Ioo_subset_Icc_self hp.2.1))
    · simp [B, hp, mul_nonneg hK hC])
  have hHi : Integrable H (V.prod V) := hAi.add'' hBi.swap
  have hLi : Integrable L V := by
    apply integrable_of_abs_le (hs₀.mul (he.mul (hd.comp (measurable_const.prodMk measurable_id))))
    exact ae_open_unit.mono fun x hx => hm (h₀ x hx) hx
      (hdb (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hx))
  have hRi : Integrable R V := by
    apply integrable_of_abs_le (hs₁.mul (he.neg.mul (hd.comp (measurable_id.prodMk measurable_const))))
    filter_upwards [ae_open_unit] with x hx
    change |s₁ x * (-(e x) * d x 1)| ≤ K*C
    rw [neg_mul, mul_neg, abs_neg]
    exact hm (h₁ x hx) hx (hdb (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr zero_le_one))
  have hsec {a b : ℝ} (ha : a ∈ I) (hb' : b ∈ I) :
      φ b - φ a = (b - a) * d a b :=
    dividedDifference_secant hg (fun x _ => (hφ.differentiable (by norm_num) x).hasDerivAt) ha hb'
  have htail₀ {x : ℝ} (hx : x ∈ U) : d 0 x = (1-x)*u x := by
    have hh := hsec (a := 0) (b := x) (by simp) (Ioo_subset_Icc_self hx)
    simp [φ, GW.q] at hh
    exact (mul_left_cancel₀ hx.1.ne' (by linarith only [hh])).symm
  have htail₁ {x : ℝ} (hx : x ∈ U) : -d x 1 = x*u x := by
    have hh := hsec (a := x) (b := 1) (Ioo_subset_Icc_self hx) (by simp)
    simp [φ, GW.q] at hh
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx.2.ne')
    linear_combination hh
  have hslice : ∀ᵐ x ∂V, (∫ v, H (x,v) ∂V) = e x * qm x := by
    filter_upwards [ae_open_unit] with x hx
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_open_unit] with v hv
    have hquot : (φ x - φ v) / |x-v| =
        if x < v then -d x v else if v < x then d v x else 0 := by
      rcases lt_trichotomy x v with hh | rfl | hh
      · rw [if_pos hh, abs_of_neg (sub_neg.mpr hh), show φ x - φ v = -(φ v - φ x) by ring,
          hsec (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv)]
        field_simp [sub_ne_zero.mpr hh.ne']
        ring
      · simp
      · rw [if_neg (not_lt_of_ge hh.le), if_pos hh, abs_of_pos (sub_pos.mpr hh),
          hsec (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hx)]
        exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hh.ne')
    rw [hquot]
    rcases lt_trichotomy x v with hh | rfl | hh
    · simp [H, A, B, show (x,v) ∈ T from ⟨hx,hv,hh⟩,
        show (v,x) ∉ T from fun h => (not_lt_of_ge hh.le) h.2.2, hh,
        S, symmetricRow, min_eq_left hh.le, max_eq_right hh.le]
      ring
    · simp [H, A, B, orderedTriangle]
    · simp [H, A, B, show (v,x) ∈ T from ⟨hv,hx,hh⟩,
        show (x,v) ∉ T from fun h => (not_lt_of_ge hh.le) h.2.2, hh,
        not_lt_of_ge hh.le, S, symmetricRow, min_eq_right hh.le, max_eq_left hh.le]
      ring
  have hrow : Integrable (fun x => e x * qm x) V := hHi.integral_prod_left.congr hslice
  have hall : ∀ᵐ x ∂V, L x + R x + e x * qm x = e x * infoOnProduct S s₀ s₁ u x := by
    filter_upwards [ae_open_unit] with x hx
    have h := htail₁ hx
    dsimp only [L, R, infoOnProduct, qm, φ, V] at *
    rw [htail₀ hx]
    linear_combination s₁ x * e x * h
  have hpair : (∫ p, (e p.2 - e p.1) * d p.1 p.2 ∂originalDesign 0 1 J) =
      ∫ x, e x * qm x ∂V := by
    have hmJ : Measurable (ENNReal.ofReal ∘ J) := hJ.ennreal_ofReal
    rw [originalDesign, integral_withDensity_eq_integral_toReal_smul hmJ
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← triangle_restrict]
    calc
      _ = ∫ p, (A p + B p) ∂V.prod V := by
        rw [← integral_indicator measurableSet_triangle]
        apply integral_congr_ae (ae_of_all _ fun p => ?_)
        by_cases hp : p ∈ T
        · simp [A,B,hp, ENNReal.toReal_ofReal (hJb p hp).1, smul_eq_mul]
          ring
        · simp [A,B,hp]
      _ = ∫ p, H p ∂V.prod V := by
        rw [integral_add hAi hBi, integral_add hAi (show Integrable (fun p => B p.swap) _ from hBi.swap)]
        rw [integral_prod_swap]
      _ = _ := (integral_prod H hHi).trans (integral_congr_ae hslice)
  refine ⟨((hLi.add'' hRi).add'' hrow).congr hall, ?_⟩
  rw [mixed_signed_cell_pairing μ hbase hF validCDF_id hd (fun _ ha _ hb => hdb ha hb),
    integral_tailDensity hs₀ (fun x hx => (h₀ x hx).1),
    integral_tailDensity hs₁ (fun x hx => (h₁ x hx).1)]
  simp only [id_eq]
  rw [hpair, ← integral_congr_ae hall, integral_add (hLi.add'' hRi) hrow, integral_add hLi hRi]
  ring

/-- The mixed weak-score bound in the form needed for the inverse test. -/
theorem mixed_information_weak_score_of_stationary (μ : Design) [IsFiniteMeasure (cellBase μ)]
    [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hs₀ : Measurable s₀) (hs₁ : Measurable s₁) (hJ : Measurable J)
    {K : ℝ} (hK : 0 ≤ K) (h₀ : ∀ x ∈ U, s₀ x ∈ Icc 0 K)
    (h₁ : ∀ x ∈ U, s₁ x ∈ Icc 0 K) (hJb : ∀ p ∈ T, J p ∈ Icc 0 K)
    {n : ℕ} (hn : 2 ≤ n) {row : CellSample n} (hl : ∀ i, row i ∈ legalCells)
    (hrect : RectangleCounts μ row) {F u : ℝ → ℝ} (hF : IsCDF F)
    (hφ : ContDiff ℝ 3 (fun x => GW.q x * u x)) {A : ℝ} (hA : 0 ≤ A)
    (hder : ∀ j ≤ 3, ∀ x ∈ I, |iteratedDeriv j (fun y => GW.q y * u y) x| ≤ A)
    (hzero : ∑ i, weakScore (dividedDifference (deriv (fun y => GW.q y * u y))) F (row i) = 0) :
    let S := symmetricRow J
    let e (x : ℝ) := F x - x
    Integrable (fun x => e x * infoOnProduct S s₀ s₁ u x) V ∧
      |∫ x, e x * infoOnProduct S s₀ s₁ u x ∂V| ≤
        2568 * A * ((n : ℝ) ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) +
          2 * A * (LEANFBALL.weightedErrorSq μ F).toReal := by
  have hbd (x : ℝ) (hx : x ∈ I) : |deriv (fun y => GW.q y * u y) x| ≤ A := by
    simpa only [iteratedDeriv_succ (n := 0), iteratedDeriv_zero] using hder 1 (by decide) x hx
  obtain ⟨hi, he⟩ := mixed_signed_fubini μ hbase hs₀ hs₁ hJ hK h₀ h₁ hJb
    (isCDF_valid hF) (hφ.of_le (by norm_num)) hA hbd
  refine ⟨hi, ?_⟩
  rw [← he]
  exact mixed_weak_score_on_rectangles_of_stationary μ hn hl hrect hF hφ
    (by simp [GW.q]) (by simp [GW.q]) hA hder hzero

theorem mixed_information_weak_score (μ : Design) [IsFiniteMeasure (cellBase μ)]
    [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hs₀ : Measurable s₀) (hs₁ : Measurable s₁) (hJ : Measurable J)
    {K : ℝ} (hK : 0 ≤ K) (h₀ : ∀ x ∈ U, s₀ x ∈ Icc 0 K)
    (h₁ : ∀ x ∈ U, s₁ x ∈ Icc 0 K) (hJb : ∀ p ∈ T, J p ∈ Icc 0 K)
    {n : ℕ} (hn : 2 ≤ n) {row : CellSample n} (hl : ∀ i, row i ∈ legalCells)
    (hrect : RectangleCounts μ row) {F u : ℝ → ℝ} (hF : F ∈ maximizingFits reducedLikelihood row)
    (hφ : ContDiff ℝ 3 (fun x => GW.q x * u x)) {A : ℝ} (hA : 0 ≤ A)
    (hder : ∀ j ≤ 3, ∀ x ∈ I, |iteratedDeriv j (fun y => GW.q y * u y) x| ≤ A) :
    let S := symmetricRow J
    let e (x : ℝ) := F x - x
    Integrable (fun x => e x * infoOnProduct S s₀ s₁ u x) V ∧
      |∫ x, e x * infoOnProduct S s₀ s₁ u x ∂V| ≤
        2568 * A * ((n : ℝ) ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) +
          2 * A * (LEANFBALL.weightedErrorSq μ F).toReal := by
  exact mixed_information_weak_score_of_stationary μ hbase hs₀ hs₁ hJ hK h₀ h₁ hJb
    hn hl hrect hF.1 hφ hA hder
    (mixed_smooth_sample_score_zero hF hl hφ (by simp [GW.q]) (by simp [GW.q]) hder)

#print axioms mixed_signed_fubini
#print axioms mixed_information_weak_score_of_stationary
#print axioms mixed_information_weak_score

end GW.LEANFULLA
