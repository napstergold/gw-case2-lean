import GW.LEANINT9.WeakScore
import GW.LEANANCH.Equation

open MeasureTheory Set Filter
open scoped ENNReal

namespace GW.LEANANCH2

open LEANG1 LEANMIX LEANK1B LEANANC LEANQR LEANUNIF LEANINT9 LEANJ4A LEANFBALL

open private dividedDifference_bound dividedDifference_measurable
  weakScore_measurable weakScore_bound from GW.LEANK1B.WeakScore
open private density_measurable density_nonneg density_le_one from GW.LEANH1.Sampling

noncomputable section

private abbrev I := Icc (0 : ℝ) 1
private abbrev U := Ioo (0 : ℝ) 1
private abbrev V := (volume : Measure ℝ).restrict U
private abbrev T := orderedTriangle 0 1

private theorem triangle_measurable : MeasurableSet T :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))

private theorem volume_eq : V = LEANANC.rowMeasure :=
  Measure.restrict_congr_set (Ioo_ae_eq_Icc : U =ᵐ[volume] I)

private theorem triangle_measure : (V.prod V).restrict T = (volume : Measure (ℝ × ℝ)).restrict T := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
    Measure.restrict_restrict triangle_measurable,
    inter_eq_left.mpr (show T ⊆ U ×ˢ U from fun _ h => ⟨h.1, h.2.1⟩)]

private theorem integrable_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ᵐ x ∂μ, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (by
    simpa only [Real.norm_eq_abs] using hb)

private theorem marked_to_triangle (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hJ₀ : ∀ p, 0 ≤ J p)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {F g : ℝ → ℝ} (hF : ValidCDF F) (hg : Continuous g) {C : ℝ}
    (hb : ∀ x ∈ I, |g x| ≤ C) :
    let e : ℝ → ℝ := fun x => F x-x
    let d := dividedDifference g
    (∫ o, (LEANH1.density F o - LEANH1.density id o) *
      weakScore d id (reduce o) ∂observationBase μ) =
    ∫ p in T, J p * (e p.1 * (d 0 p.1-d p.1 p.2) + e p.2 * (d p.1 p.2-d p.2 1)) := by
  dsimp only
  let d := dividedDifference g
  let f (o : Observation) := (LEANH1.density F o - LEANH1.density id o) *
    weakScore d id (reduce o)
  let e (x : ℝ) := F x-x
  let Q (p : ℝ × ℝ) := e p.1 * (d 0 p.1-d p.1 p.2) + e p.2 * (d p.1 p.2-d p.2 1)
  have hd := dividedDifference_measurable hg
  have hf : Measurable f := ((density_measurable hF).sub
      (density_measurable validCDF_id)).mul (weakScore_measurable validCDF_id hd)
  have hQ : Measurable Q :=
    (((hF.1.measurable.sub measurable_id).comp measurable_fst).mul
      ((hd.comp (measurable_const.prodMk measurable_fst)).sub hd)).add
    (((hF.1.measurable.sub measurable_id).comp measurable_snd).mul
      (hd.sub (hd.comp (measurable_snd.prodMk measurable_const))))
  have hm (i : Fin 3) : Measurable (fun v : Schedule 1 => (v,i)) :=
    measurable_id.prodMk measurable_const
  have hi (i : Fin 3) : Integrable (fun v => f (v,i)) μ := by
    apply integrable_bounded (hf.comp (hm i)) (C := C)
    filter_upwards with v
    change |(LEANH1.density F (v,i) - LEANH1.density id (v,i)) *
      weakScore d id (reduce (v,i))| ≤ C
    rw [abs_mul]
    have h₁ : |LEANH1.density F (v,i)-LEANH1.density id (v,i)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [density_nonneg hF (v,i), density_le_one validCDF_id (v,i)],
        by linarith [density_le_one hF (v,i), density_nonneg validCDF_id (v,i)]⟩
    exact (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans
      (by simpa only [one_mul] using
        weakScore_bound validCDF_id (fun u hu v hv => dividedDifference_bound hb hu hv) (v,i))
  change (∫ o, f o ∂observationBase μ) = ∫ p in T, J p * Q p
  rw [observationBase, integral_finset_sum_measure
    (fun i _ => (integrable_map_measure hf.aestronglyMeasurable (hm i).aemeasurable).mpr (hi i))]
  simp_rw [integral_map (hm _).aemeasurable hf.aestronglyMeasurable]
  rw [Fin.sum_univ_three, ← integral_add (hi 0) (hi 1)]
  have hi01 : Integrable (fun v => f (v,0) + f (v,1)) μ := (hi 0).add (hi 1)
  rw [← integral_add hi01 (hi 2)]
  have hsum (v : Schedule 1) : f (v,0) + f (v,1) + f (v,2) = Q (visitPair v) := by
    have hmid : occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) :=
      occupied_middle v (0 : Fin 1)
    have hlast : occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) := occupied_last v
    simp only [f, LEANH1.density, reduce, occupied_zero, hmid, hlast, weakScore,
      cellMass, Q, e, visitPair, id_eq]
    ring
  simp_rw [hsum]
  rw [← integral_map visitPair_embedding.measurable.aemeasurable hQ.aestronglyMeasurable,
    hμ, originalDesign]
  calc
    _ = ∫ p in T, (J p).toNNReal • Q p :=
      integral_withDensity_eq_integral_smul hJ.real_toNNReal Q
    _ = _ := setIntegral_congr_fun triangle_measurable fun p _ => by
      simp [NNReal.smul_def, Real.coe_toNNReal _ (hJ₀ p)]

/-- On the two-visit law, the signed three-cell weak score equals the
information pairing with the true adjacent kernel and its two tail marginals. -/
theorem signed_fubini (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hJ₀ : ∀ p, 0 ≤ J p)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : 0 ≤ K) (hcap : ∀ p, J p ≤ K)
    {F u : ℝ → ℝ} (hF : ValidCDF F)
    (hφ : ContDiff ℝ 1 (fun x => GW.q x * u x))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ I, |deriv (fun x => GW.q x * u x) x| ≤ C) :
    let S := symmetricRow J
    let e : ℝ → ℝ := fun x => F x-x
    Integrable (fun x => e x * infoOnProduct S (upperMass S) (lowerMass S) u x) LEANANC.rowMeasure ∧
    (∫ o, (LEANH1.density F o - LEANH1.density id o) *
      weakScore (dividedDifference (deriv fun x => GW.q x * u x)) id (reduce o)
      ∂observationBase μ) =
    ∫ x, e x * infoOnProduct S (upperMass S) (lowerMass S) u x ∂LEANANC.rowMeasure := by
  let S := symmetricRow J
  let e (x : ℝ) := F x-x
  let φ (x : ℝ) := GW.q x * u x
  let g := deriv φ
  let d := dividedDifference g
  let A : ℝ × ℝ → ℝ := T.indicator (fun p => J p * (e p.1 * (d 0 p.1-d p.1 p.2)))
  let B : ℝ × ℝ → ℝ := T.indicator (fun p => J p * (e p.2 * (d p.1 p.2-d p.2 1)))
  let H (p : ℝ × ℝ) := A p + B p.swap
  change Integrable (fun x => e x * infoOnProduct S (upperMass S) (lowerMass S) u x) LEANANC.rowMeasure ∧
    (∫ o, (LEANH1.density F o - LEANH1.density id o) *
      weakScore d id (reduce o) ∂observationBase μ) = _
  have hg : Continuous g := hφ.continuous_deriv (by norm_num)
  have hd := dividedDifference_measurable hg
  have hdb {a b : ℝ} (ha : a ∈ I) (hb' : b ∈ I) : |d a b| ≤ C :=
    dividedDifference_bound hb ha hb'
  have he : Measurable e := hF.1.measurable.sub measurable_id
  have heb {x : ℝ} (hx : x ∈ U) : |e x| ≤ 1 := by
    obtain ⟨h₀,h₁⟩ := hF.2 x hx
    exact abs_le.mpr ⟨by dsimp [e]; linarith [hx.2], by dsimp [e]; linarith [hx.1]⟩
  have hbound {p : ℝ × ℝ} (hp : p ∈ T) {z a b : ℝ}
      (hz : z ∈ U) (ha : |a| ≤ C) (hb' : |b| ≤ C) :
      |J p * (e z * (a-b))| ≤ K*(C+C) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hJ₀ p)]
    have hdiff : |a-b| ≤ C+C := (abs_sub _ _).trans (add_le_add ha hb')
    calc
      _ ≤ K * (1 * (C+C)) := mul_le_mul (hcap p)
        (mul_le_mul (heb hz) hdiff (abs_nonneg _) (by norm_num)) (by positivity) hK
      _ = _ := by ring
  have hAm : Measurable A := (hJ.mul ((he.comp measurable_fst).mul
    ((hd.comp (measurable_const.prodMk measurable_fst)).sub hd))).indicator triangle_measurable
  have hBm : Measurable B := (hJ.mul ((he.comp measurable_snd).mul
    (hd.sub (hd.comp (measurable_snd.prodMk measurable_const))))).indicator triangle_measurable
  have hAi : Integrable A (V.prod V) := integrable_bounded hAm (C := K*(C+C))
    (ae_of_all _ fun p => by
      by_cases hp : p ∈ T
      · rw [show A p = _ from indicator_of_mem hp _]
        exact hbound hp hp.1 (hdb (by simp) (Ioo_subset_Icc_self hp.1))
          (hdb (Ioo_subset_Icc_self hp.1) (Ioo_subset_Icc_self hp.2.1))
      · simp [A, indicator_of_not_mem hp, mul_nonneg hK (add_nonneg hC hC)])
  have hBi : Integrable B (V.prod V) := integrable_bounded hBm (C := K*(C+C))
    (ae_of_all _ fun p => by
      by_cases hp : p ∈ T
      · rw [show B p = _ from indicator_of_mem hp _]
        exact hbound hp hp.2.1 (hdb (Ioo_subset_Icc_self hp.1) (Ioo_subset_Icc_self hp.2.1))
          (hdb (Ioo_subset_Icc_self hp.2.1) (by simp))
      · simp [B, indicator_of_not_mem hp, mul_nonneg hK (add_nonneg hC hC)])
  have hHi : Integrable H (V.prod V) := hAi.add hBi.swap
  have hS : Measurable (fun p : ℝ × ℝ => S p.1 p.2) :=
    hJ.comp ((measurable_fst.min measurable_snd).prodMk (measurable_fst.max measurable_snd))
  have hφ' (x : ℝ) (_ : x ∈ I) : HasDerivAt φ (g x) x :=
    hφ.differentiable (by norm_num) x |>.hasDerivAt
  have hsec {a b : ℝ} (ha : a ∈ I) (hb' : b ∈ I) :
      φ b - φ a = (b-a) * d a b := dividedDifference_secant hg hφ' ha hb'
  have htail₀ {x : ℝ} (hx : x ∈ U) : d 0 x = (1-x)*u x := by
    have hh := hsec (a := 0) (b := x) (by simp) (Ioo_subset_Icc_self hx)
    simp [φ, GW.q] at hh
    exact (mul_left_cancel₀ hx.1.ne' (by linarith only [hh])).symm
  have htail₁ {x : ℝ} (hx : x ∈ U) : -d x 1 = x*u x := by
    have hh := hsec (a := x) (b := 1) (Ioo_subset_Icc_self hx) (by simp)
    simp [φ, GW.q] at hh
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx.2.ne')
    linear_combination hh
  have hslice : ∀ᵐ x ∂V, (∫ v, H (x,v) ∂V) =
      e x * infoOnProduct S (upperMass S) (lowerMass S) u x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with x hx
    let a := (Ioi x).indicator (S x)
    let b := (Iio x).indicator (S x)
    let c (v : ℝ) := S x v * ((φ x - φ v)/|x-v|)
    have hs (v : ℝ) : |S x v| ≤ K := abs_of_nonneg (hJ₀ _ ) ▸ hcap _
    have hi : Integrable a V := integrable_bounded (C := K)
      ((hS.comp (measurable_const.prodMk measurable_id)).indicator measurableSet_Ioi)
      (ae_of_all _ fun v => by by_cases h : v ∈ Ioi x <;> simp [a, h, hs, hK])
    have hj : Integrable b V := integrable_bounded (C := K)
      ((hS.comp (measurable_const.prodMk measurable_id)).indicator measurableSet_Iio)
      (ae_of_all _ fun v => by by_cases h : v ∈ Iio x <;> simp [b, h, hs, hK])
    have hquot (v : ℝ) (hv : v ∈ U) :
        (φ x-φ v)/|x-v| = if x < v then -d x v else if v < x then d v x else 0 := by
      rcases lt_trichotomy x v with hv' | rfl | hv'
      · rw [if_pos hv', abs_of_neg (sub_neg.mpr hv'),
          show φ x - φ v = -(φ v - φ x) by ring,
          hsec (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv)]
        field_simp [sub_ne_zero.mpr hv'.ne']
        ring
      · simp
      · rw [if_neg (not_lt_of_ge hv'.le), if_pos hv', abs_of_pos (sub_pos.mpr hv'),
          hsec (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hx)]
        exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hv'.ne')
    have hk : Integrable c V := by
      apply integrable_bounded (C := K*C)
        ((hS.comp (measurable_const.prodMk measurable_id)).mul
          ((measurable_const.sub hφ.continuous.measurable).div
            (measurable_const.sub measurable_id).abs))
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with v hv
      change |S x v * ((φ x - φ v)/|x-v|)| ≤ K*C
      rw [abs_mul, hquot v hv]
      apply mul_le_mul (hs v) _ (abs_nonneg _) hK
      rcases lt_trichotomy x v with hh | rfl | hh
      · simpa [hh] using hdb (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv)
      · simpa using hC
      · simpa [hh, not_lt_of_ge hh.le] using hdb (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hx)
    calc
      _ = ∫ v, e x * (a v * ((1-x)*u x) + b v * (x*u x) + c v) ∂V := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume)
          (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with v hv
        change A (x,v) + B (v,x) = _
        dsimp only [c]
        rw [hquot v hv]
        rcases lt_trichotomy x v with hh | rfl | hh
        · simp [A, B, a, b, show (x,v) ∈ T from ⟨hx,hv,hh⟩,
            show (v,x) ∉ T from fun h => (not_lt_of_ge hh.le) h.2.2, hh,
            not_lt_of_ge hh.le, S, symmetricRow, min_eq_left hh.le, max_eq_right hh.le,
            htail₀ hx]
          ring
        · simp [A, B, a, b, orderedTriangle]
        · have htt := htail₁ hx
          simp [A, B, a, b, show (v,x) ∈ T from ⟨hv,hx,hh⟩,
            show (x,v) ∉ T from fun h => (not_lt_of_ge hh.le) h.2.2, hh,
            not_lt_of_ge hh.le, S, symmetricRow, min_eq_right hh.le, max_eq_left hh.le]
          linear_combination J (v,x) * e x * htt
      _ = _ := by
        have hab : Integrable (fun v => a v * ((1-x)*u x) + b v * (x*u x)) V :=
          (hi.mul_const _).add (hj.mul_const _)
        rw [integral_const_mul, integral_add hab hk]
        rw [integral_add (hi.mul_const ((1-x)*u x)) (hj.mul_const (x*u x)),
          integral_mul_const, integral_mul_const, volume_eq]
        simp only [infoOnProduct, upperMass, lowerMass]
        change e x * ((∫ v, a v ∂LEANANC.rowMeasure) * ((1-x)*u x) +
          (∫ v, b v ∂LEANANC.rowMeasure) * (x*u x) + (∫ v, c v ∂LEANANC.rowMeasure)) = _
        ring
  have hrow : Integrable (fun x => e x * infoOnProduct S (upperMass S) (lowerMass S) u x) V :=
    hHi.integral_prod_left.congr hslice
  refine ⟨volume_eq ▸ hrow, ?_⟩
  rw [marked_to_triangle μ hJ hJ₀ hμ hF hg hb, ← volume_eq, ← triangle_measure,
    ← integral_indicator triangle_measurable]
  calc
    _ = (∫ p, A p ∂V.prod V) + ∫ p, B p ∂V.prod V := by
      rw [← integral_add hAi hBi]
      apply integral_congr_ae (ae_of_all _ fun p => ?_)
      by_cases hp : p ∈ T <;> simp [A, B, e, d, hp, mul_add]
    _ = ∫ p, H p ∂V.prod V := by
      rw [show (∫ p, B p ∂V.prod V) = ∫ p, B p.swap ∂V.prod V from (integral_prod_swap B).symm]
      exact (integral_add hAi (show Integrable (fun p => B p.swap) (V.prod V) from hBi.swap)).symm
    _ = _ := (integral_prod H hHi).trans (integral_congr_ae hslice)

/-- Equation (7) on the exact common compact rectangle and weighted fitting
events, in the information-operator form consumed by the ridge witness. -/
theorem compact_information_weak_score (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hJ₀ : ∀ p, 0 ≤ J p)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ} (hK : 0 ≤ K) (hcap : ∀ p, J p ≤ K)
    {n : ℕ} (hn : 2 ≤ n) {row : Sample n} (hrect : RectangleCounts μ row)
    {F u : ℝ → ℝ} (hF : F ∈ fits row) {E T₀ : ℝ}
    (hE : weightedError (twoVisitDesign μ) F ≤ E)
    (hφ : ContDiff ℝ 3 (fun x => GW.q x * u x))
    (h₀ : GW.q 0 * u 0 = 0) (h₁ : GW.q 1 * u 1 = 0) (hT : 0 ≤ T₀)
    (hder : ∀ j ≤ 3, ∀ x ∈ I, |iteratedDeriv j (fun t => GW.q t * u t) x| ≤ T₀) :
    let S := symmetricRow J
    let f := fun x => (F x-x) * infoOnProduct S (upperMass S) (lowerMass S) u x
    Integrable f LEANANC.rowMeasure ∧
      |∫ x, f x ∂LEANANC.rowMeasure| ≤
        2571*T₀*(E^2 + (n:ℝ)^(-1/2:ℝ)*(Real.log n)^(1/2:ℝ)) := by
  have hb (x : ℝ) (hx : x ∈ I) : |deriv (fun t => GW.q t * u t) x| ≤ T₀ := by
    simpa only [iteratedDeriv_one] using hder 1 (by norm_num) x hx
  obtain ⟨hi,heq⟩ := signed_fubini μ hJ hJ₀ hμ hK hcap hF.1 (hφ.of_le (by norm_num)) hT hb
  dsimp only
  refine ⟨hi, ?_⟩
  rw [← heq]
  exact compact_marked_weak_score_of_fitting μ hn hrect hF hE hφ h₀ h₁ hT hder

#print axioms signed_fubini
#print axioms compact_information_weak_score

end
end GW.LEANANCH2
