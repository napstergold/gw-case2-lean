import GW.LEANFULLC.DistantRows
import GW.LEANHALV2.Population

/-! The distant prefix mean uses an integrated bound on almost every local row. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open FG_GWC4 LEANBRK LEANFBALL LEANFBALL2 LEANG1 LEANHALV2 LEANJ4A LEANMIX LEANQR

private abbrev I := Icc (0 : ℝ) 1
private noncomputable abbrev V := (volume : Measure ℝ).restrict I

set_option maxHeartbeats 600000 in
/-- The true middle-mark probability is at most one. Integrating out this
mark and then the partner bounds the distant error by the prefix length
times the (R2) row bound. -/
theorem marked_partner_error_of_row_bound
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {M C E : ℝ} (hM : 0 ≤ M) (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    {S A : Set ℝ} (hS : MeasurableSet S) (hSI : S ⊆ I) (hA : MeasurableSet A)
    (hR2 : ∀ᵐ x ∂V, x ∈ S → RowIntegralBound J x C)
    {F : ℝ → ℝ} (hF : ValidCDF F) (hE : weightedError (twoVisitDesign μ) F ≤ E)
    (upper : Bool) :
    (∫ o in eligible upper S A, |F (visits upper o).2 - (visits upper o).2|
      ∂observationLaw μ id) ≤ volume.real S * (Real.sqrt C * (Real.sqrt 2 * E)) := by
  classical
  let ν := (volume : Measure ℝ).restrict S
  haveI : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hSI).trans_lt measure_Icc_lt_top⟩
  let orientFun (p : ℝ × ℝ) := orient upper p
  have horient : Measurable orientFun := by
    cases upper
    · exact measurable_id
    · exact measurable_swap
  let e (u : ℝ) := |F u-u|
  have he : Measurable e := (hF.1.measurable.sub measurable_id).abs
  have he₁ (u : ℝ) (hu : u ∈ Ioo 0 1) : e u ≤ 1 :=
    abs_le.mpr ⟨by linarith [hu.2,(hF.2 u hu).1], by linarith [hu.1,(hF.2 u hu).2]⟩
  let g (p : ℝ × ℝ) := (S ×ˢ A).indicator (fun q => e q.2) (orientFun p)
  have hg : Measurable g := ((he.comp measurable_snd).indicator (hS.prod hA)).comp horient
  have hg₁ (v : Schedule 1) : |g (visitPair v)| ≤ 1 := by
    have hu : (orientFun (visitPair v)).2 ∈ Ioo (0:ℝ) 1 := by
      cases upper
      · exact (visitPair_mem_Ioo v).2
      · exact (visitPair_mem_Ioo v).1
    dsimp only [g]
    rw [indicator_apply]
    split_ifs
    · exact (abs_abs _).le.trans (he₁ _ hu)
    · norm_num
  rw [← integral_indicator (measurable_eligible upper hS hA)]
  have hident (o : Observation) :
      (eligible upper S A).indicator (fun o => e (visits upper o).2) o =
        if o.2 = 1 then g (visitPair o.1) else 0 := by
    by_cases h : o.2 = 1 <;> simp [eligible, g, orientFun, visits, indicator_apply, h]
  change (∫ o, (eligible upper S A).indicator (fun o => e (visits upper o).2) o
    ∂observationLaw μ id) ≤ _
  simp_rw [hident]
  rw [LEANQR.middle_integral μ hJ hμ hg (by norm_num) hg₁]
  let τ := orderedTriangle 0 1
  let f (p : ℝ × ℝ) := τ.indicator (fun p =>
    (Real.toNNReal (J p) : ℝ) * ((p.2-p.1) * g p)) p
  have hτ : MeasurableSet τ :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  rw [← integral_indicator hτ]
  change (∫ p, f p) ≤ _
  let fOriented := f ∘ orientFun
  have hf : Measurable f :=
    (hJ.real_toNNReal.coe_nnreal_real.mul ((measurable_snd.sub measurable_fst).mul hg)).indicator hτ
  have hswap (p : ℝ × ℝ) : orientFun (orientFun p) = p := by cases upper <;> rfl
  have hzero : ∀ p ∉ S ×ˢ I, fOriented p = 0 := by
    intro p hp
    by_cases ht : orientFun p ∈ τ
    · have hp₂ : p.2 ∈ I := by
        cases upper
        · exact Ioo_subset_Icc_self ht.2.1
        · exact Ioo_subset_Icc_self ht.1
      have hp₁ : p.1 ∉ S := fun h => hp ⟨h,hp₂⟩
      simp [fOriented, f, g, ht, hswap, hp₁]
    · simp [fOriented, f, ht]
  have hvol : (∫ p, f p) = ∫ p in S ×ˢ I, fOriented p := by
    rw [← integral_indicator (hS.prod measurableSet_Icc)]
    have heq : (S ×ˢ I).indicator fOriented = fOriented := indicator_eq_self.2 fun p hp => by
      exact Classical.byContradiction fun h => hp (hzero p h)
    rw [heq]
    cases upper
    · rfl
    · rw [Measure.volume_eq_prod]
      exact (integral_prod_swap f).symm
  rw [hvol, Measure.volume_eq_prod, ← Measure.prod_restrict S I]
  have hpt (p : ℝ × ℝ) (hp : p ∈ S ×ˢ I) : fOriented p ∈ Icc 0 (J p * e p.2) := by
    by_cases ht : orientFun p ∈ τ
    · have hgap₀ : 0 ≤ (orientFun p).2-(orientFun p).1 := sub_nonneg.mpr ht.2.2.le
      have hgap₁ : (orientFun p).2-(orientFun p).1 ≤ 1 := by linarith [ht.1.1, ht.2.1.2]
      have hJeq : J (orientFun p) = J p := by
        rcases p with ⟨x,u⟩
        cases upper
        · rfl
        · exact hsym u x
      dsimp only [fOriented, Function.comp_apply, f]
      rw [indicator_of_mem ht, hJeq, Real.coe_toNNReal _ (hcap p ⟨hSI hp.1,hp.2⟩).1]
      have hgB : g (orientFun p) ∈ Icc 0 (e p.2) := by
        simp only [g, hswap, indicator_apply]
        split_ifs
        · exact ⟨abs_nonneg _, le_rfl⟩
        · exact ⟨le_rfl, abs_nonneg _⟩
      exact ⟨mul_nonneg (hcap p ⟨hSI hp.1,hp.2⟩).1 (mul_nonneg hgap₀ hgB.1),
        mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hgB.1 hgap₁).trans hgB.2)
          (hcap p ⟨hSI hp.1,hp.2⟩).1⟩
    · exact ⟨by simp [fOriented, f, ht],
        by simpa [fOriented, f, ht] using mul_nonneg (hcap p ⟨hSI hp.1,hp.2⟩).1 (abs_nonneg _)⟩
  have hsupport : ∀ᵐ p ∂ν.prod V, p ∈ S ×ˢ Ioo (0 : ℝ) 1 := by
    rw [show V = (volume : Measure ℝ).restrict (Ioo 0 1) from
      (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm, show ν = volume.restrict S from rfl, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ae_restrict_mem (hS.prod measurableSet_Ioo)
  change (∫ p, fOriented p ∂ν.prod V) ≤ _
  have hdom : Integrable (fun p => J p * e p.2) (ν.prod V) := by
    refine (integrable_const M).mono' (hJ.mul (he.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards [hsupport] with p hp
    have h := hcap p ⟨hSI hp.1,Ioo_subset_Icc_self hp.2⟩
    rw [Real.norm_of_nonneg (mul_nonneg h.1 (abs_nonneg _))]
    exact (mul_le_of_le_one_right h.1 (he₁ _ hp.2)).trans h.2
  have hfi : Integrable fOriented (ν.prod V) := by
    refine hdom.mono' (hf.comp horient).aestronglyMeasurable ?_
    filter_upwards [hsupport] with p hp
    have h := hpt p ⟨hp.1,Ioo_subset_Icc_self hp.2⟩
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hνV : ν ≤ V := Measure.restrict_mono hSI le_rfl
  have hrows : ∀ᵐ x ∂ν, (∫ u, J (x,u) * e u ∂V) ≤ Real.sqrt C * (Real.sqrt 2 * E) := by
    filter_upwards [ae_mono hνV (distant_rows_of_weighted_ball μ hJ hsym hμ hM hcap hR2 hF hE),
      ae_restrict_mem (μ := volume) hS] with x hx hxS
    exact (hx hxS).2
  calc
    _ ≤ ∫ p, J p * e p.2 ∂ν.prod V := by
      apply integral_mono_ae hfi hdom
      filter_upwards [hsupport] with p hp
      exact (hpt p ⟨hp.1,Ioo_subset_Icc_self hp.2⟩).2
    _ = ∫ x, ∫ u, J (x,u) * e u ∂V ∂ν := integral_prod _ hdom
    _ ≤ ∫ _x, Real.sqrt C * (Real.sqrt 2 * E) ∂ν :=
      integral_mono_ae hdom.integral_prod_left (integrable_const _) hrows
    _ = _ := by rw [integral_const, smul_eq_mul, measureReal_def, show ν = volume.restrict S from rfl,
      Measure.restrict_apply_univ, ← measureReal_def]

#print axioms marked_partner_error_of_row_bound

end GW.LEANFULLC
