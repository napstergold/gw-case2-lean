import GW.LEANFULLC.TrimmedResidual

/-! The removal in (R9) is confined to pairs with a small pooled mass
at one end. On the regular strip the original row height is also small. -/

open Set MeasureTheory

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval)
private abbrev I := LEANANC.unitInterval
open private rough_density_row_integrable from GW.LEANFULLC.RoughCoefficients

noncomputable def removedVisits (J : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ × ℝ → ℝ :=
  fun p => J p - trimmedVisits J τ p

private theorem removedVisits_bounds {J : ℝ × ℝ → ℝ} {τ : ℝ}
    {p : ℝ × ℝ} (h : 0 ≤ J p) : removedVisits J τ p ∈ Icc 0 (J p) :=
  let ht := trimmedVisits_bounds τ h
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

theorem removedVisits_total_mass {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M τ : ℝ} (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hsym : ∀ x v, J (x,v) = J (v,x)) (hτ : 0 < τ) :
    (∫ p, removedVisits J τ p ∂rowMeasure.prod rowMeasure) ≤ 2*τ := by
  let μ := rowMeasure.prod rowMeasure
  let small := {x | pooledRowMass J x < 2*τ}
  let R (p : ℝ × ℝ) := (Prod.fst ⁻¹' small).indicator J p
  have hm : Measurable (pooledRowMass J) :=
    measurable_const.mul (hJ.stronglyMeasurable.integral_prod_left' (μ := rowMeasure)).measurable
  have hs : MeasurableSet small := measurableSet_lt hm measurable_const
  have hf : Measure.QuasiMeasurePreserving Prod.fst μ rowMeasure := Measure.quasiMeasurePreserving_fst
  have hv : Measure.QuasiMeasurePreserving Prod.snd μ rowMeasure := Measure.quasiMeasurePreserving_snd
  have hSquare : ∀ᵐ p ∂μ, p ∈ I ×ˢ I := by
    filter_upwards [hf.ae ae_mem_interval, hv.ae ae_mem_interval] with p hp₁ hp₂
    exact ⟨hp₁,hp₂⟩
  have hJi : Integrable J μ := (integrable_const M).mono' hJ.aestronglyMeasurable
    (hSquare.mono fun p hp => (Real.norm_of_nonneg (hM p hp).1).trans_le (hM p hp).2)
  have hRi : Integrable R μ := hJi.indicator (measurable_fst hs)
  have hRow (x : ℝ) (_ : x ∈ I) : (∫ v, R (x,v) ∂rowMeasure) ≤ τ := by
    by_cases hxs : x ∈ small
    · have hv' : (∫ v, J (x,v) ∂rowMeasure) = pooledRowMass J x / 2 := by
        unfold pooledRowMass
        simp_rw [hsym _ x]
        ring
      have heq (v : ℝ) : R (x,v) = J (x,v) :=
        indicator_of_mem (show (x,v) ∈ Prod.fst ⁻¹' small from hxs) _
      simp_rw [heq, hv']
      have h : pooledRowMass J x < 2*τ := hxs
      exact (div_le_iff₀ (by norm_num)).mpr (by linarith)
    · simp [R, Set.indicator, hxs, hτ.le]
  have hR : (∫ p, R p ∂μ) ≤ τ := by
    rw [integral_prod R hRi]
    have hc : (∫ _ : ℝ, τ ∂rowMeasure) = τ := by simp [rowMeasure, LEANANC.unitInterval, Real.volume_Icc]
    rw [← hc]
    exact integral_mono_ae hRi.integral_prod_left (integrable_const τ) (ae_mem_interval.mono hRow)
  have hpoint (p : ℝ × ℝ) (hp : p ∈ I ×ˢ I) :
      removedVisits J τ p ≤ R p + R p.swap := by
    have h := removedVisits_bounds (τ := τ) (hM p hp).1
    by_cases h₁ : p.1 ∈ small
    · rw [show R p = J p from indicator_of_mem (show p ∈ Prod.fst ⁻¹' small from h₁) _]
      exact h.2.trans (le_add_of_nonneg_right (indicator_nonneg
        (fun _ _ => (hM p.swap ⟨hp.2,hp.1⟩).1) _))
    by_cases h₂ : p.2 ∈ small
    · rw [show R p = 0 from indicator_of_not_mem (show p ∉ Prod.fst ⁻¹' small from h₁) _, zero_add,
        show R p.swap = J p.swap from indicator_of_mem (show p.swap ∈ Prod.fst ⁻¹' small from h₂) _]
      exact h.2.trans_eq (by rcases p with ⟨x,v⟩; exact hsym x v)
    · obtain ⟨x,v⟩ := p
      have heq := trimmedVisits_preserved hτ (le_of_not_gt h₁) (le_of_not_gt h₂)
      simp [R, Set.indicator, h₁, h₂, removedVisits, heq]
  calc
    _ ≤ ∫ p, R p + R p.swap ∂μ :=
      integral_mono_of_nonneg (hSquare.mono fun p hp => (removedVisits_bounds (τ := τ) (hM p hp).1).1)
        (hRi.add hRi.swap) (hSquare.mono hpoint)
    _ = (∫ p, R p ∂μ) + (∫ p, R p ∂μ) := by
      have hRswap : Integrable (fun p => R p.swap) μ := hRi.swap
      rw [integral_add hRi hRswap, integral_prod_swap]
    _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- Average over an interval long enough to see the row mass and short
enough to stay within the strip. -/
theorem smallVisitRow_point_le {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M C γ d τ r x v : ℝ} (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hsym : ∀ x u, J (x,u) = J (u,x)) (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (hreg : ∀ x ∈ I, ∀ u ∈ I, ∀ v ∈ I, |x-u| ≤ d → |x-v| ≤ d →
      |J (x,u)-J (x,v)| ≤ C*|u-v|^γ)
    (hx : x ∈ I) (hv : v ∈ I) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hnear : |x-v|+r ≤ d) (hm : pooledRowMass J x ≤ 2*τ) :
    J (x,v) ≤ τ/r + C*r^γ := by
  let l := min v (1-r)
  let s := Icc l (l+r)
  have h₀ : 0 ≤ l := le_min hv.1 (sub_nonneg.mpr hr₁)
  have hlv : l ≤ v := min_le_left _ _
  have hvr : v ≤ l+r := by
    dsimp [l]
    rw [← min_add_add_right]
    exact le_min (by linarith) (by linarith [hv.2])
  have h₁ : l+r ≤ 1 := by linarith [min_le_right v (1-r)]
  have hincl : s ⊆ I := fun _ hu => ⟨h₀.trans hu.1,hu.2.trans h₁⟩
  have hside (u : ℝ) (hu : u ∈ s) : J (x,v)-C*r^γ ≤ J (x,u) := by
    have hclose : |u-v| ≤ r := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hxu : |x-u| ≤ d := (abs_sub_le x v u).trans (by rw [abs_sub_comm v u]; linarith)
    have hinc := (hreg x hx u (hincl hu) v hv hxu
      ((le_add_of_nonneg_right hr.le).trans hnear)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hclose hγ) hC)
    linarith [neg_abs_le (J (x,u)-J (x,v))]
  have hi : IntegrableOn (fun u => J (x,u)) I := rough_density_row_integrable hJ hx hM
  have havg : (J (x,v)-C*r^γ) * volume.real s ≤ ∫ u in s, J (x,u) :=
    setIntegral_ge_of_const_le (μ := volume) measurableSet_Icc
      measure_Icc_lt_top.ne hside (hi.mono_set hincl)
  have hbig : (∫ u in s, J (x,u)) ≤ ∫ u in I, J (x,u) :=
    setIntegral_mono_set hi
      (ae_mem_interval.mono fun u hu => (hM (x,u) ⟨hx,hu⟩).1)
      (hincl.eventuallyLE)
  have hlength : volume.real s = r := by
    change volume.real (Icc l (l+r)) = r
    rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right hr.le)]
    ring
  have hrows : (∫ u, J (x,u) ∂rowMeasure) ≤ τ := by
    unfold pooledRowMass at hm
    simp_rw [hsym _ x] at hm
    linarith
  rw [hlength] at havg
  have h := (le_div_iff₀ hr).mpr (havg.trans (hbig.trans hrows))
  exact sub_le_iff_le_add.mp h

#print axioms removedVisits_total_mass
#print axioms smallVisitRow_point_le

end GW.LEANFULLC
