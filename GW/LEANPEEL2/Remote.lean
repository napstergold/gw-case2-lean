import GW.LEANPEEL2.Exterior
import GW.LEANQR.Population

/-! The remote partner term is controlled by the weighted fitting energy. -/

open Set MeasureTheory
open scoped ENNReal

namespace GW.LEANPEEL2

open LEANG1 LEANMIX LEANBRK FG_GWC4

noncomputable section

/-- The height of a nonnegative Lipschitz row is at most a constant
times the square root of its mass. The same one-sided interval works
at either endpoint of the unit interval. -/
theorem row_height_sq_le_mass {f : ℝ → ℝ} (hf : Measurable f)
    {x K : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hK : 0 < K)
    (h₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ K)
    (hLip : ∀ t ∈ Icc (0 : ℝ) 1, |f t-f x| ≤ K*|t-x|) :
    (f x)^2 ≤ 4*K * ∫ t in Icc (0 : ℝ) 1, f t := by
  let d := f x / (2*K)
  have hd : 0 ≤ d := div_nonneg (h₀ x hx) (by positivity)
  have hd' : d ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2*K)).2 (by linarith [h₁ x hx])
  have hfd : K*d = f x / 2 := by dsimp [d]; field_simp [hK.ne']; ring
  have hsub (l u : ℝ) (hlu : u-l = d) (hI : Icc l u ⊆ Icc (0 : ℝ) 1)
      (hnear : ∀ t ∈ Icc l u, |t-x| ≤ d) :
      f x / 2 * d ≤ ∫ t in Icc (0 : ℝ) 1, f t := by
    have hi : IntegrableOn f (Icc (0 : ℝ) 1) := by
      apply ((integrableOn_const (C := K)).2 (Or.inr measure_Icc_lt_top)).mono'
        hf.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (h₀ t ht)]
      exact h₁ t ht
    have h := setIntegral_mono_on
      ((integrableOn_const (C := f x / 2)).2 (Or.inr measure_Icc_lt_top))
      (hi.mono_set hI) measurableSet_Icc (fun t ht => by
        have hh := (abs_le.mp (hLip t (hI ht))).1
        have hk := mul_le_mul_of_nonneg_left (hnear t ht) hK.le
        linarith)
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, hlu,
      ENNReal.toReal_ofReal hd, mul_comm] at h
    exact h.trans (setIntegral_mono_set hi
      ((ae_restrict_mem measurableSet_Icc).mono (fun t ht => h₀ t ht)) hI.eventuallyLE)
  have h : f x / 2 * d ≤ ∫ t in Icc (0 : ℝ) 1, f t := by
    by_cases hx' : x ≤ 1/2
    · exact hsub x (x+d) (by ring)
        (fun t ht => ⟨hx.1.trans ht.1, by linarith [ht.2]⟩)
        (fun t ht => abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · exact hsub (x-d) x (by ring)
        (fun t ht => ⟨by linarith [ht.1], ht.2.trans hx.2⟩)
        (fun t ht => abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*K by positivity)
  convert hmul using 1
  dsimp [d]
  field_simp [hK.ne']
  ring

/-- Weighted Cauchy–Schwarz on the unit partner range. -/
theorem weighted_partner_L1 {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {e m : ℝ → ℝ} {E : ℝ}
    (hm : MemLp (fun v => e v * Real.sqrt (m v)) 2 ν)
    (hE : Real.sqrt (∫ v, (e v * Real.sqrt (m v))^2 ∂ν) ≤ E) :
    (∫ v, |e v| * Real.sqrt (m v) ∂ν) ≤ E := by
  have ha : MemLp (fun v => e v * Real.sqrt (m v)) (ENNReal.ofReal (2 : ℝ)) ν := by
    simpa using hm
  have hb : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) ν := memLp_const 1
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two ha hb
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
    sq_abs, norm_one, mul_one, integral_const, measureReal_univ_eq_one, one_smul,
    ← Real.sqrt_eq_rpow, one_pow, Real.sqrt_one] at h
  have heq (v : ℝ) : (|e v| * Real.sqrt (m v))^2 = (e v * Real.sqrt (m v))^2 := by
    rw [mul_pow, sq_abs, ← mul_pow]
  simpa only [heq] using h.trans (by simpa only [heq] using hE)

/-- Translate the weighted energy into the actual oriented marked-cell
error. The bound is linear in the length of the prefix. The pointwise row
domination can be obtained from `row_height_sq_le_mass`. -/
theorem marked_remote_error_of_energy (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (upper : Bool) {l t C E : ℝ} (hlt : l ≤ t) (hC : 0 ≤ C)
    {V : Set ℝ} (hV : MeasurableSet V) {F m : ℝ → ℝ} (hF : ValidCDF F)
    (hrow : ∀ p ∈ orderedTriangle 0 1, (Real.toNNReal (J p) : ℝ) ≤
      C * Real.sqrt (m (orient upper p).2))
    (hm : MemLp (fun v => (F v-v) * Real.sqrt (m v)) 2 (volume.restrict (Ioo 0 1)))
    (hE : Real.sqrt (∫ v in Ioo (0 : ℝ) 1, ((F v-v) * Real.sqrt (m v))^2) ≤ E) :
    (∫ o in eligible upper (Ioc l t) V,
      |F (visits upper o).2 - (visits upper o).2| ∂observationLaw μ id) ≤ C * (t-l) * E := by
  classical
  let S := Ioc l t
  let ν : Measure ℝ := volume.restrict (Ioo 0 1)
  letI : IsProbabilityMeasure ν := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  let ew (v : ℝ) := |F v-v| * Real.sqrt (m v)
  have hiw : Integrable ew ν := by
    exact (hm.integrable (by norm_num)).abs.congr (ae_of_all _ fun v => by
      change |(F v-v) * Real.sqrt (m v)| = |F v-v| * Real.sqrt (m v)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)])
  have hL := weighted_partner_L1 (ν := ν) hm hE
  let orientFun (p : ℝ × ℝ) := orient upper p
  have horient : Measurable orientFun := by
    cases upper
    · exact measurable_id
    · exact measurable_swap
  let g (p : ℝ × ℝ) := (S ×ˢ V).indicator (fun q => |F q.2-q.2|) (orientFun p)
  have hg : Measurable g :=
    ((((hF.1.measurable.comp measurable_snd).sub measurable_snd).abs).indicator
      (measurableSet_Ioc.prod hV)).comp horient
  have hg₁ (v : Schedule 1) : |g (visitPair v)| ≤ 1 := by
    have hunit : (orientFun (visitPair v)).2 ∈ Ioo (0 : ℝ) 1 := by
      cases upper
      · exact (visitPair_mem_Ioo v).2
      · exact (visitPair_mem_Ioo v).1
    have hf := hF.2 _ hunit
    dsimp [g]
    rw [indicator_apply]
    split_ifs
    · rw [abs_abs]
      exact abs_le.mpr ⟨by linarith [hf.1,hunit.2], by linarith [hf.2,hunit.1]⟩
    · norm_num
  rw [← integral_indicator (measurable_eligible upper measurableSet_Ioc hV)]
  have hident (o : Observation) :
      (eligible upper S V).indicator (fun o => |F (visits upper o).2-(visits upper o).2|) o =
        if o.2 = 1 then g (visitPair o.1) else 0 := by
    by_cases h : o.2 = 1 <;> simp [eligible, g, orientFun, visits, indicator_apply, h]
  change (∫ o, (eligible upper S V).indicator (fun o =>
      |F (visits upper o).2-(visits upper o).2|) o ∂observationLaw μ id) ≤ _
  simp_rw [hident]
  rw [LEANQR.middle_integral μ hJ hμ hg (by norm_num) hg₁]
  let τ := orderedTriangle 0 1
  let f (p : ℝ × ℝ) := τ.indicator (fun p =>
    (Real.toNNReal (J p) : ℝ) * ((p.2-p.1) * g p)) p
  have hτ : MeasurableSet τ := by
    apply (measurable_fst measurableSet_Ioo).inter
    exact (measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd)
  rw [← integral_indicator hτ]
  change (∫ p, f p) ≤ _
  let Q := S ×ˢ Ioo (0 : ℝ) 1
  let fOriented (p : ℝ × ℝ) := f (orientFun p)
  have hf : Measurable f :=
    (((hJ.real_toNNReal.coe_nnreal_real).mul ((measurable_snd.sub measurable_fst).mul hg))).indicator hτ
  have hswap (p : ℝ × ℝ) : orientFun (orientFun p) = p := by cases upper <;> rfl
  have hzero : ∀ p ∉ Q, fOriented p = 0 := by
    intro p hp
    by_cases ht : orientFun p ∈ τ
    · have hp₂ : p.2 ∈ Ioo (0 : ℝ) 1 := by
        cases upper
        · exact ht.2.1
        · exact ht.1
      have hp₁ : p.1 ∉ S := fun h => hp ⟨h,hp₂⟩
      simp [fOriented, f, g, ht, hswap, hp₁]
    · simp [fOriented, f, ht]
  have hvol : (∫ p, f p) = ∫ p in Q, fOriented p := by
    rw [← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    have heq : Q.indicator fOriented = fOriented := by
      apply indicator_eq_self.2
      intro p hp
      by_contra h
      exact hp (hzero p h)
    rw [heq]
    cases upper
    · rfl
    · rw [Measure.volume_eq_prod]
      exact (integral_prod_swap f).symm
  rw [hvol]
  have hint : IntegrableOn (fun p : ℝ × ℝ => C * ew p.2) Q := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict S (Ioo (0 : ℝ) 1)]
    simpa only [one_mul] using
      (integrable_const (μ := volume.restrict S) (1 : ℝ)).mul_prod (hiw.const_mul C)
  have hpt : ∀ p ∈ Q, 0 ≤ fOriented p ∧ fOriented p ≤ C * ew p.2 := by
    intro p hp
    by_cases ht : orientFun p ∈ τ
    · have hgap₀ : 0 ≤ (orientFun p).2-(orientFun p).1 := sub_nonneg.mpr ht.2.2.le
      have hgap₁ : (orientFun p).2-(orientFun p).1 ≤ 1 := by
        linarith [ht.1.1, ht.2.1.2]
      have hR := hrow (orientFun p) ht
      change _ ≤ C * Real.sqrt (m (orientFun (orientFun p)).2) at hR
      rw [hswap p] at hR
      unfold fOriented f
      rw [indicator_of_mem ht]
      have hg₀ : 0 ≤ g (orientFun p) := by
        simp only [g, hswap, indicator_apply]
        split_ifs <;> positivity
      have hG : g (orientFun p) ≤ |F p.2-p.2| := by
        simp only [g, hswap, indicator_apply]
        split_ifs
        · exact le_rfl
        · exact abs_nonneg _
      refine ⟨by positivity, ?_⟩
      exact (mul_le_mul hR (mul_le_of_le_one_left hg₀ hgap₁) (by positivity) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hG (by positivity)).trans_eq (by dsimp [ew]; ring))
    · simp [fOriented, f, ht, ew, mul_nonneg hC (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
  have hfi : IntegrableOn fOriented Q := by
    apply hint.mono' ((hf.comp horient).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
    change ‖fOriented p‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt p hp).1]
    exact (hpt p hp).2
  calc
    _ ≤ ∫ p in Q, C * ew p.2 :=
      setIntegral_mono_on hfi hint (measurableSet_Ioc.prod measurableSet_Ioo) fun p hp => (hpt p hp).2
    _ = C * (t-l) * ∫ v, ew v ∂ν := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict S (Ioo (0 : ℝ) 1)]
      change (∫ p, (fun v => C * ew v) p.2 ∂(volume.restrict S).prod ν) = _
      rw [integral_fun_snd (fun v => C * ew v), integral_const_mul, smul_eq_mul,
        measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlt)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (mul_nonneg hC (sub_nonneg.mpr hlt))

#print axioms row_height_sq_le_mass
#print axioms weighted_partner_L1
#print axioms marked_remote_error_of_energy

end
end GW.LEANPEEL2
