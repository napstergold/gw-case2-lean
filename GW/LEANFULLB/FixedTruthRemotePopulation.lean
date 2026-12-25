import GW.LEANFULLB.MarkedPartner

/-! Population cost of the remote partner envelope in ESM S15.3. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open LEANFULLA (cellLaw taggedCell)
open private middle_integral_of_tagged_law from GW.LEANFULLB.MarkedPartner

/-- The gap in the marked density cancels one inverse distance, and
the vanishing inspection density cancels the other. This proof works
on the union of the remote shells, so there is no number-of-shells
factor in the population bound. -/
theorem fixed_truth_remote_population_cost {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y K a b c : ℝ} (hK : 0 ≤ K) (hab : a ≤ b)
    (hdensity : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1)))
    (upper : Bool) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hanchor : ∀ p ∈ S ∩ orderedTriangle 0 1, (if upper then p.2 else p.1) ∈ Icc a b)
    (hremote : ∀ p ∈ S ∩ orderedTriangle 0 1,
      let d := if upper then c-p.1 else p.2-c
      |(if upper then p.2 else p.1)-y| ≤ 5*d ∧ p.2-p.1 ≤ 3*d)
    {F : ℝ → ℝ} (hF : Monotone F) (hunit : ∀ x ∈ Icc 0 1, F x ∈ Icc 0 1) (n : ℕ) :
    let w := fun p : Fin 3 × (ℝ × ℝ) =>
      let v := if upper then p.2.1 else p.2.2
      2*|F v-v|/(if upper then c-v else v-c)^2
    (∫ p in {(1 : Fin 3)} ×ˢ S, w p ∂((n : ℝ≥0∞) • (cellLaw μ).map taggedCell)) ≤
      (n : ℝ)*(48*K*(b-a)*(∫ v in Icc (0 : ℝ) 1, |F v-v|)) := by
  let T := orderedTriangle (0 : ℝ) 1
  let I := Icc (0 : ℝ) 1
  let B := if upper then I ×ˢ Icc a b else Icc a b ×ˢ I
  let v := fun p : ℝ × ℝ => if upper then p.1 else p.2
  let d := fun p : ℝ × ℝ => if upper then c-v p else v p-c
  let e := fun x : ℝ => |F x-x|
  let w := fun p : ℝ × ℝ => 2*e (v p)/(d p)^2
  let f := fun p => J p*(p.2-p.1)*w p
  let g := fun p => (48*K)*e (v p)
  have hv : Measurable v := by
    cases upper
    · exact measurable_snd
    · exact measurable_fst
  have hd : Measurable d := by
    cases upper
    · exact hv.sub measurable_const
    · exact measurable_const.sub hv
  have he : Measurable e := (hF.measurable.sub measurable_id).abs
  have hw : Measurable w := (measurable_const.mul (he.comp hv)).div (hd.pow_const _)
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hSB : S ∩ T ⊆ B := by
    intro p hp
    have ha := hanchor p hp
    cases upper
    · exact ⟨ha, Ioo_subset_Icc_self hp.2.2.1⟩
    · exact ⟨Ioo_subset_Icc_self hp.2.1, ha⟩
  have hC : IsCompact B := by cases upper <;> exact isCompact_Icc.prod isCompact_Icc
  letI : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict B) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hg₀ (p : ℝ × ℝ) : 0 ≤ g p := by dsimp [g, e]; positivity
  have hvI (p : ℝ × ℝ) (hp : p ∈ B) : v p ∈ I := by
    cases upper
    · exact hp.2
    · exact hp.1
  have hgi : IntegrableOn g B := by
    refine (integrable_const (48*K : ℝ)).mono' (measurable_const.mul (he.comp hv)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hC.measurableSet] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ p)]
    apply mul_le_of_le_one_right (by positivity)
    have hvp := hvI p hp
    have hf := hunit (v p) hvp
    exact abs_le.mpr ⟨by linarith [hvp.2, hf.1], by linarith [hvp.1, hf.2]⟩
  have hclosed : S ∩ T ⊆ closedTriangle 0 1 := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2.1, hp.2.2.2.le⟩
  have hcap (p : ℝ × ℝ) (hp : p ∈ S ∩ T) : 0 ≤ f p ∧ f p ≤ g p := by
    have hJn := hμ.2.2.2.2.2.2.1 p (hclosed hp)
    have hgap : 0 < p.2-p.1 := sub_pos.mpr hp.2.2.2
    obtain ⟨hnear, hfar⟩ := hremote p hp
    have hdform : d p = (if upper then c-p.1 else p.2-c) := by cases upper <;> rfl
    rw [← hdform] at hnear hfar
    have hdp : 0 < d p := by linarith
    have hJ : J p ≤ K*(|(if upper then p.2 else p.1)-y|+(p.2-p.1)) := by
      cases upper
      · exact (hdensity p (hclosed hp)).1
      · exact (hdensity p (hclosed hp)).2
    have hJ' : J p ≤ 8*K*d p := by
      calc
        _ ≤ _ := hJ
        _ ≤ K*(8*d p) := mul_le_mul_of_nonneg_left (by linarith) hK
        _ = _ := by ring
    have hwp : 0 ≤ w p := by dsimp [w, e]; positivity
    refine ⟨mul_nonneg (mul_nonneg hJn hgap.le) hwp, ?_⟩
    calc
      _ ≤ (8*K*d p)*(3*d p)*w p :=
        mul_le_mul_of_nonneg_right (mul_le_mul hJ' hfar hgap.le (by positivity)) hwp
      _ = g p := by
        dsimp only [g, w]
        field_simp [hdp.ne']
        ring
  have hfmeas : AEStronglyMeasurable f ((volume : Measure (ℝ × ℝ)).restrict (S ∩ T)) :=
    (((hμ.2.2.2.2.2.1.continuousOn.mono hclosed).aemeasurable (hS.inter hT)).mul
      (measurable_snd.sub measurable_fst).aemeasurable |>.mul hw.aemeasurable).aestronglyMeasurable
  have hfi : IntegrableOn f (S ∩ T) := (hgi.mono_set hSB).mono' hfmeas (by
    filter_upwards [ae_restrict_mem (hS.inter hT)] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hcap p hp).1]
    exact (hcap p hp).2)
  change (∫ p in {(1 : Fin 3)} ×ˢ S, w p.2 ∂((n : ℝ≥0∞) • (cellLaw μ).map taggedCell)) ≤ _
  rw [middle_integral_of_tagged_law hμ n hS hw]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  calc
    (∫ p in S ∩ T, f p) ≤ ∫ p in S ∩ T, g p :=
      setIntegral_mono_on hfi (hgi.mono_set hSB) (hS.inter hT) (fun p hp => (hcap p hp).2)
    _ ≤ ∫ p in B, g p := setIntegral_mono_set hgi (Filter.Eventually.of_forall hg₀)
      (Filter.Eventually.of_forall hSB)
    _ = _ := by
      simp only [g, integral_const_mul, Measure.volume_eq_prod]
      cases upper
      · rw [show B = Icc a b ×ˢ I from rfl,
          show (fun p => e (v p)) = (fun p : ℝ × ℝ => (1 : ℝ)*e p.2) by simp [v],
          setIntegral_prod_mul (μ := volume) (ν := volume) (fun _ : ℝ => (1 : ℝ)) e (Icc a b) I]
        simp only [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hab]
        dsimp only [e, I]
        ring
      · rw [show B = I ×ˢ Icc a b from rfl,
          show (fun p => e (v p)) = (fun p : ℝ × ℝ => e p.1*(1 : ℝ)) by simp [v],
          setIntegral_prod_mul (μ := volume) (ν := volume) e (fun _ : ℝ => (1 : ℝ)) I (Icc a b)]
        simp only [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hab]
        dsimp only [e, I]
        ring

#print axioms fixed_truth_remote_population_cost

end GW.LEANFULLB
