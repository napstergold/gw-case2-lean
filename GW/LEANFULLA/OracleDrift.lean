import GW.LEANFULLA.OracleInformation

/-! The drift from a moving trial level on a retained mixed prefix. -/

open Filter Function MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANFBALL2
open LEANG1 (orderedTriangle)
open private integrable_of_abs_le measurableSet_triangle from GW.LEANFULLA.InformationPairing
open private oracleLowerDensity oracleUpperDensity from GW.LEANFULLA.OracleMoments
open private mixed_density_caps from GW.LEANFULLB.MixedBand
open private lowerRetention upperRetention from GW.LEANFULLA.OracleInformation

private abbrev U := Ioo (0 : ℝ) 1
private abbrev T := orderedTriangle 0 1
private abbrev V : Measure ℝ := volume.restrict U

private theorem integrable_cut_partner {J : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hJ : Measurable (T.indicator J)) (hCJ : ∀ p ∈ T, |J p| ≤ C)
    {P : ℝ → ℝ × ℝ} (hP : Measurable P) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hM : 0 ≤ M)
    (hMg : ∀ v, P v ∈ T ∩ E → |g (P v)| ≤ M) :
    Integrable (fun v => (T ∩ E).indicator (fun p => J p * g p) (P v)) V := by
  classical
  letI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have he (v : ℝ) : (T ∩ E).indicator (fun p => J p * g p) (P v) =
      E.indicator (fun p => T.indicator J p * g p) (P v) := by
    by_cases hp : P v ∈ T <;> by_cases h : P v ∈ E <;> simp [hp, h]
  apply integrable_of_abs_le (M := C*M)
  · simp_rw [he]
    exact ((hJ.mul hg).indicator hE).comp hP
  · exact ae_of_all _ fun v => by
      by_cases hv : P v ∈ T ∩ E
      · rw [indicator_of_mem hv, abs_mul]
        exact mul_le_mul (hCJ _ hv.1) (hMg _ hv) (abs_nonneg _) hC
      · simp [hv, mul_nonneg hC hM]

/-- The shift in the mean between the true and trial levels is exactly a
linear displacement times the retained information. -/
theorem mixed_retained_row_shift {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y b w t : ℝ} (hb : 0 < b)
    (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y) (ht : |t-y| ≤ b/2) (hw : |w-y| ≤ b/2) :
    mixedOracleMomentDensity s₀ s₁ J y b (fun _ => w) 0 t =
      mixedOracleMomentDensity s₀ s₁ J y b id 0 t +
        (t-w)*mixedOracleInformation s₀ s₁ J y b w t := by
  classical
  obtain ⟨C, hC, _, _, hCJ⟩ := mixed_density_caps hμ
  have hT : T ⊆ closedTriangle 0 1 := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  have hJ : Measurable (T.indicator J) := by
    rw [← piecewise_eq_indicator]
    exact (hμ.2.2.2.2.2.1.continuousOn.mono hT).measurable_piecewise continuousOn_const measurableSet_triangle
  have hcap (p : ℝ × ℝ) (hp : p ∈ T) : |J p| ≤ C := by
    rw [abs_of_nonneg (hμ.2.2.2.2.2.2.1 p (hT hp))]
    exact hCJ p hp
  have hwU : w ∈ U := ⟨by linarith [(abs_le.mp hw).1], by linarith [(abs_le.mp hw).2]⟩
  have htU : t ∈ U := ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have hden {d : ℝ} (hd : b/2 ≤ d) : |1/d| ≤ 2/b := by
    rw [abs_of_nonneg (div_nonneg zero_le_one ((half_pos hb).le.trans hd)),
      show 2/b = 1/(b/2) by ring]
    exact div_le_div_of_nonneg_left zero_le_one (half_pos hb) hd
  have hgap (p : ℝ × ℝ) (hp : p ∈ T) : |p.2-p.1| ≤ 1 := by
    rw [abs_of_pos (sub_pos.mpr hp.2.2)]
    linarith [hp.1.1, hp.2.1.2]
  have hlow (v : ℝ) (hv : y+b ≤ v) (z : ℝ) (hz : |z-y| ≤ b/2) : b/2 ≤ v-z := by
    linarith [(abs_le.mp hz).2]
  have hupp (v : ℝ) (hv : v ≤ y-b) (z : ℝ) (hz : |z-y| ≤ b/2) : b/2 ≤ z-v := by
    linarith [(abs_le.mp hz).1]
  have hLo (z : ℝ) (hz : |z-y| ≤ b/2) :
      Integrable (fun v => oracleLowerDensity J y b (fun _ => z) 0 (t,v)) V := by
    refine (integrable_cut_partner (P := fun v => (t,v)) (E := {p | y+b ≤ p.2})
      (g := fun p => (p.2-p.1)*(1/(z-p.2))) hC hJ hcap (measurable_const.prodMk measurable_id)
      (measurableSet_le measurable_const measurable_snd)
      ((measurable_snd.sub measurable_fst).mul
        (measurable_const.div (measurable_const.sub measurable_snd))) (show 0 ≤ 2/b by positivity)
      ?_).congr ?_
    · intro v hv
      have hrec := hden (hlow v hv.2 z hz)
      change |(v-t) * (1/(z-v))| ≤ 2/b
      rw [show 1/(z-v) = -(1/(v-z)) by rw [one_div, one_div, ← inv_neg, neg_sub],
        abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_right (hgap _ hv.1) (abs_nonneg _)).trans (by simpa using hrec)
    · exact ae_of_all _ fun v => by simp [oracleLowerDensity, mul_assoc, div_eq_mul_inv]
  have hUp (z : ℝ) (hz : |z-y| ≤ b/2) :
      Integrable (fun v => oracleUpperDensity J y b (fun _ => z) 0 (v,t)) V := by
    refine (integrable_cut_partner (P := fun v => (v,t)) (E := {p | p.1 ≤ y-b})
      (g := fun p => (p.2-p.1)*(1/(z-p.1))) hC hJ hcap (measurable_id.prodMk measurable_const)
      (measurableSet_le measurable_fst measurable_const)
      ((measurable_snd.sub measurable_fst).mul
        (measurable_const.div (measurable_const.sub measurable_fst))) (show 0 ≤ 2/b by positivity)
      ?_).congr ?_
    · intro v hv
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hgap _ hv.1) (abs_nonneg _)).trans
        (by simpa only [one_mul] using hden (hupp v hv.2 z hz))
    · exact ae_of_all _ fun v => by simp [oracleUpperDensity, mul_assoc, div_eq_mul_inv]
  have hLS :
      Integrable (fun v => (lowerRetention y b).indicator (fun p => J p/(p.2-w)) (t,v)) V := by
    apply (integrable_cut_partner (P := fun v => (t,v)) (E := {p | y+b ≤ p.2})
      (g := fun p => 1/(p.2-w)) hC hJ hcap (measurable_const.prodMk measurable_id)
      (measurableSet_le measurable_const measurable_snd)
      (measurable_const.div (measurable_snd.sub measurable_const))
      (show 0 ≤ 2/b by positivity) (fun v hv => hden (hlow v hv.2 w hw))).congr
    exact ae_of_all _ fun v => by simp [lowerRetention, div_eq_mul_inv]
  have hRS :
      Integrable (fun v => (upperRetention y b).indicator (fun p => J p/(w-p.1)) (v,t)) V := by
    apply (integrable_cut_partner (P := fun v => (v,t)) (E := {p | p.1 ≤ y-b})
      (g := fun p => 1/(w-p.1)) hC hJ hcap (measurable_id.prodMk measurable_const)
      (measurableSet_le measurable_fst measurable_const)
      (measurable_const.div (measurable_const.sub measurable_fst))
      (show 0 ≤ 2/b by positivity) (fun v hv => hden (hupp v hv.2 w hw))).congr
    exact ae_of_all _ fun v => by simp [upperRetention, div_eq_mul_inv]
  have hleft :
      (∫ v, oracleLowerDensity J y b (fun _ => w) 0 (t,v) ∂V) =
        (∫ v, oracleLowerDensity J y b id 0 (t,v) ∂V) +
          (t-w)*(∫ v, (lowerRetention y b).indicator (fun p => J p/(p.2-w)) (t,v) ∂V) := by
    have hi : Integrable (fun v => oracleLowerDensity J y b id 0 (t,v)) V := hLo t ht
    have hs := integral_add hi (hLS.const_mul (t-w))
    rw [← integral_const_mul, ← hs]
    apply integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : (t,v) ∈ lowerRetention y b
    · have hu : t < v := hv.1.2.2
      have hwv : w < v := by linarith [hlow v hv.2 w hw]
      have he := mixed_oracle_gap_secant hu.ne hwv.ne
        (mul_pos_of_neg_of_neg (sub_neg.mpr hu) (sub_neg.mpr hwv))
      simp only [abs_of_neg (sub_neg.mpr hu), abs_of_neg (sub_neg.mpr hwv), neg_sub] at he
      have hp : (t,v) ∈ T ∩ {p : ℝ × ℝ | y+b ≤ p.2} := hv
      simp only [oracleLowerDensity, indicator_of_mem hp, indicator_of_mem hv, zero_add, pow_one, id_eq]
      linear_combination J (t,v) * he
    · have hp : (t,v) ∉ T ∩ {p : ℝ × ℝ | y+b ≤ p.2} := hv
      simp only [oracleLowerDensity, indicator_of_not_mem hp, indicator_of_not_mem hv, mul_zero, add_zero]
  have hright :
      (∫ v, oracleUpperDensity J y b (fun _ => w) 0 (v,t) ∂V) =
        (∫ v, oracleUpperDensity J y b id 0 (v,t) ∂V) +
          (t-w)*(∫ v, (upperRetention y b).indicator (fun p => J p/(w-p.1)) (v,t) ∂V) := by
    have hi : Integrable (fun v => oracleUpperDensity J y b id 0 (v,t)) V := hUp t ht
    have hs := integral_add hi (hRS.const_mul (t-w))
    rw [← integral_const_mul, ← hs]
    apply integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : (v,t) ∈ upperRetention y b
    · have hu : v < t := hv.1.2.2
      have hwv : v < w := by linarith [hupp v hv.2 w hw]
      have he := mixed_oracle_gap_secant hu.ne' hwv.ne'
        (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hwv))
      rw [abs_of_pos (sub_pos.mpr hu), abs_of_pos (sub_pos.mpr hwv)] at he
      have hp : (v,t) ∈ T ∩ {p : ℝ × ℝ | p.1 ≤ y-b} := hv
      simp only [oracleUpperDensity, indicator_of_mem hp, indicator_of_mem hv, zero_add, pow_one, id_eq]
      linear_combination J (v,t) * he
    · have hp : (v,t) ∉ T ∩ {p : ℝ × ℝ | p.1 ≤ y-b} := hv
      simp only [oracleUpperDensity, indicator_of_not_mem hp, indicator_of_not_mem hv, mul_zero, add_zero]
  unfold mixedOracleMomentDensity mixedOracleInformation
  simp only [id_eq, zero_add, pow_one]
  rw [hleft, hright]
  have h₀ : s₀ t*t*(1/t) = s₀ t := by field_simp [htU.1.ne']
  have h₁ : s₁ t*(1-t)*(1/(t-1)) = -s₁ t := by
    field_simp [sub_ne_zero.mpr htU.2.ne]
    ring
  rw [h₀, h₁]
  linear_combination mixed_oracle_tail_secant (t := t) (s₀ := s₀ t) (s₁ := s₁ t) hwU

#print axioms mixed_retained_row_shift

end GW.LEANFULLA
