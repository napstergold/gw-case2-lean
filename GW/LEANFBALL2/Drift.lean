import GW.LEANFBALL2.Population
import GW.LEANFBALL2.Margin
import GW.LEANK1.Moving

/-! Positive population drift and the logarithmic second moment of the
retained preliminary score, with the exact comparison-window endpoints. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFBALL2

open LEANG1 LEANMIX LEANH2 LEANJ1 LEANFBALL

noncomputable section

open private signed_density_bias from GW.LEANJ1.Drift
open private center_rows_le_information from GW.LEANK1.Moving
open private rightRow leftRow from GW.LEANJ2.SecondMoment

private theorem preliminary_geometry {y Δ b c t : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (ht : t ∈ preliminaryPrefix y Δ c) :
    |t-y| ≤ b/2 ∧ |comparisonLevel y Δ t-y| ≤ b/2 ∧
      Δ/16 ≤ t-comparisonLevel y Δ t := by
  have h := ht.1
  unfold comparisonWindow at h
  unfold comparisonLevel
  exact ⟨abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩,
    abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩,by linarith [h.1]⟩

private theorem measurable_preliminaryPrefix (y Δ c : ℝ) :
    MeasurableSet (preliminaryPrefix y Δ c) := measurableSet_Ico.inter measurableSet_Iic

private theorem measurable_comparisonLevel (y Δ : ℝ) :
    Measurable (comparisonLevel y Δ) :=
  (measurable_id.add measurable_const).div_const _

/-- A positive local density and a logarithmic annulus force a strictly
positive mean density on every retained preliminary prefix. The omission
bias is compared to the drift before integration. -/
theorem preliminary_oracle_mean_lower (μ : Measure (Schedule 1)) [IsFiniteMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M κ q y Δ b D c L rate : ℝ} (hM : ∀ p, |J p| ≤ M)
    (hq : 0 < q) (hy₀ : q ≤ y) (hy₁ : q ≤ 1-y)
    (hΔ : 0 < Δ) (hb : 10*Δ ≤ b) (hbq : b ≤ q)
    (hD : b ≤ D) (hD₁ : D ≤ 1-y) (hκ : 0 < κ)
    (hL : 0 < L) (hrate : 0 < rate) (hlog : rate*L ≤ Real.log (D/b))
    (hpositive : ∀ t ∈ preliminaryPrefix y Δ c, ∀ v ∈ Icc b D, κ ≤ J (t,y+v))
    (hc : y ≤ c) (hbias : 4*M*b ≤ κ*rate*Δ*L/48) :
    κ*rate*Δ^2*L/384 ≤ ∫ o : Observation,
      movingOracle y b (preliminaryPrefix y Δ c) (comparisonLevel y Δ)
        (visitPair o.1) o.2 ∂observationLaw μ id := by
  let S := preliminaryPrefix y Δ c
  let w := comparisonLevel y Δ
  have hb₀ : 0 < b := by linarith
  have hby := hbq.trans hy₀
  have hby' := hbq.trans hy₁
  have hS : MeasurableSet S := measurable_preliminaryPrefix ..
  have ht (t : ℝ) (ht : t ∈ S) := preliminary_geometry hΔ hb ht
  have hSI : S ⊆ Ioo (0 : ℝ) 1 := fun t h => by
    have ht' := abs_le.mp (ht t h).1
    exact ⟨by linarith,by linarith⟩
  obtain ⟨hmean,hI⟩ := moving_cell_mean μ hJ hμ (fun p _ => hM p) hb₀ hby hby'
    hS hSI (fun t h => (ht t h).1) (measurable_comparisonLevel y Δ) (fun t h => (ht t h).2.1)
  rw [hmean]
  let A := κ*rate*Δ*L/48
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpoint (t : ℝ) (hh : t ∈ S) : A ≤ signedDensity J y b 1 (w t) t := by
    obtain ⟨ht',hw,hw'⟩ := ht t hh
    have hclose : t ∈ Ioo (y-b) (y+b) := by
      have H := abs_le.mp ht'
      exact ⟨by linarith [H.1],by linarith [H.2]⟩
    have hβ := (abs_le.mp (signed_density_bias (fun p _ => hM p) zero_le_one hb₀.le hclose)).1
    rw [mul_one] at hβ
    have hinfo := (preliminary_information hJ hM hκ.le hq hy₀ hy₁ hb₀ hbq hD hD₁
      hw ht' (hpositive t hh)).1
    have hlog' := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 2*κ/3 by positivity)
    have hI₁ : (2*κ/3)*(rate*L) ≤ information J y b (w t) t := hlog'.trans hinfo
    have hprod : (Δ/16)*((2*κ/3)*(rate*L)) ≤
        (t-w t)*information J y b (w t) t :=
      mul_le_mul hw' hI₁ (by positivity) (by linarith)
    rw [signed_density_eq hJ (fun p _ => hM p) zero_le_one hb₀ hw hby hby' ht', one_mul]
    dsimp [A] at *
    have hid : Δ/16*(2*κ/3*(rate*L)) = 2*(κ*rate*Δ*L/48) := by ring
    linarith only [hβ,hprod,hid,hbias]
  have hfin : (volume : Measure ℝ) S ≠ ∞ :=
    ((measure_mono (show S ⊆ comparisonWindow y Δ from fun _ ht => ht.1)).trans_lt
      measure_Ico_lt_top).ne
  have hlen : ENNReal.ofReal (Δ/8) ≤ (volume : Measure ℝ) S := by
    have hsub : Ico (y-Δ/8) y ⊆ S := fun t h =>
      ⟨⟨h.1,by linarith [h.2]⟩,h.2.le.trans hc⟩
    simpa [Real.volume_Ico, show y-(y-Δ/8)=Δ/8 by ring] using
      (measure_mono (μ := (volume : Measure ℝ)) hsub)
  have hlen' : Δ/8 ≤ (volume : Measure ℝ).real S := by
    simpa [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ Δ/8 by positivity)] using
      ENNReal.toReal_mono hfin hlen
  calc
    _ = (Δ/8)*A := by dsimp [A]; ring
    _ ≤ (volume : Measure ℝ).real S * A := mul_le_mul_of_nonneg_right hlen' hA
    _ = ∫ _ in S, A := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := setIntegral_mono_on (integrableOn_const.2 (Or.inr (lt_top_iff_ne_top.mpr hfin))) hI hS hpoint

private theorem movingOracle_abs_mono {S T : Set ℝ} (hST : S ⊆ T)
    {y b : ℝ} {w : ℝ → ℝ} (hb : 0 < b) (hT : ∀ t ∈ T, |t-y| ≤ b/2)
    (p : ℝ × ℝ) (j : Fin 3) :
    |movingOracle y b S w p j| ≤ |movingOracle y b T w p j| := by
  classical
  unfold movingOracle
  by_cases hj : j = 0
  · by_cases h : p.1 ∈ S
    · simp [hj, h, hST h]
    · simp [hj,h]
  by_cases hm : j = 1
  · by_cases hl : p.1 ∈ S ∧ y+b ≤ p.2
    · simp [hj,hm,hl,show p.1 ∈ T ∧ y+b ≤ p.2 from ⟨hST hl.1,hl.2⟩]
    · by_cases hr : p.2 ∈ S ∧ p.1 ≤ y-b
      · have hno : ¬ (p.1 ∈ T ∧ y+b ≤ p.2) := fun h => by
          linarith [h.2,(abs_le.mp (hT p.2 (hST hr.1))).2]
        simp [hj,hm,hl,hr,hno,show p.2 ∈ T ∧ p.1 ≤ y-b from ⟨hST hr.1,hr.2⟩]
      · simp [hj,hm,hl,hr]
  · by_cases h : p.2 ∈ S
    · simp [hj,hm,h,hST h]
    · simp [hj,hm,h]

/-- A cell including either endpoint can be bounded by a strictly larger
half-open parent. No null-endpoint assumption on the realized sample is used. -/
theorem preliminary_oracle_second_moment (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M q y Δ b D c L Λ : ℝ} (hM : ∀ p, |J p| ≤ M)
    (hq : 0 < q) (hy₀ : q ≤ y) (hy₁ : q ≤ 1-y)
    (hΔ : 0 < Δ) (hb : 10*Δ ≤ b) (hbq : b ≤ q)
    (hD : b ≤ D) (hD₁ : D ≤ 1-y) (hJ₀ : ∀ p, 0 ≤ J p)
    (hL : 1 ≤ L) (hlog : Real.log (1/b) ≤ Λ*L) :
    (∫ o : Observation, movingOracle y b (preliminaryPrefix y Δ c)
        (comparisonLevel y Δ) (visitPair o.1) o.2 ^ 2 ∂observationLaw μ id) ≤
      26*(4*M/q + 4*M*Λ)*Δ*L := by
  classical
  let l := y-Δ/4
  let u := y+3*Δ
  let S := preliminaryPrefix y Δ c
  let W := Ioc l u
  let w := comparisonLevel y Δ
  let P := observationLaw μ id
  haveI : IsProbabilityMeasure P := observationLaw_probability μ validCDF_id
  have hMW : S ⊆ W := by
    intro t ht
    have h := ht.1
    unfold comparisonWindow at h
    exact ⟨by dsimp [l]; linarith [h.1], h.2.le⟩
  have hb₀ : 0 < b := by linarith
  have hby := hbq.trans hy₀
  have hby' := hbq.trans hy₁
  have hWt (t : ℝ) (ht : t ∈ W) : |t-y| ≤ b/2 := by
    change y-Δ/4 < t ∧ t ≤ y+3*Δ at ht
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hWw (t : ℝ) (ht : t ∈ W) : |w t-y| ≤ b/2 := by
    unfold w comparisonLevel
    change y-Δ/4 < t ∧ t ≤ y+3*Δ at ht
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hInt {Z : Set ℝ} (hZ : MeasurableSet Z) (hw : ∀ t ∈ Z, |w t-y| ≤ b/2) :
      Integrable (fun o : Observation => movingOracle y b Z w (visitPair o.1) o.2 ^ 2) P := by
    apply (integrable_const ((2/b)^2)).mono'
      (((measurable_movingOracle hZ (measurable_comparisonLevel y Δ) y b).pow_const 2).aestronglyMeasurable)
    exact ae_of_all _ fun o => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_movingOracle_le hb₀ hby hby' hw (visitPair o.1) o.2) 2
  have hp := integral_mono (hInt (measurable_preliminaryPrefix ..) (fun t ht => hWw t (hMW ht)))
    (hInt measurableSet_Ioc hWw) (fun o => by
      rw [← sq_abs (movingOracle y b S w (visitPair o.1) o.2),
        ← sq_abs (movingOracle y b W w (visitPair o.1) o.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (movingOracle_abs_mono hMW hb₀ hWt _ _) 2)
  refine hp.trans ((movingOracle_second_moment_le_fixed P hb₀ hby hby'
    (measurable_comparisonLevel y Δ) hWw).trans ?_)
  have hxy : |y-y| ≤ b/2 := by rw [sub_self, abs_zero]; positivity
  change 4 * (∫ o : Observation, retained y b 1 y l u (visitPair o.1) o.2 ^ 2 ∂observationLaw μ id) ≤ _
  rw [LEANJ2.retained_second_moment_rows μ hJ hμ (fun p _ => hM p) zero_le_one hb₀ hxy hby hby'
    (show y-b/2 ≤ l by dsimp [l]; linarith) (show u ≤ y+b/2 by dsimp [u]; linarith),
    one_pow, one_mul]
  have hN (t : ℝ) : 0 ≤ rightRow J y b y t + leftRow J y b y t := by
    unfold rightRow leftRow
    apply add_nonneg <;> apply integral_nonneg <;> intro v <;>
      dsimp only [Pi.zero_apply] <;> rw [indicator_apply] <;> split
    · rename_i hv
      apply mul_nonneg (NNReal.coe_nonneg _)
      unfold lowerKernel
      apply add_nonneg (mul_nonneg hv.1.1.le (sq_nonneg _))
      split
      · exact mul_nonneg (sub_nonneg.mpr hv.2.2.le) (sq_nonneg _)
      · exact le_rfl
    · exact le_rfl
    · rename_i hv
      apply mul_nonneg (NNReal.coe_nonneg _)
      unfold upperKernel
      apply add_nonneg (mul_nonneg (sub_nonneg.mpr hv.2.1.2.le) (sq_nonneg _))
      split
      · exact mul_nonneg (sub_nonneg.mpr hv.2.2.le) (sq_nonneg _)
      · exact le_rfl
    · exact le_rfl
  let C := 4*M/q + 4*M*Λ
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM (y,y))
  have hrow (t : ℝ) (ht : t ∈ W) : rightRow J y b y t + leftRow J y b y t ≤ 2*(C*L) := by
    refine (center_rows_le_information hJ hM hb₀ hby hby' (hWt t ht)).trans ?_
    have hinfo := (preliminary_information hJ hM (show 0 ≤ (0:ℝ) by norm_num) hq hy₀ hy₁
      hb₀ hbq hD hD₁ hxy (hWt t ht)
      (fun _ _ => hJ₀ _)).2
    have hlog' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4*M by positivity)
    have hconst := le_mul_of_one_le_right (show 0 ≤ 4*M/q by positivity) hL
    dsimp [C]
    linarith only [hinfo,hlog',hconst]
  have hI : (∫ t in W, rightRow J y b y t + leftRow J y b y t) ≤ (u-l)*(2*(C*L)) := by
    calc
      _ ≤ ∫ _ in W, 2*(C*L) := by
        apply integral_mono_of_nonneg (ae_of_all _ hN) (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hrow t ht
      _ = _ := by rw [← intervalIntegral.integral_of_le (show l ≤ u by dsimp [l,u]; linarith),
          intervalIntegral.integral_const, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left hI (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  dsimp [l,u,C]
  ring

#print axioms preliminary_oracle_mean_lower
#print axioms preliminary_oracle_second_moment

end
end GW.LEANFBALL2
