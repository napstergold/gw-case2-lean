import GW.LEANFULLA.OracleDrift
import GW.LEANFULLA.OracleBernstein
import GW.LEANFULLA.RowRegularity

/-! Population bounds for the preliminary comparison in ESM Lemma S7. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANFBALL2
open LEANG1 (orderedTriangle)
open private lowerRetention upperRetention from GW.LEANFULLA.OracleInformation
open private measurableSet_triangle from GW.LEANFULLA.InformationPairing
open private preliminary_geometry measurable_preliminaryPrefix measurable_comparisonLevel
  from GW.LEANFBALL2.Drift

private abbrev U := Ioo (0 : ℝ) 1
private abbrev T := orderedTriangle 0 1

private theorem triangle_subset_closed : T ⊆ closedTriangle 0 1 := fun _ hp =>
  ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩

/-- The information bounds only use values of the kernel on the design
triangle. A globally measurable version is obtained by extending it by zero. -/
theorem mixed_oracle_information_of_design {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {M κ q y b D w t : ℝ} (hJM : ∀ p ∈ T, J p ≤ M)
    (hs₀ : s₀ t ≤ M) (hs₁ : s₁ t ≤ M)
    (hκ : 0 ≤ κ) (hq : 0 < q) (hy₀ : q ≤ y) (hy₁ : q ≤ 1-y)
    (hb : 0 < b) (hbq : b ≤ q) (hD : b ≤ D) (hD₁ : D < 1-y)
    (hw : |w-y| ≤ b/2) (ht : |t-y| ≤ b/2)
    (hpositive : ∀ d ∈ Icc b D, κ ≤ J (t,y+d)) :
    (2*κ/3)*Real.log (D/b) ≤ mixedOracleInformation s₀ s₁ J y b w t ∧
      mixedOracleInformation s₀ s₁ J y b w t ≤ 4*M/q + 4*M*Real.log (1/b) := by
  classical
  obtain ⟨_, _, _, hs₀', hs₁', hJ, hJP, _, _, _, _⟩ := hμ
  let J₀ := T.indicator J
  have htU : t ∈ U := ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have hM : 0 ≤ M := (hs₀' t (Ioo_subset_Icc_self htU)).trans hs₀
  have hm : Measurable J₀ := by
    rw [show J₀ = T.piecewise J (fun _ => 0) by rfl]
    exact (hJ.continuousOn.mono triangle_subset_closed).measurable_piecewise
      continuousOn_const measurableSet_triangle
  have hnonneg (p : ℝ × ℝ) : 0 ≤ J₀ p := by
    by_cases hp : p ∈ T
    · simpa [J₀, hp] using hJP p (triangle_subset_closed hp)
    · simp [J₀, hp]
  have hcap (p : ℝ × ℝ) : J₀ p ≤ M := by
    by_cases hp : p ∈ T
    · simpa [J₀, hp] using hJM p hp
    · simp [J₀, hp, hM]
  have hann (d : ℝ) (hd : d ∈ Icc b D) : κ ≤ J₀ (t,y+d) := by
    have hp : (t,y+d) ∈ T := by
      change t ∈ U ∧ y+d ∈ U ∧ t < y+d
      exact ⟨htU, ⟨by linarith [hd.1], by linarith [hd.2]⟩,
        by linarith [(abs_le.mp ht).2, hd.1]⟩
    simpa [J₀, hp] using hpositive d hd
  have heq : mixedOracleInformation s₀ s₁ J₀ y b w t =
      mixedOracleInformation s₀ s₁ J y b w t := by
    unfold mixedOracleInformation
    congr 1
    · congr 1
      apply integral_congr_ae (ae_of_all _ fun v => ?_)
      by_cases hp : (t,v) ∈ lowerRetention y b
      · simp [hp, J₀, hp.1]
      · simp [hp]
    · apply integral_congr_ae (ae_of_all _ fun v => ?_)
      by_cases hp : (v,t) ∈ upperRetention y b
      · simp [hp, J₀, hp.1]
      · simp [hp]
  rw [← heq]
  exact mixed_oracle_information_bounds hm hnonneg hcap
    ⟨hs₀' t (Ioo_subset_Icc_self htU),hs₀⟩ ⟨hs₁' t (Ioo_subset_Icc_self htU),hs₁⟩
    hκ hq hy₀ hy₁ hb hbq hD hD₁.le hw ht hann

/-- Integrate the positive population drift over every comparison prefix
with cut at or to the right of the center. -/
theorem mixed_retained_prefix_drift {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {M κ q y Δ b D c L rate : ℝ}
    (hJM : ∀ p ∈ T, J p ≤ M) (hs₀ : ∀ t ∈ U, s₀ t ≤ M) (hs₁ : ∀ t ∈ U, s₁ t ≤ M)
    (hq : 0 < q) (hy₀ : q ≤ y) (hy₁ : q ≤ 1-y)
    (hΔ : 0 < Δ) (hb : 10*Δ ≤ b) (hbq : b ≤ q)
    (hD : b ≤ D) (hD₁ : D < 1-y) (hκ : 0 < κ)
    (hL : 0 < L) (hrate : 0 < rate) (hlog : rate*L ≤ Real.log (D/b))
    (hpositive : ∀ t ∈ preliminaryPrefix y Δ c, ∀ d ∈ Icc b D, κ ≤ J (t,y+d))
    (hc : y ≤ c) (hbias : 4*M*b ≤ κ*rate*Δ*L/48) :
    κ*rate*Δ^2*L/384 ≤ ∫ o, mixedMovingOracle y b (preliminaryPrefix y Δ c)
      (comparisonLevel y Δ) o ∂cellLaw μ := by
  let S := preliminaryPrefix y Δ c
  let w := comparisonLevel y Δ
  have hb₀ : 0 < b := by linarith
  have hby := hbq.trans hy₀
  have hby' := hbq.trans hy₁
  have hS : MeasurableSet S := measurable_preliminaryPrefix ..
  have ht (t : ℝ) (ht : t ∈ S) := preliminary_geometry hΔ hb ht
  have hSU : S ⊆ U := fun t hh => by
    have ht' := abs_le.mp (ht t hh).1
    exact ⟨by linarith, by linarith⟩
  have hcap (p : ℝ × ℝ) (hp : p ∈ T) : |J p| ≤ M := by
    rw [abs_of_nonneg (hμ.2.2.2.2.2.2.1 p (triangle_subset_closed hp))]
    exact hJM p hp
  obtain ⟨hmean,hI⟩ := mixed_retained_moment hμ hb₀ hby hby'
    hS hSU (fun t h => (ht t h).1) (measurable_comparisonLevel y Δ)
    (fun t h => (ht t h).2.1) 0
  simp only [zero_add, pow_one] at hmean
  rw [hmean]
  let A := κ*rate*Δ*L/48
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpoint (t : ℝ) (hh : t ∈ S) : A ≤ mixedOracleMomentDensity s₀ s₁ J y b w 0 t := by
    obtain ⟨ht',hw,hw'⟩ := ht t hh
    have hclose : t ∈ Ioo (y-b) (y+b) :=
      ⟨by linarith [(abs_le.mp ht').1], by linarith [(abs_le.mp ht').2]⟩
    have hβ := (abs_le.mp (mixed_retained_true_level_bias hμ hb₀.le (hSU hh) hclose hcap)).1
    have hinfo := (mixed_oracle_information_of_design hμ hJM (hs₀ t (hSU hh)) (hs₁ t (hSU hh))
      hκ.le hq hy₀ hy₁ hb₀ hbq hD hD₁ hw ht' (hpositive t hh)).1
    have hlog' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*κ/3 by positivity)
    have hI₁ := hlog'.trans hinfo
    have hprod := mul_le_mul hw' hI₁
      (show 0 ≤ 2*κ/3*(rate*L) by positivity) (show 0 ≤ t-w t by linarith)
    have hshift := mixed_retained_row_shift hμ hb₀ hby hby' ht' hw
    have heq : mixedOracleMomentDensity s₀ s₁ J y b w 0 t =
        mixedOracleMomentDensity s₀ s₁ J y b (fun _ => w t) 0 t := rfl
    rw [heq, hshift]
    have hid : Δ/16*(2*κ/3*(rate*L)) = 2*(κ*rate*Δ*L/48) := by ring
    dsimp only [A]
    linarith only [hβ, hprod, hid, hbias]
  have hfin : (volume : Measure ℝ) S ≠ ∞ :=
    ((measure_mono (show S ⊆ comparisonWindow y Δ from fun _ ht => ht.1)).trans_lt
      measure_Ico_lt_top).ne
  have hlen : ENNReal.ofReal (Δ/8) ≤ (volume : Measure ℝ) S := by
    have hsub : Ico (y-Δ/8) y ⊆ S := fun _ h =>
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

#print axioms mixed_oracle_information_of_design
#print axioms mixed_retained_prefix_drift

end GW.LEANFULLA
