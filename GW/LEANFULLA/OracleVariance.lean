import GW.LEANFULLA.OraclePrefix

/-! The raw second moment of the mixed preliminary comparison score. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANFBALL2
open LEANG1 (orderedTriangle)
open private lowerRetention upperRetention from GW.LEANFULLA.OracleInformation
open private oracleLowerDensity oracleUpperDensity from GW.LEANFULLA.OracleMoments
open private integrable_cut_partner from GW.LEANFULLA.OracleDrift
open private triangle_subset_closed from GW.LEANFULLA.OraclePrefix
open private mixed_density_caps from GW.LEANFULLB.MixedBand
open private measurableSet_triangle from GW.LEANFULLA.InformationPairing
open private preliminary_geometry measurable_preliminaryPrefix measurable_comparisonLevel
  from GW.LEANFBALL2.Drift

private abbrev U := Ioo (0 : ℝ) 1
private abbrev T := orderedTriangle 0 1
private abbrev V : Measure ℝ := volume.restrict U

private theorem score_square_le {s u v : ℝ} (hs : 0 ≤ s) (hv : 0 < v) (hu : u ≤ 3*v) :
    s*u*(1/v)^2 ≤ 3*(s/v) := by
  calc
    _ = (s/v)*(u/v) := by ring
    _ ≤ (s/v)*3 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hv).2 hu) (div_nonneg hs hv.le)
    _ = _ := mul_comm _ _

private theorem partner_second_le {J : ℝ × ℝ → ℝ} {C b : ℝ}
    (hC : 0 ≤ C) (hJ : Measurable (T.indicator J))
    (hCJ : ∀ p ∈ T, |J p| ≤ C) (hJ₀ : ∀ p ∈ T, 0 ≤ J p)
    {P : ℝ → ℝ × ℝ} (hP : Measurable P)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hb : 0 < b) (hden : ∀ v, P v ∈ T ∩ E → b/2 ≤ g (P v))
    (hgap : ∀ v, P v ∈ T ∩ E → (P v).2-(P v).1 ≤ 3*g (P v)) :
    (∫ v, (T ∩ E).indicator (fun p => J p*(p.2-p.1)*(1/g p)^2) (P v) ∂V) ≤
      3 * ∫ v, (T ∩ E).indicator (fun p => J p/g p) (P v) ∂V := by
  classical
  have hi : Integrable (fun v => (T ∩ E).indicator (fun p => J p/g p) (P v)) V := by
    apply (integrable_cut_partner (P := P) (E := E) (g := fun p => 1/g p)
      hC hJ hCJ hP hE (measurable_const.div hg) (show 0 ≤ 2/b by positivity) ?_).congr
    · exact ae_of_all _ fun v => by simp [div_eq_mul_inv]
    · intro v hv
      have hp := (half_pos hb).le.trans (hden v hv)
      rw [abs_of_nonneg (div_nonneg zero_le_one hp), show 2/b = 1/(b/2) by ring]
      exact div_le_div_of_nonneg_left zero_le_one (half_pos hb) (hden v hv)
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg ?_ (hi.const_mul 3) ?_
  · exact ae_of_all _ fun v => by
      change 0 ≤ (T ∩ E).indicator (fun p => J p*(p.2-p.1)*(1/g p)^2) (P v)
      by_cases hp : P v ∈ T ∩ E
      · rw [indicator_of_mem hp]
        exact mul_nonneg (mul_nonneg (hJ₀ _ hp.1) (sub_nonneg.mpr hp.1.2.2.le)) (sq_nonneg _)
      · simp [hp]
  · exact ae_of_all _ fun v => by
      change (T ∩ E).indicator (fun p => J p*(p.2-p.1)*(1/g p)^2) (P v) ≤
        3 * (T ∩ E).indicator (fun p => J p/g p) (P v)
      by_cases hp : P v ∈ T ∩ E
      · simp only [indicator_of_mem hp]
        exact score_square_le (hJ₀ _ hp.1) ((half_pos hb).trans_le (hden v hp)) (hgap v hp)
      · simp [hp]

/-- A retained row has a raw second moment at most three times the
reciprocal information. The bound includes the first and last visit marks. -/
theorem mixed_retained_row_second_le {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y b t w : ℝ} (hb : 0 < b)
    (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y) (ht : |t-y| ≤ b/2) (hw : |w-y| ≤ b/2) :
    mixedOracleMomentDensity s₀ s₁ J y b (fun _ => w) 1 t ≤
      3*mixedOracleInformation s₀ s₁ J y b w t := by
  classical
  obtain ⟨C, hC, _, _, hCJ⟩ := mixed_density_caps hμ
  obtain ⟨_, _, _, hs₀, hs₁, hJ, hJP, _, _, _, _⟩ := hμ
  have hJm : Measurable (T.indicator J) := by
    rw [← piecewise_eq_indicator]
    exact (hJ.continuousOn.mono triangle_subset_closed).measurable_piecewise
      continuousOn_const measurableSet_triangle
  have hJ₀ (p : ℝ × ℝ) (hp : p ∈ T) := hJP p (triangle_subset_closed hp)
  have hJabs (p : ℝ × ℝ) (hp : p ∈ T) : |J p| ≤ C := by
    rw [abs_of_nonneg (hJ₀ p hp)]
    exact hCJ p hp
  have hlow (v : ℝ) (hv : y+b ≤ v) : b/2 ≤ v-w ∧ v-t ≤ 3*(v-w) :=
    ⟨by linarith [(abs_le.mp hw).2], by linarith [(abs_le.mp hw).2, (abs_le.mp ht).1]⟩
  have hupp (v : ℝ) (hv : v ≤ y-b) : b/2 ≤ w-v ∧ t-v ≤ 3*(w-v) :=
    ⟨by linarith [(abs_le.mp hw).1], by linarith [(abs_le.mp hw).1, (abs_le.mp ht).2]⟩
  have hleft := partner_second_le hC hJm hJabs hJ₀ (P := fun v => (t,v))
    (E := {p : ℝ × ℝ | y+b ≤ p.2}) (g := fun p => p.2-w)
    (measurable_const.prodMk measurable_id) (measurableSet_le measurable_const measurable_snd)
    (measurable_snd.sub measurable_const) hb
    (fun v hv => (hlow v hv.2).1) (fun v hv => (hlow v hv.2).2)
  have hright := partner_second_le hC hJm hJabs hJ₀ (P := fun v => (v,t))
    (E := {p : ℝ × ℝ | p.1 ≤ y-b}) (g := fun p => w-p.1)
    (measurable_id.prodMk measurable_const) (measurableSet_le measurable_fst measurable_const)
    (measurable_const.sub measurable_fst) hb
    (fun v hv => (hupp v hv.2).1) (fun v hv => (hupp v hv.2).2)
  have htI : t ∈ Icc 0 1 := ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have h₀ := score_square_le (hs₀ t htI) (show 0 < w by linarith [(abs_le.mp hw).1])
    (show t ≤ 3*w by linarith [(abs_le.mp ht).2, (abs_le.mp hw).1])
  have h₁ := score_square_le (hs₁ t htI) (show 0 < 1-w by linarith [(abs_le.mp hw).2])
    (show 1-t ≤ 3*(1-w) by linarith [(abs_le.mp ht).1, (abs_le.mp hw).2])
  have hsq (v a : ℝ) : (1/(v-a))^2 = (1/(a-v))^2 := by
    rw [show v-a = -(a-v) by ring, div_neg, neg_sq]
  unfold mixedOracleMomentDensity mixedOracleInformation
  simp only [show (1 : ℕ) + 1 = 2 by rfl, oracleLowerDensity, oracleUpperDensity, lowerRetention, upperRetention,
    hsq w 1]
  have hleft' :
      (∫ v, (T ∩ {p : ℝ × ℝ | y+b ≤ p.2}).indicator
        (fun p => J p * (p.2-p.1) * (1/(w-p.2))^2) (t,v) ∂V) =
      ∫ v, (T ∩ {p : ℝ × ℝ | y+b ≤ p.2}).indicator
        (fun p => J p * (p.2-p.1) * (1/(p.2-w))^2) (t,v) ∂V := by
    simp only [hsq w]
  rw [hleft']
  dsimp only at hleft hright
  linarith only [hleft, hright, h₀, h₁]

/-- The variance budget uses only the prefix length and the logarithmic row
bound, so it applies to every deterministic mesh cut. -/
theorem mixed_retained_prefix_second {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {M q y Δ b c L Λ : ℝ}
    (hM : 0 ≤ M) (hJM : ∀ p ∈ T, J p ≤ M)
    (hs₀ : ∀ t ∈ U, s₀ t ≤ M) (hs₁ : ∀ t ∈ U, s₁ t ≤ M)
    (hq : 0 < q) (hy₀ : q ≤ y) (hy₁ : q ≤ 1-y)
    (hΔ : 0 < Δ) (hb : 10*Δ ≤ b) (hbq : b ≤ q) (hby' : b < 1-y)
    (hL : 1 ≤ L) (hΛ : 0 ≤ Λ) (hlog : Real.log (1/b) ≤ Λ*L) :
    (∫ o, mixedMovingOracle y b (preliminaryPrefix y Δ c)
      (comparisonLevel y Δ) o ^ 2 ∂cellLaw μ) ≤ 10*(4*M/q + 4*M*Λ)*Δ*L := by
  let S := preliminaryPrefix y Δ c
  let w := comparisonLevel y Δ
  let B := 3*(4*M/q + 4*M*Λ)*L
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb₀ : 0 < b := by linarith
  have hby := hbq.trans hy₀
  have hS : MeasurableSet S := measurable_preliminaryPrefix ..
  have ht (t : ℝ) (ht : t ∈ S) := preliminary_geometry hΔ hb ht
  have hSU : S ⊆ U := fun t hh => by
    have ht' := abs_le.mp (ht t hh).1
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hmean,hI⟩ := mixed_retained_moment hμ hb₀ hby hby'.le
    hS hSU (fun t h => (ht t h).1) (measurable_comparisonLevel y Δ)
    (fun t h => (ht t h).2.1) 1
  rw [hmean]
  have hpoint (t : ℝ) (hh : t ∈ S) : mixedOracleMomentDensity s₀ s₁ J y b w 1 t ≤ B := by
    obtain ⟨ht',hw,_⟩ := ht t hh
    have hnonneg (d : ℝ) (hd : d ∈ Icc b b) : 0 ≤ J (t,y+d) := by
      have hp : (t,y+d) ∈ T := by
        change t ∈ U ∧ y+d ∈ U ∧ t < y+d
        exact ⟨hSU hh, ⟨by linarith [hd.1], by linarith [hd.2]⟩,
          by linarith [(abs_le.mp ht').2, hd.1]⟩
      exact hμ.2.2.2.2.2.2.1 _ (triangle_subset_closed hp)
    have hi := (mixed_oracle_information_of_design hμ hJM (hs₀ t (hSU hh)) (hs₁ t (hSU hh))
      (le_refl 0) hq hy₀ hy₁ hb₀ hbq le_rfl hby' hw ht' hnonneg).2
    have hrow := mixed_retained_row_second_le hμ hb₀ hby hby'.le ht' hw
    have hroweq : mixedOracleMomentDensity s₀ s₁ J y b w 1 t =
        mixedOracleMomentDensity s₀ s₁ J y b (fun _ => w t) 1 t := rfl
    rw [hroweq]
    have htail := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4*M/q by positivity)
    have hmid := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4*M by positivity)
    dsimp only [B]
    nlinarith only [hrow, hi, htail, hmid]
  have hsub : S ⊆ comparisonWindow y Δ := fun _ ht => ht.1
  have hfin : (volume : Measure ℝ) (comparisonWindow y Δ) < ∞ := measure_Ico_lt_top
  have hlen : (volume : Measure ℝ).real S ≤ 25*Δ/8 := by
    have h := ENNReal.toReal_mono hfin.ne (measure_mono (μ := (volume : Measure ℝ)) hsub)
    rwa [comparisonWindow, Real.volume_Ico,
      show y+3*Δ-(y-Δ/8) = 25*Δ/8 by ring, ENNReal.toReal_ofReal (by positivity)] at h
  calc
    _ ≤ ∫ _ in S, B := setIntegral_mono_on hI
      (integrableOn_const.2 (Or.inr ((measure_mono hsub).trans_lt hfin))) hS hpoint
    _ = (volume : Measure ℝ).real S * B := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (25*Δ/8)*B := mul_le_mul_of_nonneg_right hlen hB
    _ ≤ _ := by
      have hC : 0 ≤ (4*M/q + 4*M*Λ)*Δ*L := by positivity
      dsimp only [B]
      nlinarith only [hC]

#print axioms mixed_retained_row_second_le
#print axioms mixed_retained_prefix_second

end GW.LEANFULLA
