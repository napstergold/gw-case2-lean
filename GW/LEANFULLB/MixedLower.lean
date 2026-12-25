import GW.LEANFULLB.LowerSampleEvents
import GW.LEANFULLB.ReciprocalEvent
import GW.LEANFULLB.MixedClock

/-! The lower rate in Theorem 5 on the ordinary mixed quantile experiment. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open LEANFBALL (weightedError)
open private validCDF_of_isCDF from GW.LEANFULLB.ScoreCentering
open private mixed_density_caps from GW.LEANFULLB.MixedBand
open private supError_clock_eq from GW.LEANFULLB.MixedFibre

/-- One interior point of positive diagonal density suffices for the lower
bound on an interval. The event covers every maximizing CDF. -/
theorem mixed_quantile_supnorm_lower {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {v₀ y v₁ : ℝ}
    (hv₀ : 0 < v₀) (hvy : y ∈ Ioo v₀ v₁) (hv₁ : v₁ < 1) (hdiag : 0 < J (y,y)) :
    ∃ c > 0, ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      mixedSamples μ n {row | ∃ F ∈ maximizingCDFs row,
        supError (Icc v₀ v₁) F id < c*cubeRate n} ≤ ENNReal.ofReal δ := by
  obtain ⟨l, u, ε, c, C, hl, hlu, hu, hε, hc, hC, hsamples⟩ :=
    mixed_lower_sample_events hμ hv₀ hvy hv₁ hdiag
  let d := min ((l-v₀)/4) ((v₁-u)/4)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  obtain ⟨A, hA, hrecip⟩ := eventual_mixed_reciprocal_budget hμ hε hd hC
  let η := min (1/8) (c/(8*A))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₈ : η ≤ 1/8 := min_le_left _ _
  have hAη : A*η ≤ c/8 := by
    have H := mul_le_mul_of_nonneg_left (min_le_right (1/8) (c/(8*A))) hA.le
    exact H.trans_eq (by field_simp [hA.ne']; ring)
  obtain ⟨M, hM, _, _, hmJ⟩ := mixed_density_caps hμ
  obtain ⟨e, he, hcut⟩ := eventually_interior_window_cutoffs (hv₀.trans hl) hlu (hu.trans hv₁) hε
  have hnTop := tendsto_natCast_atTop_atTop (R := ℝ)
  have hhTop := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp hnTop).const_mul ε
  rw [mul_zero] at hhTop
  have hgap : Tendsto (fun n : ℕ => (n : ℝ)^(-(1/12) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/12)).comp hnTop
  have hcomp := (tendsto_window_compensator_ratio hε).const_mul (4*M)
  rw [mul_zero] at hcomp
  refine ⟨η*ε, mul_pos hη hε, ?_⟩
  intro δ hδ
  obtain ⟨B, _, hfixed⟩ := hsamples δ hδ
  filter_upwards [hfixed, hrecip B (show 0 < c/8 by positivity), hcut,
    eventually_window_geometry (ε := ε) hlu, hnTop.eventually_gt_atTop 1,
    hhTop.eventually_le_const (show 0 < min d e by positivity), hgap.eventually_le_const he,
    hcomp.eventually_le_const (show 0 < c/8 by positivity)]
    with n hfixed hrecip hcut hgeom hn hsmall hgap hcomp
  let h := ε*cubeRate n
  let L := Real.log n
  let b := h*L^(1/4 : ℝ)
  let H := (n : ℝ)*h^3*L
  rcases hcut with ⟨hh, h4, hbD, _, hlo, hhi, _⟩
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hL : 0 < L := Real.log_pos hn
  have hH : 0 < H := by dsimp only [H]; positivity
  have hb : 0 < b := (by positivity : 0 < 4*h).trans h4
  have hbe : b ≤ e := hbD.trans hgap
  have hcomp' : (n : ℝ)*(4*M*h^2*b) ≤ (c/8)*H := by
    change (4*M)*(((n : ℝ)*h^2*b)/H) ≤ c/8 at hcomp
    rw [← mul_div_assoc, div_le_iff₀ hH] at hcomp
    linarith only [hcomp]
  obtain ⟨bad, _, hgood, hmeasure⟩ := hfixed
  refine (measure_mono (t := bad) ?_).trans hmeasure
  rintro row ⟨F, hF, herr⟩
  by_contra hnot
  obtain ⟨hlegal, hrect, hfitball, hgrid, j, hscore⟩ := hgood row hnot
  obtain ⟨hmass, hweighted⟩ := hfitball F hF
  have hvalid := validCDF_of_isCDF hF.1
  let a := windowCenter l n j
  have hcen : a ∈ Icc l u := hgeom.2.1 j
  have hleft : v₀+2*d ≤ a-2*h := by
    have hd₀ : d ≤ (l-v₀)/4 := min_le_left _ _
    have hs : h ≤ d := hsmall.trans (min_le_left _ _)
    linarith only [hcen.1, hd₀, hs]
  have hright : a+2*h ≤ v₁-2*d := by
    have hd₁ : d ≤ (v₁-u)/4 := min_le_right _ _
    have hs : h ≤ d := hsmall.trans (min_le_left _ _)
    linarith only [hcen.2, hd₁, hs]
  have hbounded : BddAbove ((fun t => |F t-id t|) '' Icc v₀ v₁) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Ioo 0 1 := ⟨hv₀.trans_le ht.1, ht.2.trans_lt hv₁⟩
    change |F t-t| ≤ 1
    exact abs_le.mpr ⟨by linarith only [(hvalid.2 t ht').1, ht'.2],
      by linarith only [(hvalid.2 t ht').2, ht'.1]⟩
  have hfit (t : ℝ) (ht : t ∈ Icc v₀ v₁) : |F t-t| ≤ η*h :=
    (le_csSup hbounded ⟨t, ht, rfl⟩).trans (herr.le.trans_eq (by dsimp [h]; ring))
  have hfit₈ (t : ℝ) (ht : t ∈ Icc v₀ v₁) : |F t-t| ≤ h/8 :=
    (hfit t ht).trans ((mul_le_mul_of_nonneg_right hη₈ hh.le).trans_eq (by ring))
  have hwin : Ioc (a-2*h) (a+2*h) ⊆ Icc (v₀+2*d) (v₁-2*d) :=
    fun _ h => ⟨hleft.trans h.1.le, h.2.trans hright⟩
  have hoff : ∀ t ∉ Ioc (a-2*h) (a+2*h), windowBump a h (F t) = 0 := by
    intro t ht
    have hpos : 0 < h := hh
    have hordered : a-2*h ≤ a+2*h := by linarith only [hpos]
    have hL : v₀ ≤ a-2*h := by linarith only [hleft, hd]
    have hR : a+2*h ≤ v₁ := by linarith only [hright, hd]
    refine fitted_tent_support (a := a) (h := h) hvalid.1 hh (hη₈.trans (by norm_num)) ?_ ?_ ht
    · exact hfit (a-2*h) ⟨hL, hordered.trans hR⟩
    · exact hfit (a+2*h) ⟨hL.trans hordered, hR⟩
  have h₀ : windowBump a h 0 = 0 := windowBump_zero (by
    have H := hlo j
    rw [show 0-a = -a by ring, abs_neg, abs_of_nonneg (by linarith)]
    linarith)
  have h₁ : windowBump a h 1 = 0 := windowBump_zero (by
    have H := hhi j
    rw [abs_of_nonneg (by linarith)]
    linarith)
  have hecut : 4*(η*h) ≤ b :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hh.le (hη₈.trans (by norm_num)))
      (by norm_num : (0 : ℝ) ≤ 4)).trans h4.le
  have hcost := hrecip hlegal hrect hv₀.le (hvy.1.trans hvy.2).le hv₁.le hη.le
    (hη₈.trans (by norm_num)) hecut hwin (hgrid j).2.le hF.1 hweighted hfit hoff
  have hbudget : n*(4*M*h^2*b) + (c/8)*H + (A*η+c/8)*H < c*H := by
    have hηcost := mul_le_mul_of_nonneg_right hAη hH.le
    nlinarith only [hcomp', hηcost, mul_pos hc hH]
  let f := fun x => fullRetainedWeight a h b x * windowBump a h (F (retainedCellEndpoint a h x))
  let P := (cellBase μ).withDensity (fun x => ENNReal.ofReal (cellMass id x))
  have hcenter := hscore F hvalid.1 hfit₈
  change c*H ≤ (∑ i, f (row i)) - ∫ x, f x ∂((n : ℝ≥0∞) • P) at hcenter
  rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul] at hcenter
  have hmean := mul_le_mul_of_nonneg_left
    (mixed_retained_oracle_mean_lower hμ hh.le hb h4 hbe (hlo j) (hhi j) hM hmJ hF.1 h₀ h₁ hoff)
    (Nat.cast_nonneg (α := ℝ) n)
  exact no_maximizing_fit_of_window_budget hlegal hF hmass h4 h₀ h₁ hoff hcenter
    (by simpa only [mul_neg, neg_mul] using hmean) (hgrid j).1.le hcost hbudget

#print axioms mixed_quantile_supnorm_lower

/-- Transfer the lower bound to original time over the full maximizing fibre. -/
theorem mixed_original_supnorm_lower {a b l u : ℝ} (ν : ProbabilityMeasure ℝ) {f : ℝ → ℝ}
    (hf : EventDensity a b ν f) {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) (hal : a < l) (hlu : l < u) (hub : u < b)
    (hdiag : ∀ t ∈ Icc l u, 0 < J (cdf (ν : Measure ℝ) t, cdf (ν : Measure ℝ) t)) :
    ∃ c > 0, ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      mixedSamples μ n {row | ∃ F ∈ mixedOriginalMaximizers a b ν row,
        supError (Icc l u) F (cdf (ν : Measure ℝ)) < c*cubeRate n} ≤ ENNReal.ofReal δ := by
  obtain ⟨e, he, ha, hb⟩ := eventDensity_orderIso (hal.trans (hlu.trans hub)) ν hf
  let y := (l+u)/2
  have hy : y ∈ Ioo l u := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hK : Icc l u ⊆ Icc a b := fun _ ht => ⟨hal.le.trans ht.1, ht.2.trans hub.le⟩
  have hp : 0 < J (e y,e y) := by
    rw [he (hK (Ioo_subset_Icc_self hy))]
    exact hdiag y (Ioo_subset_Icc_self hy)
  obtain ⟨c, hc, hlower⟩ := mixed_quantile_supnorm_lower hμ
    (ha ▸ e.strictMono hal) ⟨e.strictMono hy.1, e.strictMono hy.2⟩ (hb ▸ e.strictMono hub) hp
  refine ⟨c, hc, fun δ hδ => ?_⟩
  filter_upwards [hlower δ hδ] with n hn
  refine (measure_mono_ae ?_).trans hn
  filter_upwards [mixed_ae_maximizers_transport ν e he ha hb μ n hμ.1] with row hrow
  rintro ⟨F, hF, hclose⟩
  refine ⟨F ∘ e.symm, (hrow F).mp hF, ?_⟩
  rwa [← e.image_Icc l u, supError_clock_eq ν e he hK]

#print axioms mixed_original_supnorm_lower

end GW.LEANFULLB
