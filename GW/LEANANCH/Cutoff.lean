import GW.LEANANCH.Witness
import GW.LEANTILT.Population

open Set MeasureTheory
open scoped Topology ENNReal

namespace GW.LEANANCH

open GW.LEANANC (rowMeasure)

noncomputable def sharpAnchor (J : ℝ → ℝ → ℝ) (e : ℝ → ℝ) (y s D : ℝ) : ℝ :=
  ∫ x, ({x | |x - y| ∈ Icc s D} : Set ℝ).indicator
    (fun x => e x * J y x / |x - y|) x ∂rowMeasure

theorem unit_row_probability : IsProbabilityMeasure rowMeasure where
  measure_univ := by simp [rowMeasure, GW.LEANANC.unitInterval, Real.volume_Icc]

/-- Comparison on the original visit coordinate. A single nonnegative
envelope covers both transition bands without assumptions about how
the cutoffs behave outside their prescribed ranges. -/
theorem cutoff_to_sharp_anchor
    {J : ℝ → ℝ → ℝ} {e m χ ω : ℝ → ℝ} {y s D M K Δ E : ℝ}
    (hs : 0 < s) (hsD : 2 * s ≤ D)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I)
    (hχ0 : ∀ d ∈ I, χ d = 0) (hχ1 : ∀ d, 2 ≤ d → χ d = 1)
    (hω1 : ∀ d, d ≤ D → ω d = 1)
    (hJcap : ∀ x ∈ I, |J y x| ≤ M)
    (hJweight : ∀ x ∈ I, |J y x| ≤ K * Real.sqrt (m x))
    (hlocal : ∀ x ∈ I, |x - y| ≤ 2 * s → |e x| ≤ Δ)
    (hW : MemLp (fun x => e x * Real.sqrt (m x)) 2 rowMeasure)
    (hE : Real.sqrt (∫ x, (e x * Real.sqrt (m x)) ^ 2 ∂rowMeasure) ≤ E)
    (hsharp : Integrable (({x | |x - y| ∈ Icc s D} : Set ℝ).indicator
      (fun x => e x * J y x / |x - y|)) rowMeasure)
    (hcut : Integrable (fun x => e x * cutoffForcing J χ ω y s x) rowMeasure) :
    |sharpAnchor J e y s D - ∫ x, e x * cutoffForcing J χ ω y s x ∂rowMeasure| ≤
      4 * M * Δ + (K / D) * E := by
  letI := unit_row_probability
  have hD : 0 < D := (by positivity : 0 < 2 * s).trans_le hsD
  let band := Icc (y - 2 * s) (y + 2 * s)
  let near := band.indicator (fun _ => M * Δ / s)
  let W := fun x => e x * Real.sqrt (m x)
  have hnear : Integrable near rowMeasure := (integrable_const _).indicator measurableSet_Icc
  have hfar : Integrable (fun x => (K / D) * |W x|) rowMeasure :=
    (hW.integrable (by norm_num)).abs.const_mul _
  have hpt : ∀ᵐ x ∂rowMeasure,
      |({x | |x - y| ∈ Icc s D} : Set ℝ).indicator
        (fun x => e x * J y x / |x - y|) x - e x * cutoffForcing J χ ω y s x| ≤
      near x + (K / D) * |W x| := by
    filter_upwards [GW.LEANANC.ae_mem_interval] with x hx
    let d := |x - y|
    let z := e x * J y x / d
    have hform : e x * cutoffForcing J χ ω y s x = z * χ (d / s) * ω d := by
      unfold cutoffForcing z d
      ring
    rw [hform]
    change |({x | |x - y| ∈ Icc s D} : Set ℝ).indicator
      (fun x => e x * J y x / |x - y|) x - z * χ (d / s) * ω d| ≤ _
    have hnn : 0 ≤ near x := indicator_nonneg (fun _ _ => by positivity) _
    have hfn : 0 ≤ (K / D) * |W x| := by positivity
    by_cases hsmall : d < s
    · rw [indicator_of_not_mem (show x ∉ {t : ℝ | |t - y| ∈ Icc s D} from fun h => (not_le_of_gt hsmall) h.1),
        hχ0 (d / s) ⟨by positivity, (div_le_iff₀ hs).mpr (by simpa using hsmall.le)⟩]
      simpa using add_nonneg hnn hfn
    by_cases hmid : d ≤ D
    · rw [indicator_of_mem (show x ∈ {t : ℝ | |t - y| ∈ Icc s D} from ⟨le_of_not_gt hsmall, hmid⟩)]
      change |z - z * χ (d / s) * ω d| ≤ _
      rw [hω1 d hmid, mul_one]
      by_cases hn : d ≤ 2 * s
      · have hb : x ∈ band := by
          change |x - y| ≤ 2 * s at hn
          rw [abs_le] at hn
          exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
        have hd := hs.trans_le (le_of_not_gt hsmall)
        have hχn := (hχ (d / s)).1
        have hχl := (hχ (d / s)).2
        rw [show z - z * χ (d / s) = z * (1 - χ (d / s)) by ring,
          abs_mul, abs_of_nonneg (sub_nonneg.mpr hχl)]
        calc
          _ ≤ |z| := mul_le_of_le_one_right (abs_nonneg _) (by linarith)
          _ ≤ M * Δ / s := by
            dsimp only [z]
            rw [abs_div, abs_mul, abs_of_pos hd]
            apply div_le_div₀ (by positivity) _ hs (le_of_not_gt hsmall)
            simpa [mul_comm] using mul_le_mul (hlocal x hx hn) (hJcap x hx) (abs_nonneg _) hΔ
          _ = near x := by
            unfold near
            rw [indicator_of_mem hb]
          _ ≤ _ := le_add_of_nonneg_right hfn
      · have hχeq := hχ1 _ ((le_div_iff₀ hs).mpr (by simpa using le_of_not_ge hn))
        rw [hχeq, mul_one, sub_self, abs_zero]
        exact add_nonneg hnn hfn
    · rw [indicator_of_not_mem (show x ∉ {t : ℝ | |t - y| ∈ Icc s D} from fun h => hmid h.2), zero_sub, abs_neg]
      have hd := hD.trans (lt_of_not_ge hmid)
      rw [abs_mul, abs_mul, abs_of_nonneg (hχ _).1, abs_of_nonneg (hω _).1]
      calc
        _ ≤ |z| * χ (d / s) := mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hχ _).1) (hω _).2
        _ ≤ |z| := mul_le_of_le_one_right (abs_nonneg _) (hχ _).2
        _ ≤ (K / D) * |W x| := by
          dsimp only [z, W]
          rw [abs_div, abs_mul, abs_of_pos hd, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          calc
            _ ≤ (|e x| * (K * Real.sqrt (m x))) / D := div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (hJweight x hx) (abs_nonneg _)) hD (le_of_not_ge hmid)
            _ = _ := by ring
        _ ≤ _ := le_add_of_nonneg_left hnn
  have hnearMass : rowMeasure.real band ≤ 4 * s := by
    have hm : rowMeasure band ≤ volume band := Measure.restrict_le_self _
    calc
      _ ≤ volume.real band := ENNReal.toReal_mono (by simp [band, Real.volume_Icc]) hm
      _ = _ := by
        change volume.real (Icc (y - 2 * s) (y + 2 * s)) = _
        rw [Real.volume_real_Icc_of_le (show y - 2 * s ≤ y + 2 * s by linarith)]
        ring
  have hL1 : (∫ x, |W x| ∂rowMeasure) ≤ E := by
    have hp : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have ha : MemLp W (ENNReal.ofReal (2 : ℝ)) rowMeasure := by simpa [W] using hW
    have hb : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) rowMeasure := memLp_const 1
    have hh := integral_mul_norm_le_Lp_mul_Lq hp ha hb
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, norm_one, mul_one, Real.one_rpow,
      integral_const, measureReal_univ_eq_one, one_smul, ← Real.sqrt_eq_rpow, one_pow, Real.sqrt_one] at hh
    exact hh.trans hE
  unfold sharpAnchor
  rw [← integral_sub hsharp hcut]
  have hnorm := norm_integral_le_integral_norm (μ := rowMeasure) (fun x =>
    ({x | |x - y| ∈ Icc s D} : Set ℝ).indicator (fun x => e x * J y x / |x - y|) x -
      e x * cutoffForcing J χ ω y s x)
  simp only [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  refine (integral_mono_ae (hsharp.sub hcut).abs (hnear.add hfar) hpt).trans ?_
  change (∫ x, near x + (K / D) * |W x| ∂rowMeasure) ≤ _
  rw [integral_add hnear hfar, integral_const_mul]
  have hnear_bound : (∫ x, near x ∂rowMeasure) ≤ 4 * M * Δ := by
    unfold near
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hnearMass (by positivity)).trans_eq
      (by field_simp [hs.ne']; ring)
  exact add_le_add hnear_bound (mul_le_mul_of_nonneg_left hL1 (by positivity))

/-- A positive interior square controls the multiplication coefficient across
the entire forcing neighborhood. Use the same right-hand subinterval for
every row in that neighborhood. -/
theorem anchor_beta_lower_of_interior_square
    {J : ℝ → ℝ → ℝ} {s₀ s₁ : ℝ → ℝ} {y₀ D c : ℝ}
    (hD : 0 < D) (hc : 0 < c) (hlo : 0 ≤ y₀ - 4 * D) (hhi : y₀ + 4 * D ≤ 1)
    (hJ : ∀ x ∈ I, ContinuousOn (J x) I)
    (hJ₀ : ∀ x ∈ I, ∀ v ∈ I, 0 ≤ J x v)
    (hs₀ : ∀ x ∈ I, 0 ≤ s₀ x) (hs₁ : ∀ x ∈ I, 0 ≤ s₁ x)
    (hpositive : ∀ x v, |x - y₀| ≤ 4 * D → |v - y₀| ≤ 4 * D → c ≤ J x v)
    {x : ℝ} (hx : x ∈ I) (hlocal : |x - y₀| ≤ 3 * D) :
    c * (D / 2) ^ 2 ≤ GW.LEANANC.anchorBeta J s₀ s₁ x := by
  let lo := y₀ + 7 * D / 2
  let hi := y₀ + 4 * D
  have hab : lo ≤ hi := by dsimp [lo, hi]; linarith
  have hKI : Icc lo hi ⊆ I := by
    intro v hv
    have hv₁ := hv.1
    have hv₂ := hv.2
    dsimp [lo, hi] at hv₁ hv₂
    exact ⟨by linarith, hv₂.trans hhi⟩
  have hint : IntegrableOn (fun v => J x v * |x - v|) I :=
    ((hJ x hx).mul ((continuous_const.sub continuous_id).abs.continuousOn)).integrableOn_Icc
  have hpoint (v : ℝ) (hv : v ∈ Icc lo hi) : c * (D / 2) ≤ J x v * |x - v| := by
    have hv₁ := hv.1
    have hv₂ := hv.2
    have hx₁ := (abs_le.mp hlocal).2
    dsimp [lo, hi] at hv₁ hv₂
    have hdist : D / 2 ≤ |x - v| :=
      (show D / 2 ≤ -(x - v) by linarith).trans (neg_le_abs _)
    have hcJ := hpositive x v (hlocal.trans (by linarith))
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    exact mul_le_mul hcJ hdist (by positivity) (hc.le.trans hcJ)
  have hstart := setIntegral_mono_on
    (integrableOn_const.mpr (Or.inr (measure_Icc_lt_top : volume (Icc lo hi) < ∞)))
    (hint.mono_set hKI) measurableSet_Icc hpoint
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab] at hstart
  have hlen : hi - lo = D / 2 := by dsimp [hi, lo]; ring
  rw [hlen, show D / 2 * (c * (D / 2)) = c * (D / 2) ^ 2 by ring] at hstart
  have hset : Icc lo hi ≤ᵐ[volume] I := ae_of_all _ (fun v hv => hKI hv)
  have hbig := setIntegral_mono_set hint
    (GW.LEANANC.ae_mem_interval.mono fun v hv => mul_nonneg (hJ₀ x hx v hv) (abs_nonneg _)) hset
  unfold GW.LEANANC.anchorBeta
  exact (hstart.trans hbig).trans (le_add_of_nonneg_left
    (add_nonneg (mul_nonneg hx.1 (hs₀ x hx)) (mul_nonneg (sub_nonneg.mpr hx.2) (hs₁ x hx))))

#print axioms unit_row_probability
#print axioms cutoff_to_sharp_anchor
#print axioms anchor_beta_lower_of_interior_square

end GW.LEANANCH
