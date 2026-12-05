import GW.LEANANCH.Cutoff
import GW.LEANANCH.Forcing

open Set MeasureTheory Filter
open scoped NNReal Topology

namespace GW.LEANANCH

open GW.LEANANC (anchorBeta infoOnProduct rowMeasure)
open GW (q)

/-- Equation (9) at the manuscript's cutoff. The remainder is common to
all admissible centers and errors, and divided by the fit scale tends to
zero. The weak score is in the information-operator form of equation (7). -/
theorem anchor_equation
    {J dw dJ : ℝ → ℝ → ℝ} {s₀ s₁ m β' χ ω χ' ω' : ℝ → ℝ} {A L B : ℝ≥0}
    {P C W N U V c D M K B₁ C₇ y₀ : ℝ}
    (rows : AnchorRows J s₀ s₁ m dw β' A L B P C W)
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hN₀ : 0 ≤ N) (hU₀ : 0 ≤ U) (hV₀ : 0 ≤ V)
    (hc : 0 < c) (hD : 0 < D) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hC₇ : 0 ≤ C₇)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I)
    (hχ0 : ∀ d ∈ I, χ d = 0) (hχ1 : ∀ d, 2 ≤ d → χ d = 1)
    (hω0 : ∀ d, 2 * D ≤ d → ω d = 0) (hω1 : ∀ d, d ≤ D → ω d = 1)
    (hJcap : ∀ y, |y - y₀| ≤ D → ∀ x ∈ I, |J y x| ≤ M)
    (hJweight : ∀ y, |y - y₀| ≤ D → ∀ x ∈ I, |J y x| ≤ K * Real.sqrt (m x))
    (hlo : 0 ≤ y₀ - 4 * D) (hhi : y₀ + 4 * D ≤ 1)
    (hJ₀ : ∀ x ∈ I, ∀ v ∈ I, 0 ≤ J x v)
    (hs₀ : ∀ x ∈ I, 0 ≤ s₀ x) (hs₁ : ∀ x ∈ I, 0 ≤ s₁ x)
    (hpositive : ∀ x v, |x - y₀| ≤ 4 * D → |v - y₀| ≤ 4 * D → c ≤ J x v)
    (hχ' : ∀ d, HasDerivAt χ (χ' d) d) (hω' : ∀ d, HasDerivAt ω (ω' d) d)
    (hcχ : Continuous χ') (hcω : Continuous ω')
    (hU : ∀ d, |χ' d| ≤ U) (hV : ∀ d, |ω' d| ≤ V)
    (hJ' : ∀ y, |y - y₀| ≤ D → ∀ x ∈ I, x ≠ y →
      HasDerivWithinAt (J y) (dJ y x) I x)
    (hcJ' : ∀ y, |y - y₀| ≤ D → ∀ x ∈ I, x ≠ y → ContinuousWithinAt (dJ y) I x)
    (hN : ∀ y, |y - y₀| ≤ D → ∀ x ∈ I, x ≠ y → |dJ y x| ≤ N) :
    ∃ R : ℝ → ℝ, Tendsto (fun n => R n / fitScale n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ y, |y - y₀| ≤ D → ∀ (e : ℝ → ℝ) (Δ E : ℝ),
        0 ≤ Δ → 0 ≤ E →
        (∀ x ∈ I, |x - y| ≤ 2 * anchorScale n → |e x| ≤ Δ) →
        MemLp (fun x => e x * Real.sqrt (m x)) 2 rowMeasure →
        Real.sqrt (∫ x, (e x * Real.sqrt (m x)) ^ 2 ∂rowMeasure) ≤ E →
        E ≤ B₁ * (fitScale n * (Real.log n) ^ (1 / 6 : ℝ)) →
        Integrable (({x | |x - y| ∈ Icc (anchorScale n) D} : Set ℝ).indicator
          (fun x => e x * J y x / |x - y|)) rowMeasure →
        Integrable (fun x => e x * cutoffForcing J χ ω y (anchorScale n) x) rowMeasure →
        (∀ (u : ℝ → ℝ) (T : ℝ), ContDiff ℝ 3 (fun x => q x * u x) →
          q 0 * u 0 = 0 → q 1 * u 1 = 0 → 0 ≤ T →
          (∀ j ≤ 3, ∀ x ∈ I, |iteratedDeriv j (fun x => q x * u x) x| ≤ T) →
          Integrable (fun x => e x * infoOnProduct J s₀ s₁ u x) rowMeasure ∧
          |∫ x, e x * infoOnProduct J s₀ s₁ u x ∂rowMeasure| ≤
            C₇ * T * (E ^ 2 + n ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ))) →
        |sharpAnchor J e y (anchorScale n) D| ≤ 4 * M * Δ + (K / D) * E + R n := by
  obtain ⟨H, hH, hwitness⟩ := quantitative_anchor_witness
  let b := c * (D / 2) ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hlocal (x : ℝ) (hx : x ∈ I) (hxy : |x - y₀| ≤ 3 * D) :
      b ≤ anchorBeta J s₀ s₁ x :=
    anchor_beta_lower_of_interior_square hD hc hlo hhi rows.row_cont hJ₀ hs₀ hs₁ hpositive hx hxy
  let F := M / b
  let G := N + M + M * U + M * V
  have hG : 0 ≤ G := by dsimp [G]; positivity
  let k := G + P * F + 4 * B * F
  let residual (n : ℝ) :=
    F * anchorScale n ^ 11 + 4 * C * F * anchorScale n ^ 3 * Real.log (2 / anchorScale n ^ 60) +
      k * anchorScale n ^ 34 * (W + 6 * C * Real.log (2 / anchorScale n ^ 60))
  let weak (n : ℝ) := (C₇ * H * F / anchorScale n ^ 181) *
    (B₁ ^ 2 * (fitScale n * (Real.log n) ^ (1 / 6 : ℝ)) ^ 2 +
      n ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ))
  refine ⟨fun n => residual n * (B₁ * (fitScale n * (Real.log n) ^ (1 / 6 : ℝ))) +
    weak n, ?_, ?_⟩
  · have hres := (anchor_residual_limit F k W C).const_mul B₁
    have hweak := anchor_weak_limit (C₇ * H * F) (B₁ ^ 2) 1
    have ht := hres.add hweak
    simp only [mul_zero, zero_add, one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
    have hp : fitScale n ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans hn) _).ne'
    dsimp only [residual, weak]
    rw [add_div]
    congr 1
    field_simp [hp]
    ring
  have hsSmall := anchorScale_tendsto_zero.eventually
    (Iio_mem_nhds (show 0 < min 1 (min (D / 2) (b ^ (1 / 24 : ℝ))) by positivity))
  have hsLog := anchor_scale_log.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hsSmall, hsLog] with n hn hnS hnL
  let s := anchorScale n
  change s < min 1 (min (D / 2) (b ^ (1 / 24 : ℝ))) at hnS
  have hs : 0 < s := Real.rpow_pos_of_pos (zero_lt_one.trans hn) _
  have hs1 : s ≤ 1 := (lt_of_lt_of_le hnS (min_le_left _ _)).le
  have hsD : 2 * s ≤ D := by
    linarith [(lt_of_lt_of_le hnS ((min_le_right _ _).trans (min_le_left _ _))).le]
  have hsb : s ^ 24 ≤ b := by
    have hp := (lt_of_lt_of_le hnS ((min_le_right _ _).trans (min_le_right _ _))).le
    refine (pow_le_pow_left₀ hs.le hp 24).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le,
      show (1 / 24 : ℝ) * (24 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hsn : s * Real.log (2 / s ^ 60) ≤ 1 := hnL.le
  have hlog : 0 ≤ Real.log (2 / s ^ 60) := Real.log_nonneg
    ((le_div_iff₀ (pow_pos hs 60)).mpr (by linarith [pow_le_one₀ hs.le hs1 (n := 60)]))
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hr : 0 ≤ residual n := by
    change 0 ≤ F * s ^ 11 + 4 * C * F * s ^ 3 * Real.log (2 / s ^ 60) +
      k * s ^ 34 * (W + 6 * C * Real.log (2 / s ^ 60))
    positivity
  intro y hy e Δ E hΔ hE₀ hnear hW₂ hE hball hsharp hcut hweak
  obtain ⟨hg, hzero⟩ := cutoff_forcing_bounds hs hb hM hχ hω hχ0 hω0 (hJcap y hy)
    rows.beta_nonneg (fun x hx => (le_abs_self _).trans (rows.beta_mass x hx))
    (fun x hx hd => hlocal x hx (by
      have heq : x - y₀ = (x - y) + (y - y₀) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by linarith)))
  obtain ⟨g', hgc, hg'⟩ := cutoff_forcing_derivative hs hs1 hχ hω hχ0 hχ' hω' hcχ hcω
    hU hV (hJcap y hy) (hJ' y hy) (hcJ' y hy) (hN y hy)
  obtain ⟨u, hu, hu0, hu1, hub, hur⟩ := hwitness rows hP hC hW hG hF hs hs1 hsn
    (fun x hx => (hg' x hx).1) hgc (fun x hx => (hg' x hx).2) hg (hzero _ hsb)
  obtain ⟨hAφ, hscore⟩ := hweak u (H * F / s ^ 181) hu hu0 hu1 (by positivity) hub
  have hsquare := pow_le_pow_left₀ hE₀ hball 2
  have hscore' : |∫ x, e x * infoOnProduct J s₀ s₁ u x ∂rowMeasure| ≤ weak n := by
    refine hscore.trans ?_
    change _ ≤ (C₇ * H * F / s ^ 181) * _
    rw [show C₇ * (H * F / s ^ 181) = C₇ * H * F / s ^ 181 by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← mul_pow]
    exact add_le_add_right hsquare _
  letI := unit_row_probability
  have hcut' := cutoff_to_sharp_anchor hs hsD hM hK hΔ hχ hω hχ0 hχ1 hω1
    (hJcap y hy) (hJweight y hy) hnear hW₂ hE hsharp hcut
  have hpair := LEANTILT.anchor_of_weighted_weak_score rowMeasure hr hW₂ hE
    (GW.LEANANC.ae_mem_interval.mono fun x hx => by rw [abs_sub_comm]; exact hur x hx)
    hcut hAφ hscore' hcut'
  have hR := mul_le_mul_of_nonneg_left hball hr
  linarith only [hpair, hR]

#print axioms anchor_equation

end GW.LEANANCH
