import GW.LEANANN3.Directional

/-! The density replacement on an annular chart with Hölder rows. -/

open MeasureTheory Set

namespace GW.LEANFULLC

/-- In either chart, freeze the row while keeping the fitted bump and
fitted gap. The remaining reciprocal and bump changes can then use the
smooth chart estimate with a density independent of the local coordinate. -/
theorem holder_row_replacement (μ ν : Measure ℝ) [IsFiniteMeasure μ] [SFinite ν]
    {J gap : ℝ × ℝ → ℝ} {k e f bump : ℝ → ℝ} {s Δ A K γ : ℝ}
    (hs : 0 < s) (hΔ : 0 ≤ Δ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hμ : μ.real univ ≤ 6 * s) (hdist : ∀ᵐ d ∂ν, 0 < d)
    (hpoint : ∀ᵐ p ∂μ.prod ν, |J p - k p.2| ≤ A * s ^ γ ∧ |e p.1| ≤ Δ ∧
      |bump p.1| ≤ K ∧ 0 < p.2 ∧ p.2 / 2 ≤ gap p)
    (hlin : Integrable (fun d => (Δ + |f d|) / d) ν) :
    |(∫ p, (J p - k p.2) * (e p.1 - f p.2) * (bump p.1 / gap p) ∂μ.prod ν) / s| ≤
      12 * A * K * s ^ γ * (∫ d, (Δ + |f d|) / d ∂ν) := by
  let c := 2 * A * K * s ^ γ
  let l (d : ℝ) := (Δ + |f d|) / d
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hi : Integrable (fun p : ℝ × ℝ => c * l p.2) (μ.prod ν) := by
    simpa only [one_mul] using (integrable_const (μ := μ) (1 : ℝ)).mul_prod (hlin.const_mul c)
  have hbound : ∀ᵐ p ∂μ.prod ν,
      ‖(J p - k p.2) * (e p.1 - f p.2) * (bump p.1 / gap p)‖ ≤ c * l p.2 := by
    filter_upwards [hpoint] with p hp
    obtain ⟨hrow, he, hb, hd, hgap⟩ := hp
    have hg : 0 < gap p := (half_pos hd).trans_le hgap
    have hdiff := (abs_sub (e p.1) (f p.2)).trans (add_le_add_right he _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos hg]
    have hquot : |bump p.1| / gap p ≤ K / (p.2 / 2) :=
      (div_le_div_of_nonneg_right hb hg.le).trans (div_le_div_of_nonneg_left hK (half_pos hd) hgap)
    calc
      _ ≤ (A * s ^ γ) * (Δ + |f p.2|) * (K / (p.2 / 2)) :=
        mul_le_mul (mul_le_mul hrow hdiff (abs_nonneg _) (by positivity))
          hquot (by positivity) (by positivity)
      _ = c * l p.2 := by dsimp [c, l]; rw [div_div_eq_mul_div]; ring
  have hn : 0 ≤ ∫ d, l d ∂ν := by
    apply integral_nonneg_of_ae
    exact hdist.mono fun d hd => div_nonneg (add_nonneg hΔ (abs_nonneg _)) hd.le
  have h := norm_integral_le_of_norm_le hi hbound
  rw [integral_prod _ hi] at h
  simp only [integral_const_mul, integral_const, smul_eq_mul] at h
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, ← Real.norm_eq_abs]
  calc
    _ ≤ μ.real univ * (c * ∫ d, l d ∂ν) := h.trans_eq (by ring)
    _ ≤ (6 * s) * (c * ∫ d, l d ∂ν) := mul_le_mul_of_nonneg_right hμ (mul_nonneg hc hn)
    _ = _ := by dsimp [c, l]; ring

/-- Compare the fitted and frozen population integrals in either chart.
Only the term that changes the density incurs the Hölder modulus. -/
theorem holder_directional_chart_comparison
    {y s b D Δ δ E C K A L γ : ℝ} {F φ ψ v : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hs : 0 < s) (hsb : 8 * s ≤ b) (hbD : b ≤ D) (hD : D ≤ 1)
    (hΔ : 0 ≤ Δ) (hδ : 0 ≤ δ) (hΔδ : Δ ≤ 2 * δ) (hE : 0 ≤ E)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hΔs : Δ ≤ s / 2) (hδb : δ ≤ b / 16)
    (hscale : Δ * L ^ 6 ≤ s) (hlog : Real.log (1 / s) ≤ L)
    (hroot : 1 ≤ L ^ 6 * Real.sqrt b) (houter : 16 * δ ^ 2 / b ≤ Δ)
    (hwide : s ≤ b * Real.sqrt b)
    (hF : Measurable F) (hv : Measurable v) (hJ : Measurable J)
    (hrad : ∀ d ∈ Icc (8 * s) D, |v d - y| = d)
    (hlocal : ∀ t, |t - y| ≤ b → |F t - t| ≤ Δ)
    (hcoarse : ∀ t, |t - y| ∈ Ioc b D → |F t - t| ≤ δ)
    (hder : ∀ t, HasDerivAt φ (ψ t) t) (h₀ : ∀ t, |φ t| ≤ K)
    (h₁ : ∀ t, |ψ t| ≤ K / s)
    (hcap : ∀ t ∈ Icc (y - 3 * s) (y + 3 * s), ∀ d ∈ Icc (8 * s) D, |J (t,d)| ≤ C)
    (hrow : ∀ t ∈ Icc (y - 3 * s) (y + 3 * s), ∀ d ∈ Icc (8 * s) D,
      |J (t,d) - J (y,d)| ≤ A * s ^ γ)
    (hNorm : Real.sqrt (∫ d in b..D, (F (v d) - v d) ^ 2) ≤ E) :
    let W := Icc (y - 3 * s) (y + 3 * s)
    let e := fun t => F t - t
    let k := fun d => J (y,d)
    |((∫ t in W, ∫ d in Ioc (8 * s) D, J (t,d) * (e t - e (v d)) * (φ (F t) / |F (v d) - F t|)) -
      (∫ t in W, ∫ d in Ioc (8 * s) D, (k d / d) * (e t - e (v d)) * φ t)) / s| ≤
      162 * C * K * (Δ + E) + 12 * A * K * s ^ γ *
        (2 * Δ * Real.log (b / (8 * s)) + Δ * Real.log (D / b) + E / Real.sqrt b) := by
  intro W e k
  let μ := (volume : Measure ℝ).restrict W
  let ν := (volume : Measure ℝ).restrict (Ioc (8 * s) D)
  let f (d : ℝ) := e (v d)
  let gap (p : ℝ × ℝ) := |F (v p.2) - F p.1|
  let bump (t : ℝ) := φ (F t)
  let J₀ (p : ℝ × ℝ) := k p.2
  let integrand (density : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
    density p * (e p.1 - f p.2) * (bump p.1 / gap p)
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict W) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top⟩
  have ha : 0 < 8 * s := by positivity
  have hb := ha.trans_le hsb
  have haD := hsb.trans hbD
  have hY : y ∈ W := ⟨by linarith, by linarith⟩
  have hwindow (t : ℝ) (ht : t ∈ W) : |t - y| ≤ 3 * s :=
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvol : μ.real univ ≤ 6 * s := by
    have heq : y + 3 * s - (y - 3 * s) = 6 * s := by ring
    simp [μ, W, Measure.real, Real.volume_Icc, heq, ENNReal.toReal_ofReal (by positivity : 0 ≤ 6 * s)]
  have hfm : Measurable f := (hF.sub measurable_id).comp hv
  have hbump : Measurable bump :=
    (continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt).measurable.comp hF
  have hg : Measurable gap := by dsimp [gap]; fun_prop
  have hJ₀ : Measurable J₀ := hJ.comp (measurable_const.prodMk measurable_snd)
  have hi (d : ℝ) (hd : d ∈ Icc (8 * s) b) : |f d| ≤ Δ :=
    hlocal _ (by rw [hrad d ⟨hd.1, hd.2.trans hbD⟩]; exact hd.2)
  have ho (d : ℝ) (hd : d ∈ Icc b D) : |f d| ≤ 2 * δ := by
    rcases hd.1.eq_or_lt with heq | hb'
    · exact (hi d ⟨hsb.trans hd.1, heq.ge⟩).trans hΔδ
    · apply (hcoarse _ ?_).trans (by linarith)
      rw [hrad d ⟨hsb.trans hd.1, hd.2⟩]
      exact ⟨hb', hd.2⟩
  have hfit (p : ℝ × ℝ) (ht : p.1 ∈ W) (hd : p.2 ∈ Icc (8 * s) D) :
      p.2 / 2 ≤ gap p := by
    have hr := hrad p.2 hd
    have h := (LEANANN3.partner_gaps_of_fitting_balls hs hsb hΔs hδb hlocal hcoarse
      (hwindow p.1 ht) (show |v p.2 - y| ∈ Icc (8 * s) D by rwa [hr])).1
    exact hr ▸ h
  have hpair : ∀ᵐ p ∂μ.prod ν, p ∈ W ×ˢ Ioc (8 * s) D := by
    dsimp [μ, ν]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc)
  have hterm {j : ℝ × ℝ → ℝ} (hjm : Measurable j)
      (hj : ∀ t ∈ W, ∀ d ∈ Icc (8 * s) D, |j (t,d)| ≤ C) :
      Integrable (integrand j) (μ.prod ν) := by
    refine (integrable_const (C * (Δ + 2 * δ) * (K / (4 * s)))).mono'
      ?_ ?_
    · exact ((hjm.mul (((hF.sub measurable_id).comp measurable_fst).sub
        (hfm.comp measurable_snd))).mul ((hbump.comp measurable_fst).div hg)).aestronglyMeasurable
    · filter_upwards [hpair] with p hp
      have hd : p.2 ∈ Icc (8 * s) D := ⟨hp.2.1.le, hp.2.2⟩
      have hgap : 4 * s ≤ gap p := by linarith [hfit p hp.1 hd, hd.1]
      have hgap₀ : 0 < gap p := (show 0 < 4 * s by positivity).trans_le hgap
      have hlocal' := hlocal p.1 ((hwindow _ hp.1).trans (by linarith))
      have hf' : |f p.2| ≤ 2 * δ := by
        rcases le_total p.2 b with h | h
        · exact (hi _ ⟨hd.1, h⟩).trans hΔδ
        · exact ho _ ⟨h, hd.2⟩
      have hdiff := (abs_sub (e p.1) (f p.2)).trans (add_le_add hlocal' hf')
      dsimp only [integrand]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos hgap₀]
      exact mul_le_mul (mul_le_mul (hj _ hp.1 _ hd) hdiff (abs_nonneg _) hC)
        ((div_le_div_of_nonneg_right (h₀ _) hgap₀.le).trans
          (div_le_div_of_nonneg_left hK (by positivity) hgap)) (by positivity) (by positivity)
  obtain ⟨hl₁, hq₁, _, _⟩ := LEANANN3.radial_integrability ha hsb hfm hΔ hΔ hi
  obtain ⟨hl₂, hq₂, _, _⟩ := LEANANN3.radial_integrability hb hbD hfm hΔ (by positivity) ho
  have hLp : MemLp f 2 (volume.restrict (Ioc b D)) :=
    MemLp.of_bound hfm.aestronglyMeasurable (2 * δ) <|
      (ae_restrict_mem measurableSet_Ioc).mono fun d hd => by
        simpa only [Real.norm_eq_abs] using ho d ⟨hd.1.le, hd.2⟩
  have hradial := (LEANANN.buffered_radial_replacements ha hsb hbD hΔ hi ho hLp
    hNorm hl₁ hl₂ hq₁ hq₂).1
  rw [intervalIntegral.integral_of_le haD] at hradial
  have hchange := holder_row_replacement μ ν (J := J) (gap := gap) (k := k) (e := e)
    (f := f) (bump := bump) (γ := γ) hs hΔ hA hK hvol
    ((ae_restrict_mem measurableSet_Ioc).mono fun d hd => ha.trans hd.1)
    (hpair.mono fun p hp => ⟨hrow p.1 hp.1 p.2 ⟨hp.2.1.le, hp.2.2⟩,
      hlocal _ ((hwindow _ hp.1).trans (by linarith)), h₀ _, ha.trans hp.2.1,
      hfit p hp.1 ⟨hp.2.1.le, hp.2.2⟩⟩) (hl₁.trans hl₂).1
  have hI := hterm hJ hcap
  have hI₀ := hterm hJ₀ (fun _ _ d hd => hcap _ hY d hd)
  have heq : (fun p => (J p - k p.2) * (e p.1 - f p.2) * (bump p.1 / gap p)) =
      (fun p => integrand J p - integrand J₀ p) := by
    funext p
    dsimp [integrand, J₀]
    ring
  rw [heq, integral_sub hI hI₀, integral_prod _ hI, integral_prod _ hI₀] at hchange
  have hsmooth := LEANANN3.directional_chart_comparison (J := J₀) hs hsb hbD hD hΔ hδ hΔδ hE
    hC hK (A := 0) (by norm_num) hL hΔs hδb hscale hlog hroot houter hwide hF hv hJ₀
    hrad hlocal hcoarse hder h₀ h₁ (fun _ _ d hd => hcap _ hY d hd)
    (fun _ _ _ _ => by simp [J₀]) hNorm
  dsimp only [J₀] at hsmooth
  let a := ∫ t in W, ∫ d in Ioc (8 * s) D, integrand J (t,d)
  let a₀ := ∫ t in W, ∫ d in Ioc (8 * s) D, integrand J₀ (t,d)
  let z := ∫ t in W, ∫ d in Ioc (8 * s) D, (k d / d) * (e t - e (v d)) * φ t
  change |(a - z) / s| ≤ _
  change |(a₀ - z) / s| ≤ _ at hsmooth
  change |(a - a₀) / s| ≤ 12 * A * K * s ^ γ * (∫ d, (Δ + |f d|) / d ∂ν) at hchange
  rw [show (a - z) / s = (a₀ - z) / s + (a - a₀) / s by ring]
  refine (abs_add_le _ _).trans (add_le_add (hsmooth.trans_eq ?_)
    (hchange.trans (mul_le_mul_of_nonneg_left hradial (by positivity))))
  ring

/-- The Hölder factor absorbs the logarithm over all annular radii below
`exp (-ξ * L)`. The buffer `c / L` has `1 / sqrt b ≤ L` eventually. -/
theorem holder_chart_radial_budget {s b D Δ E γ ξ L : ℝ}
    (hs : 0 < s) (hsb : 8 * s ≤ b) (hbD : b ≤ D) (hD : D ≤ 1)
    (hΔ : 0 ≤ Δ) (hE : 0 ≤ E) (hγ : 0 < γ) (hξ : 0 < ξ) (hL : 0 ≤ L)
    (hupper : s ≤ Real.exp (-ξ * L)) (hlog : Real.log (1 / s) ≤ L)
    (hroot : 1 / Real.sqrt b ≤ L) :
    s ^ γ * (2 * Δ * Real.log (b / (8 * s)) + Δ * Real.log (D / b) + E / Real.sqrt b) ≤
      (2 * Δ + E) / (ξ * γ) := by
  have ha : 0 < 8 * s := by positivity
  have hb := ha.trans_le hsb
  have hD₀ := hb.trans_le hbD
  have hlut : 0 ≤ Real.log (D / b) := Real.log_nonneg ((one_le_div hb).2 hbD)
  have hadd : Real.log (b / (8 * s)) + Real.log (D / b) = Real.log (D / (8 * s)) := by
    rw [← Real.log_mul (by positivity : b / (8 * s) ≠ 0) (by positivity : D / b ≠ 0)]
    congr 1
    field_simp
    ring
  have hcut : Real.log (D / (8 * s)) ≤ L := by
    apply (Real.log_le_log (by positivity) ?_).trans hlog
    rw [div_le_div_iff₀ ha hs]
    nlinarith only [mul_le_mul_of_nonneg_right hD hs.le, hs]
  have hlin : 2 * Δ * Real.log (b / (8 * s)) + Δ * Real.log (D / b) ≤ 2 * Δ * L := by
    nlinarith only [mul_nonneg hΔ hlut, mul_le_mul_of_nonneg_left hcut (show 0 ≤ 2 * Δ by positivity),
      congrArg (fun x => (2 * Δ) * x) hadd]
  have hpartner : E / Real.sqrt b ≤ E * L := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hroot hE
  have hpow : s ^ γ ≤ Real.exp (-(ξ * γ * L)) := by
    refine (Real.rpow_le_rpow hs.le hupper hγ.le).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    ring
  have habsorbs : L * Real.exp (-(ξ * γ * L)) ≤ 1 / (ξ * γ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (mul_pos hξ hγ), one_mul]
    rw [mul_comm L]
    exact (le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by norm_num)).trans (Real.add_one_le_exp _)
  calc
    _ ≤ s ^ γ * ((2 * Δ + E) * L) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hs.le _)
      linarith only [hlin, hpartner]
    _ ≤ (2 * Δ + E) * (L * Real.exp (-(ξ * γ * L))) := by
      rw [show s ^ γ * ((2 * Δ + E) * L) = (2 * Δ + E) * (L * s ^ γ) by ring]
      gcongr
    _ ≤ _ := by simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left habsorbs (show 0 ≤ 2 * Δ + E by positivity)

#print axioms holder_row_replacement
#print axioms holder_directional_chart_comparison
#print axioms holder_chart_radial_budget

end GW.LEANFULLC
