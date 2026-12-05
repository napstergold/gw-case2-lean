import GW.LEANANN.Population

/-! Compare the signed population score with its frozen radial model. -/

open Set MeasureTheory
open scoped Interval

namespace GW.LEANANN2

/-- Transform the two ordered inspection rectangles to one convention:
the local endpoint is first and the second coordinate is the radius. -/
theorem oriented_partner_charts
    (W : Set ℝ) {g : ℝ × ℝ → ℝ} {y a D : ℝ} (haD : a ≤ D)
    (hr : IntegrableOn g (W ×ˢ Ioc (y + a) (y + D)))
    (hl : IntegrableOn g (Ico (y - D) (y - a) ×ˢ W)) :
    (∫ p in W ×ˢ Ioc (y + a) (y + D), g p) =
      (∫ t in W, ∫ d in Ioc a D, g (t, y + d)) ∧
    (∫ p in Ico (y - D) (y - a) ×ˢ W, g p) =
      (∫ t in W, ∫ d in Ioc a D, g (y - d, t)) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hr hl
  constructor
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hr]
    apply integral_congr_ae
    filter_upwards [] with t
    let f := fun x => g (t, x)
    have h := intervalIntegral.integral_comp_add_left (f := f) (a := a) (b := D) y
    rw [intervalIntegral.integral_of_le haD,
      intervalIntegral.integral_of_le (add_le_add_left haD y)] at h
    exact h.symm
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← integral_prod_swap g]
    have h := integral_prod (g ∘ Prod.swap) hl.swap
    refine h.trans ?_
    apply integral_congr_ae
    filter_upwards [] with t
    let f := fun x => g (x, t)
    have h' := intervalIntegral.integral_comp_sub_left (f := f) (a := a) (b := D) y
    rw [intervalIntegral.integral_of_le haD,
      intervalIntegral.integral_of_le (sub_le_sub_left haD y)] at h'
    rw [restrict_Ico_eq_restrict_Ioc]
    exact h'.symm

/-- In both charts the coefficient of the local fitted error is positive
with the same sign. The requirement of a nonzero fitted gap matters
because the middle score is also defined on fitted plateaux. -/
theorem oriented_middle_scores
    {F φ ψ : ℝ → ℝ} (hF : Monotone F)
    (hφ : ∀ x, HasDerivAt φ (ψ x) x) (hψ : Continuous ψ)
    {v t : ℝ} (hv : φ (F v) = 0) (hne : F t ≠ F v) :
    (t ≤ v →
      ((F v - v) - (F t - t)) * LEANTILT2.score ψ (F t) (F v) =
        ((F t - t) - (F v - v)) * (φ (F t) / |F v - F t|)) ∧
    (v ≤ t →
      ((F t - t) - (F v - v)) * LEANTILT2.score ψ (F v) (F t) =
        ((F t - t) - (F v - v)) * (φ (F t) / |F v - F t|)) := by
  constructor
  · intro htv
    have hgap := sub_ne_zero.mpr hne.symm
    have heq := LEANTILT2.gap_mul_score hφ hψ (F t) (F v)
    rw [hv, zero_sub] at heq
    rw [abs_of_nonneg (sub_nonneg.mpr (hF htv))]
    have hscore : LEANTILT2.score ψ (F t) (F v) = -φ (F t) / (F v - F t) := by
      apply (eq_div_iff hgap).2
      simpa [mul_comm] using heq
    rw [hscore]
    ring
  · intro hvt
    have heq := LEANTILT2.gap_mul_score hφ hψ (F v) (F t)
    rw [hv, sub_zero] at heq
    rw [abs_of_nonpos (sub_nonpos.mpr (hF hvt)), neg_sub]
    congr 1
    apply (eq_div_iff (sub_ne_zero.mpr hne)).2
    simpa [mul_comm] using heq

/-- Freeze an inspection row after replacing the fitted gap. On the
rectangles with radius at most one the two kernel perturbations can both
be charged to the same inverse-square radial budget. -/
theorem chart_kernel_freeze {s d gap J J₀ C B : ℝ}
    (hs : 0 ≤ s) (hd : 0 < d) (hd₁ : d ≤ 1) (hgap : d / 2 ≤ gap)
    (hC : 0 ≤ C)
    (hrow : |J - J₀| ≤ C * s) (hJ : |J₀| ≤ B)
    (hdiff : |gap - d| ≤ 3 * s) :
    |J / gap - J₀ / d| ≤ (2 * C + 12 * B) * s * (d ^ 2)⁻¹ := by
  have hhalf : 0 < d / 2 := by positivity
  have hrow' : |J - J₀| ≤ (C / 3) * (3 * s) := hrow.trans_eq (by ring)
  have hk := LEANANN.kernel_replacement hhalf hgap (by linarith : d / 2 ≤ d)
    hrow' hJ hdiff
  refine hk.trans ?_
  rw [show (C / 3) * (3 * s) / (d / 2) + B * (3 * s / (d / 2) ^ 2) =
      (2 * C * s * d + 12 * B * s) * (d ^ 2)⁻¹ by
        field_simp
        ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hd₁
    (show 0 ≤ 2 * C * s by positivity)]

#print axioms oriented_partner_charts
#print axioms oriented_middle_scores
#print axioms chart_kernel_freeze


/-- Integrate the pointwise kernel-freeze error. Its envelope depends only
on the radial coordinate once the local fitted error and bump are bounded. -/
theorem chart_freeze_integral
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [SFinite ν]
    {e φ f k : ℝ → ℝ} {K : ℝ × ℝ → ℝ} {s Δ M C : ℝ}
    (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hlocal : ∀ᵐ p ∂μ.prod ν, |e p.1| ≤ Δ)
    (hφ : ∀ᵐ p ∂μ.prod ν, |φ p.1| ≤ M)
    (hkernel : ∀ᵐ p ∂μ.prod ν, |K p - k p.2 / p.2| ≤ C * s * (p.2 ^ 2)⁻¹)
    (hint : Integrable (fun d => (Δ + |f d|) * (d ^ 2)⁻¹) ν) :
    |∫ p, (K p - k p.2 / p.2) * (e p.1 - f p.2) * φ p.1 ∂μ.prod ν| ≤
      μ.real univ * (C * M * (s * ∫ d, (Δ + |f d|) * (d ^ 2)⁻¹ ∂ν)) := by
  let budget (d : ℝ) := (C * M * s) * ((Δ + |f d|) * (d ^ 2)⁻¹)
  have hbudget : Integrable budget ν := hint.const_mul _
  have hprod : Integrable (fun p : ℝ × ℝ => budget p.2) (μ.prod ν) := by
    simpa only [one_mul] using (integrable_const (μ := μ) (1 : ℝ)).mul_prod hbudget
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hprod ?_).trans_eq ?_
  · filter_upwards [hlocal, hφ, hkernel] with p he hp hk
    have hdiff : |e p.1 - f p.2| ≤ Δ + |f p.2| := by
      have hi := abs_sub_le (e p.1) 0 (f p.2)
      rw [sub_zero, zero_sub, abs_neg] at hi
      exact hi.trans (add_le_add_right he _)
    have hd₀ := (abs_nonneg _).trans hdiff
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc
      _ ≤ (C * s * (p.2 ^ 2)⁻¹) * (Δ + |f p.2|) * M := by
        gcongr
      _ = budget p.2 := by dsimp only [budget]; ring
  · rw [integral_prod _ hprod]
    simp only [integral_const, smul_eq_mul, budget, integral_const_mul]
    ring

/-- Integrate the two fitted-to-true replacements on a separated annular
band. The local measure contributes only its length. The two remaining
one-dimensional budgets can use different bounds on the inner and outer
bands of the buffer. The local and radial coordinates use separate error profiles. -/
private theorem chart_fitted_replacement
    (window remote : Measure ℝ) [IsFiniteMeasure window] [IsFiniteMeasure remote]
    {K gFit gTrue : ℝ × ℝ → ℝ} {e f a b d : ℝ → ℝ} {C Δ δ M : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hK : ∀ᵐ p ∂window.prod remote, |K p| ≤ C)
    (hlocal : ∀ᵐ p ∂window.prod remote, |e p.1| ≤ Δ)
    (ha : ∀ᵐ p ∂window.prod remote, |a p.1 - b p.1| ≤ δ)
    (hb : ∀ᵐ p ∂window.prod remote, |b p.1| ≤ M)
    (hgap : ∀ᵐ p ∂window.prod remote, 0 < d p.2 ∧ d p.2 ≤ gFit p ∧ d p.2 ≤ gTrue p)
    (hshift : ∀ᵐ p ∂window.prod remote, |gFit p - gTrue p| ≤ Δ + |f p.2|)
    (hlin : Integrable (fun v => (Δ+|f v|) / d v) remote)
    (hquad : Integrable (fun v => ((Δ+|f v|) / d v)^2) remote) :
    |∫ p, K p * (e p.1 - f p.2) * (a p.1 / gFit p - b p.1 / gTrue p) ∂window.prod remote| ≤
      window.real univ * C *
        (δ * (∫ v, (Δ+|f v|) / d v ∂remote) + M * ∫ v, ((Δ+|f v|) / d v)^2 ∂remote) := by
  let r (v : ℝ) := (Δ+|f v|) / d v
  let budget (v : ℝ) := C * (δ * r v + M * r v ^ 2)
  have hi : Integrable budget remote :=
    ((hlin.const_mul δ).add (hquad.const_mul M)).const_mul C
  have hip : Integrable (fun p : ℝ × ℝ => budget p.2) (window.prod remote) := by
    simpa only [one_mul] using (integrable_const (μ := window) (1 : ℝ)).mul_prod hi
  have hp : ∀ᵐ p ∂window.prod remote,
      ‖K p * (e p.1 - f p.2) * (a p.1 / gFit p - b p.1 / gTrue p)‖ ≤ budget p.2 := by
    filter_upwards [hK, hlocal, ha, hb, hgap, hshift] with p hpK he hpa hpb hd hs
    rcases hd with ⟨hd,hdf,hdt⟩
    have hf := hd.trans_le hdf
    have ht := hd.trans_le hdt
    have he' : |e p.1 - f p.2| ≤ Δ + |f p.2| := by
      have htri := abs_sub_le (e p.1) 0 (f p.2)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      exact htri.trans (add_le_add_right he _)
    have hE : 0 ≤ Δ + |f p.2| := (abs_nonneg _).trans he'
    have hden : d p.2 * d p.2 ≤ gFit p * gTrue p := by gcongr
    have hlin' : δ / gFit p ≤ δ / d p.2 := div_le_div_of_nonneg_left hδ hd hdf
    have hquad' : M * (Δ+|f p.2|) / (gFit p * gTrue p) ≤
        M * (Δ+|f p.2|) / (d p.2*d p.2) :=
      div_le_div_of_nonneg_left (mul_nonneg hM hE) (mul_pos hd hd) hden
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul]
    calc
      _ ≤ C * ((Δ + |f p.2|) * |a p.1 / gFit p - b p.1 / gTrue p|) :=
        mul_le_mul hpK (mul_le_mul_of_nonneg_right he' (abs_nonneg _)) (by positivity) hC
      _ ≤ C * ((Δ+|f p.2|) *
          (δ / gFit p + M * (Δ+|f p.2|) / (gFit p*gTrue p))) := by
        apply mul_le_mul_of_nonneg_left _ hC
        simpa only [abs_mul, abs_of_nonneg hE] using
          LEANTILT2.remote_score_replacement hf ht hpb hpa hs hE
      _ ≤ C * ((Δ+|f p.2|) *
          (δ / d p.2 + M * (Δ+|f p.2|) / (d p.2*d p.2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hlin' hquad') hE) hC
      _ = budget p.2 := by dsimp only [budget,r]; ring
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hip hp).trans_eq ?_
  rw [integral_prod _ hip]
  simp only [integral_const, smul_eq_mul]
  change window.real univ * (∫ v, C * (δ * r v + M * r v ^ 2) ∂remote) = _
  rw [integral_const_mul, integral_add (show Integrable (fun v => δ * r v) remote from hlin.const_mul δ)
    (show Integrable (fun v => M * r v ^ 2) remote from hquad.const_mul M),
    integral_const_mul, integral_const_mul]
  exact (mul_assoc _ _ _).symm

set_option maxHeartbeats 800000 in
/-- The normalized difference on one oriented partner chart. The two
replacement terms inherit the linear and quadratic buffer budgets from
LEANANN. The third term is the frozen inspection row error. -/
theorem buffered_chart_error
    (W : Set ℝ) {b D s Δ δ E C B K A : ℝ}
    {gFit gTrue J : ℝ × ℝ → ℝ} {e f φFit φ k : ℝ → ℝ}
    (hs : 0 < s) (hsb : 8 * s ≤ b) (hbD : b ≤ D)
    (hΔ : 0 ≤ Δ) (hE : 0 ≤ E) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hscale : s ≤ b * Real.sqrt b)
    (hW : volume.real W ≤ 6 * s) (hWm : MeasurableSet W) (hWfinite : volume W ≠ ⊤)
    (hinner : ∀ d ∈ Icc (8 * s) b, |f d| ≤ Δ)
    (houter : ∀ d ∈ Icc b D, |f d| ≤ δ)
    (hLp : MemLp f 2 (volume.restrict (Ioc b D)))
    (hNorm : Real.sqrt (∫ d in b..D, (f d)^2) ≤ E)
    (hl₁ : IntervalIntegrable (fun d => (Δ + |f d|) / d) volume (8 * s) b)
    (hl₂ : IntervalIntegrable (fun d => (Δ + |f d|) / d) volume b D)
    (hq₁ : IntervalIntegrable (fun d => ((Δ + |f d|) / d)^2) volume (8 * s) b)
    (hq₂ : IntervalIntegrable (fun d => ((Δ + |f d|) / d)^2) volume b D)
    (hf₁ : IntervalIntegrable (fun d => (Δ + |f d|) * (d ^ 2)⁻¹) volume (8 * s) b)
    (hf₂ : IntervalIntegrable (fun d => (Δ + |f d|) * (d ^ 2)⁻¹) volume b D)
    (hf₃ : IntervalIntegrable (fun d => |f d| / d) volume b D) :
    let R := (volume.restrict W).prod (volume.restrict (Ioc (8 * s) D))
    (∀ᵐ p ∂ R, |J p| ≤ C ∧ |e p.1| ≤ Δ ∧ |φFit p.1 - φ p.1| ≤ K * (Δ / s) ∧
      |φ p.1| ≤ B ∧ p.2 / 2 ≤ gFit p ∧ p.2 / 2 ≤ gTrue p ∧
      |gFit p - gTrue p| ≤ Δ + |f p.2| ∧
      |J p / gTrue p - k p.2 / p.2| ≤ A * s * (p.2 ^ 2)⁻¹) →
    Integrable (fun p => J p * (e p.1 - f p.2) * (φFit p.1 / gFit p)) R →
    Integrable (fun p => J p * (e p.1 - f p.2) * (φ p.1 / gTrue p)) R →
    Integrable (fun p => (k p.2 / p.2) * (e p.1 - f p.2) * φ p.1) R →
    |((∫ p, J p * (e p.1 - f p.2) * (φFit p.1 / gFit p) ∂ R) -
      ∫ p, (k p.2 / p.2) * (e p.1 - f p.2) * φ p.1 ∂ R) / s| ≤
      6 * (C * (2 * K * (Δ / s) *
        (2 * Δ * Real.log (b / (8 * s)) + Δ * Real.log (D / b) + E / Real.sqrt b) +
        4 * B * ((2 * Δ)^2 / (8 * s) + (Δ + δ)^2 / b)) +
        A * B * ((5 / 4 : ℝ) * Δ + E)) := by
  dsimp only
  intro hpoint hiFit hiTrue hiFrozen
  let μ := volume.restrict W
  let ν := volume.restrict (Ioc (8 * s) D)
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ] using lt_top_iff_ne_top.mpr hWfinite⟩
  let R := μ.prod ν
  have ha : 0 < 8 * s := by positivity
  have haD := hsb.trans hbD
  have hd : ∀ᵐ p : ℝ × ℝ ∂ R, 0 < p.2 / 2 := by
    dsimp [R, μ, ν]
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (hWm.prod measurableSet_Ioc)).mono
      (fun _ hp => by linarith [hp.2.1])
  have hl := hl₁.trans hl₂
  have hq := hq₁.trans hq₂
  have hf := hf₁.trans hf₂
  have hl' : Integrable (fun d => (Δ + |f d|) / (d / 2)) ν := by
    convert hl.1.const_mul 2 using 1
    ext d
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
  have hq' : Integrable (fun d => ((Δ + |f d|) / (d / 2))^2) ν := by
    convert hq.1.const_mul 4 using 1
    ext d
    rw [div_div_eq_mul_div, mul_div_assoc, mul_pow]
    ring
  have hreplace := chart_fitted_replacement μ ν
    (K := J) (gFit := gFit) (gTrue := gTrue) (e := e) (f := f) (a := φFit) (b := φ)
    (d := fun d => d / 2) (Δ := Δ) hC (mul_nonneg hK (div_nonneg hΔ hs.le)) hB
    (hpoint.mono fun _ h => h.1) (hpoint.mono fun _ h => h.2.1)
    (hpoint.mono fun _ h => h.2.2.1) (hpoint.mono fun _ h => h.2.2.2.1)
    ((hpoint.and hd).mono fun _ ⟨p, q⟩ => ⟨q, p.2.2.2.2.1, p.2.2.2.2.2.1⟩)
    (hpoint.mono fun _ h => h.2.2.2.2.2.2.1) hl' hq'
  have hfreeze := chart_freeze_integral μ ν
    (e := e) (φ := φ) (f := f) (k := k) (K := fun p => J p / gTrue p) (Δ := Δ) hs.le hA
    (hpoint.mono fun _ h => h.2.1) (hpoint.mono fun _ h => h.2.2.2.1)
    (hpoint.mono fun _ h => h.2.2.2.2.2.2.2) hf.1
  have hbds := LEANANN.buffered_radial_replacements ha hsb hbD hΔ hinner houter hLp hNorm
    hl₁ hl₂ hq₁ hq₂
  have hfb := LEANANN.buffered_kernel_freeze_budget hs hsb hbD hΔ hE hscale hinner hLp hNorm
    hf₁ hf₂ hf₃
  rw [intervalIntegral.integral_of_le haD] at hfb
  rw [intervalIntegral.integral_of_le haD, intervalIntegral.integral_of_le haD] at hbds
  have hmul₁ : (∫ d, (Δ + |f d|) / (d / 2) ∂ν) =
      2 * ∫ d, (Δ + |f d|) / d ∂ν := by
    have h (d : ℝ) : (Δ + |f d|) / (d / 2) = 2 * ((Δ + |f d|) / d) := by
      rw [div_div_eq_mul_div]
      ring
    simp only [h, integral_const_mul]
  have hmul₂ : (∫ d, ((Δ + |f d|) / (d / 2))^2 ∂ν) =
      4 * ∫ d, ((Δ + |f d|) / d)^2 ∂ν := by
    have h (d : ℝ) : ((Δ + |f d|) / (d / 2))^2 = 4 * ((Δ + |f d|) / d)^2 := by
      rw [div_div_eq_mul_div]
      ring
    simp only [h, integral_const_mul]
  let Bl := 2 * Δ * Real.log (b / (8 * s)) + Δ * Real.log (D / b) + E / Real.sqrt b
  let Bq := (2 * Δ)^2 / (8 * s) + (Δ + δ)^2 / b
  let Br := C * (K * (Δ / s) * (2 * Bl) + B * (4 * Bq))
  let Bf := A * B * ((5 / 4 : ℝ) * Δ + E)
  let fit (p : ℝ × ℝ) := J p * (e p.1 - f p.2) * (φFit p.1 / gFit p)
  let trueScore (p : ℝ × ℝ) := J p * (e p.1 - f p.2) * (φ p.1 / gTrue p)
  let frozen (p : ℝ × ℝ) := (k p.2 / p.2) * (e p.1 - f p.2) * φ p.1
  change |((∫ p, fit p ∂ R) - ∫ p, frozen p ∂ R) / s| ≤ _
  have hrepl : |(∫ p, fit p ∂ R) - ∫ p, trueScore p ∂ R| ≤ μ.real univ * Br := by
    rw [← integral_sub hiFit hiTrue]
    have heq : ∀ p, fit p - trueScore p =
        J p * (e p.1 - f p.2) * (φFit p.1 / gFit p - φ p.1 / gTrue p) := by
      intro p
      dsimp only [fit, trueScore]
      ring
    change |∫ p, fit p - trueScore p ∂ R| ≤ _
    simp only [heq]
    rw [hmul₁, hmul₂, mul_assoc (μ.real univ) C] at hreplace
    refine hreplace.trans (mul_le_mul_of_nonneg_left ?_ (measureReal_nonneg (μ := μ)))
    dsimp only [Br]
    exact mul_le_mul_of_nonneg_left
      (add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbds.1 (by norm_num))
          (mul_nonneg hK (div_nonneg hΔ hs.le)))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbds.2 (by norm_num)) hB))
      hC
  have hfrozen : |(∫ p, trueScore p ∂ R) - ∫ p, frozen p ∂ R| ≤ μ.real univ * Bf := by
    rw [← integral_sub hiTrue hiFrozen]
    have heq : ∀ p, trueScore p - frozen p =
        (J p / gTrue p - k p.2 / p.2) * (e p.1 - f p.2) * φ p.1 := by
      intro p
      dsimp only [trueScore, frozen]
      ring
    change |∫ p, trueScore p - frozen p ∂ R| ≤ _
    simp only [heq]
    exact hfreeze.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hfb (mul_nonneg hA hB)) (measureReal_nonneg (μ := μ)))
  have hboth := add_le_add hrepl hfrozen
  rw [← mul_add] at hboth
  have hnonneg : 0 ≤ Br + Bf := by
    have h₁ : 0 ≤ Real.log (b / (8 * s)) :=
      Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using hsb))
    have h₂ : 0 ≤ Real.log (D / b) :=
      Real.log_nonneg ((le_div_iff₀ (ha.trans_le hsb)).2 (by simpa using hbD))
    have hb : 0 < b := ha.trans_le hsb
    dsimp only [Br, Bl, Bq, Bf]
    positivity
  have hμ : μ.real univ = volume.real W := by simp [μ, Measure.real]
  rw [abs_div, abs_of_pos hs]
  apply (div_le_iff₀ hs).2
  calc
    _ ≤ _ := abs_sub_le _ (∫ p, trueScore p ∂ R) _
    _ ≤ μ.real univ * (Br + Bf) := hboth
    _ ≤ (6*s) * (Br + Bf) := by
      rw [hμ]
      exact mul_le_mul_of_nonneg_right hW hnonneg
    _ = _ := by dsimp only [Br, Bl, Bq, Bf]; ring

#print axioms chart_freeze_integral
#print axioms buffered_chart_error


open LEANG1

/-- Remove the two intermediate-width rectangles from the ordered triangle.
The remaining integral can be bounded using the near, far and tail budgets
without making a sign choice on the two intermediate orientations. -/
theorem ordered_triangle_partner_split {y s D : ℝ}
    (hs : 0 < s) (hD : 8 * s ≤ D) (hy₀ : 0 < y - D) (hy₁ : y + D < 1)
    {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g (orderedTriangle 0 1)) :
    let W := Icc (y - 3 * s) (y + 3 * s)
    let right := W ×ˢ Ioc (y + 8 * s) (y + D)
    let left := Ico (y - D) (y - 8 * s) ×ˢ W
    (∫ p in orderedTriangle 0 1, g p) =
      (∫ p in orderedTriangle 0 1 \ (right ∪ left), g p) +
        ((∫ t in W, ∫ d in Ioc (8 * s) D, g (t, y + d)) +
          (∫ t in W, ∫ d in Ioc (8 * s) D, g (y - d, t))) := by
  dsimp only
  let W := Icc (y - 3 * s) (y + 3 * s)
  let right := W ×ˢ Ioc (y + 8 * s) (y + D)
  let left := Ico (y - D) (y - 8 * s) ×ˢ W
  have hr : right ⊆ orderedTriangle 0 1 := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ⟨by linarith [hv.1], by linarith [hv.2]⟩, by linarith [ht.2,hv.1]⟩
  have hl : left ⊆ orderedTriangle 0 1 := by
    rintro ⟨v, t⟩ ⟨hv, ht⟩
    exact ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1,hv.2]⟩
  have hd : Disjoint right left := by
    refine disjoint_left.2 ?_
    rintro ⟨t, v⟩ ⟨ht, _⟩ ⟨ht', _⟩
    linarith [ht.1, ht'.2]
  have hlm : MeasurableSet left := measurableSet_Ico.prod measurableSet_Icc
  have hrm : MeasurableSet right := measurableSet_Icc.prod measurableSet_Ioc
  have hiR := hg.mono_set hr
  have hiL := hg.mono_set hl
  obtain ⟨hR, hL⟩ := oriented_partner_charts W hD hiR hiL
  have hdiff := integral_diff (hrm.union hlm) hg (union_subset hr hl)
  have hu := setIntegral_union hd hlm hiR hiL
  change (∫ p in orderedTriangle 0 1, g p) =
    (∫ p in orderedTriangle 0 1 \ (right ∪ left), g p) + _
  rw [hdiff, hu, hR, hL]
  ring

/-- Assemble the normalized equation (10) from the rectangle score bound
and the population comparison on both charts, keeping the discarded
near, far and tail contribution explicit. -/
theorem equation10_of_chart_bounds
    (W : Set ℝ) {φ e k₁ k₂ e₁ e₂ : ℝ → ℝ}
    {s D j C M Δ pop residual fit₁ fit₂ Bpop Bnear B₁ B₂ : ℝ}
    (hs : 0 < s) (hD : 8 * s ≤ D)
    (hφ : IntegrableOn φ W) (heφ : IntegrableOn (fun t => e t * φ t) W)
    (hnorm : ∫ t in W, φ t = s)
    (havg : |(∫ t in W, e t * φ t) / s| ≤ Δ)
    (hk₁ : IntervalIntegrable (fun d => k₁ d / d) volume (8 * s) D)
    (hk₂ : IntervalIntegrable (fun d => k₂ d / d) volume (8 * s) D)
    (he₁ : IntervalIntegrable (fun d => (k₁ d / d) * e₁ d) volume (8 * s) D)
    (he₂ : IntervalIntegrable (fun d => (k₂ d / d) * e₂ d) volume (8 * s) D)
    (hcut : IntervalIntegrable (fun d => (k₁ d * e₁ d + k₂ d * e₂ d) / d) volume s (8 * s))
    (hcutBound : ∀ d ∈ Icc s (8 * s), |k₁ d * e₁ d + k₂ d * e₂ d| ≤ M)
    (hrow : ∀ d ∈ Icc (8 * s) D, |k₁ d + k₂ d - 2 * j| ≤ C * d)
    (hdecomp : pop = residual + (fit₁ + fit₂))
    (hpop : |pop / s| ≤ Bpop) (hresidual : |residual / s| ≤ Bnear)
    (hR : |(fit₁ - ∫ t in W, ∫ d in Ioc (8 * s) D, (k₁ d / d) * (e t - e₁ d) * φ t) / s| ≤ B₁)
    (hL : |(fit₂ - ∫ t in W, ∫ d in Ioc (8 * s) D, (k₂ d / d) * (e t - e₂ d) * φ t) / s| ≤ B₂) :
    |2 * j * Real.log (1 / s) * ((∫ t in W, e t * φ t) / s) -
      LEANTILT.radialTilt (fun d => k₁ d * e₁ d + k₂ d * e₂ d) D s| ≤
      Bpop + Bnear + B₁ + B₂ + ((C * (D - 8 * s) + |2 * j * Real.log (D / 8)|) * Δ +
        M * Real.log 8) := by
  let avg := (∫ t in W, e t * φ t) / s
  let f₁ := ∫ t in W, ∫ d in Ioc (8 * s) D, (k₁ d / d) * (e t - e₁ d) * φ t
  let f₂ := ∫ t in W, ∫ d in Ioc (8 * s) D, (k₂ d / d) * (e t - e₂ d) * φ t
  let target := 2 * j * Real.log (1 / s) * avg -
    LEANTILT.radialTilt (fun d => k₁ d * e₁ d + k₂ d * e₂ d) D s
  have hfrozen := LEANANN.folded_frozen_annular_score W hs hD hφ heφ hnorm havg
    hk₁ hk₂ he₁ he₂ hcut hcutBound hrow
  change |target - (f₁ + f₂) / s| ≤ _ at hfrozen
  have hR' : |(f₁ - fit₁) / s| ≤ B₁ := by rwa [← neg_sub, neg_div, abs_neg]
  have hL' : |(f₂ - fit₂) / s| ≤ B₂ := by rwa [← neg_sub, neg_div, abs_neg]
  have hres' : |-residual / s| ≤ Bnear := by rwa [neg_div, abs_neg]
  change |target| ≤ _
  rw [show target = ((pop / s + (-residual / s)) + (f₁ - fit₁) / s) +
      (f₂ - fit₂) / s + (target - (f₁ + f₂) / s) by rw [hdecomp]; ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add hpop hres')) hR')) hL')) hfrozen)

#print axioms ordered_triangle_partner_split
#print axioms equation10_of_chart_bounds


/-- A chart's fitted and true gaps are both bounded below by half its
radius whenever the two absolute fitting errors use at most one eighth
of that radius. The same argument gives the two gap replacement bounds. -/
theorem partner_chart_gaps
    {s d y t v : ℝ} {F : ℝ → ℝ}
    (hs : 0 < s) (hd : 8*s ≤ d) (ht : |t-y| ≤ 3*s) (hv : |v-y| = d)
    (he : |F t-t| + |F v-v| ≤ d/8) :
    d/2 ≤ |F v-F t| ∧ d/2 ≤ |v-t| ∧
      abs (|F v-F t| - |v-t|) ≤ |F t-t| + |F v-v| ∧
      abs (|v-t| - d) ≤ 3*s := by
  have h₁ := abs_abs_sub_abs_le_abs_sub (F v-F t) (v-t)
  have h₂ := abs_abs_sub_abs_le_abs_sub (v-t) (v-y)
  have h₃ : |(F v-F t)-(v-t)| ≤ |F t-t| + |F v-v| := by
    rw [show (F v-F t)-(v-t) = (F v-v)-(F t-t) by ring]
    have h := abs_sub_le (F v-v) 0 (F t-t)
    rw [sub_zero, zero_sub, abs_neg] at h
    linarith only [h]
  have ht' : |(v-t)-(v-y)| ≤ 3*s := by
    rw [show (v-t)-(v-y) = -(t-y) by ring, abs_neg]
    exact ht
  have htrue : abs (|v-t|-d) ≤ 3*s := by rw [← hv]; exact h₂.trans ht'
  have hfit := h₁.trans h₃
  refine ⟨?_, ?_, hfit, htrue⟩ <;> linarith [(abs_le.mp hfit).1, (abs_le.mp htrue).1]

#print axioms partner_chart_gaps

/-- Apply the partner charts to the actual signed middle-cell integrand.
The two remote terms differ only by the sign of the partner displacement. -/
theorem signed_middle_partner_split
    {y s D : ℝ} (hs : 0 < s) (hD : 8*s ≤ D)
    (hy₀ : 0 < y-D) (hy₁ : y+D < 1)
    {J : ℝ × ℝ → ℝ} {F φ ψ : ℝ → ℝ} (hF : Monotone F)
    (hφ : ∀ x, HasDerivAt φ (ψ x) x) (hψ : Continuous ψ)
    (hremote : ∀ v, 8*s < |v-y| → φ (F v) = 0)
    (hsep : ∀ t ∈ Icc (y - 3*s) (y + 3*s), ∀ v, |v-y| ∈ Ioc (8*s) D → F t ≠ F v) :
    let W := Icc (y - 3*s) (y + 3*s)
    let R := (W ×ˢ Ioc (y+8*s) (y+D)) ∪ (Ico (y-D) (y-8*s) ×ˢ W)
    let e := fun t => F t - t
    let g := fun p : ℝ × ℝ => J p * (e p.2 - e p.1) * LEANTILT2.score ψ (F p.1) (F p.2)
    IntegrableOn g (orderedTriangle 0 1) →
    (∫ p in orderedTriangle 0 1, g p) =
      (∫ p in orderedTriangle 0 1 \ R, g p) +
      ((∫ t in W, ∫ d in Ioc (8*s) D,
        J (t,y+d) * (e t - e (y+d)) * (φ (F t) / |F (y+d) - F t|)) +
       (∫ t in W, ∫ d in Ioc (8*s) D,
        J (y-d,t) * (e t - e (y-d)) * (φ (F t) / |F (y-d) - F t|))) := by
  dsimp only
  intro hg
  rw [ordered_triangle_partner_split hs hD hy₀ hy₁ hg]
  congr 1
  apply congrArg₂ (· + ·)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    apply setIntegral_congr_fun measurableSet_Ioc
    intro d hd
    have hpos : (0 : ℝ) < d := by linarith [hd.1]
    have hr : |y+d-y| = d := by rw [show y+d-y=d by ring, abs_of_pos hpos]
    have hsep' := hsep t ht (y+d) (by simpa only [hr] using hd)
    have h := (oriented_middle_scores hF hφ hψ (hremote _ (by simpa only [hr] using hd.1)) hsep').1
      (by linarith [ht.2,hd.1])
    linear_combination J (t,y+d) * h
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    apply setIntegral_congr_fun measurableSet_Ioc
    intro d hd
    have hpos : (0 : ℝ) < d := by linarith [hd.1]
    have hr : |y-d-y| = d := by rw [show y-d-y= -d by ring, abs_neg, abs_of_pos hpos]
    have hsep' := hsep t ht (y-d) (by simpa only [hr] using hd)
    have h := (oriented_middle_scores hF hφ hψ (hremote _ (by simpa only [hr] using hd.1)) hsep').2
      (by linarith [ht.1,hd.1])
    linear_combination J (y-d,t) * h

#print axioms signed_middle_partner_split


/-- Sufficient finite-scale inequalities for the three buffered comparison
costs to be bounded by a multiple of the local error plus visit energy. -/
theorem buffered_chart_rate
    {s b D Δ δ E C B K A T : ℝ}
    (hs : 0 < s) (hΔ : 0 ≤ Δ) (hE : 0 ≤ E) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hr : Δ / s ≤ 1)
    (hlog₁ : (Δ / s) * Real.log (b / (8*s)) ≤ 1)
    (hlog₂ : (Δ / s) * Real.log (D / b) ≤ 1)
    (hroot : (Δ / s) / Real.sqrt b ≤ 1)
    (houter : (Δ+δ)^2 / b ≤ T*Δ) :
    6 * (C * (2 * K * (Δ / s) *
        (2 * Δ * Real.log (b / (8*s)) + Δ * Real.log (D / b) + E / Real.sqrt b) +
        4 * B * ((2 * Δ)^2 / (8*s) + (Δ + δ)^2 / b)) +
        A * B * ((5 / 4 : ℝ) * Δ + E)) ≤
      6 * (C * (6*K + 4*B*(1/2 + T)) + (5/4 : ℝ)*A*B) * (Δ+E) := by
  have hlin : (Δ/s) *
      (2*Δ*Real.log (b/(8*s)) + Δ*Real.log (D/b) + E/Real.sqrt b) ≤ 3*Δ + E := by
    have h₁ := mul_le_mul_of_nonneg_left hlog₁ (show 0 ≤ 2*Δ by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hlog₂ hΔ
    have h₃ := mul_le_mul_of_nonneg_left hroot hE
    calc
      _ = (2*Δ)*((Δ/s)*Real.log (b/(8*s))) + Δ*((Δ/s)*Real.log (D/b)) +
          E*((Δ/s)/Real.sqrt b) := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := by linarith only [h₁,h₂,h₃]
  have hquad : (2*Δ)^2/(8*s) + (Δ+δ)^2/b ≤ (1/2+T)*Δ := by
    have heq : (2*Δ)^2/(8*s) = (Δ/2)*(Δ/s) := by
      field_simp
      ring
    rw [heq]
    have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ Δ/2 by positivity)
    linarith only [hm,houter]
  have hc₁ : 2*K*((Δ/s) *
      (2*Δ*Real.log (b/(8*s)) + Δ*Real.log (D/b) + E/Real.sqrt b)) ≤ 6*K*(Δ+E) := by
    apply (mul_le_mul_of_nonneg_left hlin (show 0 ≤ 2*K by positivity)).trans
    nlinarith only [mul_nonneg hK hE]
  have hc₂ : 4*B*((2*Δ)^2/(8*s)+(Δ+δ)^2/b) ≤ 4*B*(1/2+T)*(Δ+E) := by
    calc
      _ ≤ (4*B)*((1/2+T)*Δ) := mul_le_mul_of_nonneg_left hquad (by positivity)
      _ ≤ _ := by
        have hm := mul_nonneg (show 0 ≤ 4*B*(1/2+T) by positivity) hE
        nlinarith only [hm]
  have hc₃ : A*B*((5/4 : ℝ)*Δ+E) ≤ (5/4 : ℝ)*A*B*(Δ+E) := by
    nlinarith only [mul_nonneg (mul_nonneg hA hB) hE]
  have hsum := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hc₁ hc₂) hC) hc₃
  have h := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 6)
  nlinarith only [h]

#print axioms buffered_chart_rate


/-- The far middle cell has no singular factor. Cauchy–Schwarz on the
fixed partner domain controls its fitted error using the visit weight. -/
theorem far_middle_from_visit_energy
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {J q : ℝ × ℝ → ℝ} {e f m : ℝ → ℝ} {s Δ E B C K : ℝ}
    (hs : 0 < s) (hW : μ.real univ ≤ 6*s)
    (hΔ : 0 ≤ Δ) (hE : 0 ≤ E) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hW₂ : MemLp (fun v => f v * Real.sqrt (m v)) 2 ν)
    (hEn : Real.sqrt (∫ v, (f v * Real.sqrt (m v))^2 ∂ν) ≤ E)
    (hpoint : ∀ᵐ p ∂μ.prod ν,
      |q p| ≤ B ∧ |e p.1| ≤ Δ ∧ |J p| ≤ C ∧ |J p| ≤ K * Real.sqrt (m p.2)) :
    |(∫ p, J p * (e p.1 - f p.2) * q p ∂μ.prod ν) / s| ≤ 6 * B * (C*Δ + K*E) := by
  let w v := f v * Real.sqrt (m v)
  have hiw : Integrable (fun v => |w v|) ν := (hW₂.integrable (by norm_num)).abs
  have hL1 : (∫ v, |w v| ∂ν) ≤ E := by
    have ha : MemLp w (ENNReal.ofReal (2 : ℝ)) ν := by simpa [w] using hW₂
    have hb : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) ν := memLp_const 1
    have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two ha hb
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, norm_one, mul_one, Real.one_rpow,
      integral_const, measureReal_univ_eq_one, one_smul, ← Real.sqrt_eq_rpow,
      one_pow, Real.sqrt_one] at hh
    exact hh.trans hEn
  let G v := B * (C * Δ + K * |w v|)
  have hiG : Integrable G ν := ((integrable_const _).add (hiw.const_mul K)).const_mul B
  have hprod : Integrable (fun p : ℝ × ℝ => G p.2) (μ.prod ν) := by
    simpa only [one_mul] using (integrable_const (μ := μ) (1 : ℝ)).mul_prod hiG
  have hbound : ∀ᵐ p ∂μ.prod ν, ‖J p * (e p.1 - f p.2) * q p‖ ≤ G p.2 := by
    filter_upwards [hpoint] with p hp
    obtain ⟨hq, he, hj, hjw⟩ := hp
    rw [Real.norm_eq_abs, show J p * (e p.1 - f p.2) * q p =
      q p * (J p * e p.1 - J p * f p.2) by ring, abs_mul]
    refine (mul_le_mul hq (abs_sub _ _) (abs_nonneg _) hB).trans ?_
    simp only [G, w, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ hB
    exact add_le_add (mul_le_mul hj he (abs_nonneg _) hC)
      ((mul_le_mul_of_nonneg_right hjw (abs_nonneg _)).trans_eq (by ring))
  have h := norm_integral_le_of_norm_le hprod hbound
  rw [integral_prod _ hprod] at h
  simp only [integral_const, smul_eq_mul, G] at h
  rw [integral_const_mul, integral_add (integrable_const _) (hiw.const_mul K),
    integral_const_mul, integral_const, measureReal_univ_eq_one (μ := ν), one_smul] at h
  have hb₁ : B * (C*Δ + K*(∫ v, |w v| ∂ν)) ≤ B*(C*Δ + K*E) :=
    mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hL1 hK) _) hB
  rw [abs_div, abs_of_pos hs]
  apply (div_le_iff₀ hs).2
  calc
    _ ≤ μ.real univ * (B * (C*Δ + K*(∫ v, |w v| ∂ν))) := by
      simpa only [Real.norm_eq_abs, integral_const_mul] using h
    _ ≤ μ.real univ * (B*(C*Δ + K*E)) :=
      mul_le_mul_of_nonneg_left hb₁ (measureReal_nonneg (μ := μ))
    _ ≤ (6*s) * (B*(C*Δ + K*E)) := mul_le_mul_of_nonneg_right hW (by positivity)
    _ = _ := by ring

#print axioms far_middle_from_visit_energy


open LEANMIX LEANK1B

/-- On the compact sampling law, the signed population score consists
of the two separated partner integrals and the complementary signed
population terms. This identifies the score entering Equation (10). -/
theorem population_score_partner_decomposition
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y s D : ℝ} (hs : 0 < s) (hD : 8*s ≤ D)
    (hy₀ : 0 < y-D) (hy₁ : y+D < 1)
    {F φ ψ : ℝ → ℝ} (hF : Monotone F)
    (hφ : ∀ x, HasDerivAt φ (ψ x) x) (hψ : Continuous ψ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (hm : Measurable (fun o => weakScore (LEANTILT2.score ψ) F (reduce o)))
    {K : ℝ} (hK : ∀ o, |weakScore (LEANTILT2.score ψ) F (reduce o)| ≤ K)
    (hremote : ∀ v, 8*s < |v-y| → φ (F v) = 0)
    (hsep : ∀ t ∈ Icc (y - 3*s) (y + 3*s), ∀ v, |v-y| ∈ Ioc (8*s) D → F t ≠ F v) :
    let W := Icc (y - 3*s) (y + 3*s)
    let R := (W ×ˢ Ioc (y+8*s) (y+D)) ∪ (Ico (y-D) (y-8*s) ×ˢ W)
    let T := orderedTriangle 0 1
    let e := fun t => F t - t
    let k := fun p => (Real.toNNReal (J p) : ℝ)
    let leftTail := fun p : ℝ × ℝ => k p * (e p.1 * LEANTILT2.score ψ 0 (F p.1))
    let rightTail := fun p : ℝ × ℝ => k p * (e p.2 * LEANTILT2.score ψ (F p.2) 1)
    let middle := fun p : ℝ × ℝ =>
      k p * (e p.2 - e p.1) * LEANTILT2.score ψ (F p.1) (F p.2)
    IntegrableOn leftTail T → IntegrableOn rightTail T → IntegrableOn middle T →
    -(∫ o, weakScore (LEANTILT2.score ψ) F (reduce o) ∂observationLaw μ id) =
      ((∫ p in T, leftTail p) - (∫ p in T, rightTail p) + (∫ p in T \ R, middle p)) +
      ((∫ t in W, ∫ d in Ioc (8*s) D, k (t,y+d) * (e t - e (y+d)) *
        (φ (F t) / |F (y+d) - F t|)) +
       (∫ t in W, ∫ d in Ioc (8*s) D, k (y-d,t) * (e t - e (y-d)) *
        (φ (F t) / |F (y-d) - F t|))) := by
  dsimp only
  intro hleft hright hmiddle
  let T := orderedTriangle 0 1
  let e (t : ℝ) := F t - t
  let k (p : ℝ × ℝ) := (Real.toNNReal (J p) : ℝ)
  let leftTail (p : ℝ × ℝ) := k p * (e p.1 * LEANTILT2.score ψ 0 (F p.1))
  let rightTail (p : ℝ × ℝ) := k p * (e p.2 * LEANTILT2.score ψ (F p.2) 1)
  let middle (p : ℝ × ℝ) := k p * (e p.2 - e p.1) * LEANTILT2.score ψ (F p.1) (F p.2)
  have eq (p : ℝ × ℝ) : k p * (e p.1 * LEANTILT2.score ψ 0 (F p.1) +
      (e p.2 - e p.1) * LEANTILT2.score ψ (F p.1) (F p.2) -
      e p.2 * LEANTILT2.score ψ (F p.2) 1) = (leftTail p - rightTail p) + middle p := by
    dsimp only [leftTail, rightTail, middle]
    ring
  have hraw := LEANANN.signed_population_score_of_design μ hJ hμ hF.measurable hφ hψ h0 h1 hm hK
  change -(∫ o, weakScore (LEANTILT2.score ψ) F (reduce o) ∂observationLaw μ id) =
    (∫ p in T, k p * (e p.1 * LEANTILT2.score ψ 0 (F p.1) +
      (e p.2-e p.1)*LEANTILT2.score ψ (F p.1) (F p.2) -
      e p.2 * LEANTILT2.score ψ (F p.2) 1)) at hraw
  simp only [eq] at hraw
  rw [hraw]
  have hsum : (∫ p in T, leftTail p - rightTail p + middle p) =
      (∫ p in T, leftTail p) - (∫ p in T, rightTail p) + (∫ p in T, middle p) := by
    change Integrable leftTail (volume.restrict T) at hleft
    change Integrable rightTail (volume.restrict T) at hright
    change Integrable middle (volume.restrict T) at hmiddle
    exact (integral_add (hleft.sub hright) hmiddle).trans
      (congrArg (fun z => z + ∫ p in T, middle p) (integral_sub hleft hright))
  rw [hsum]
  have hsplit := signed_middle_partner_split hs hD hy₀ hy₁ hF hφ hψ hremote hsep hmiddle
  dsimp only at hsplit
  linear_combination hsplit

#print axioms population_score_partner_decomposition

end GW.LEANANN2
