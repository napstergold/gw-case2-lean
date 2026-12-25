import GW.LEANFULLB.EmpiricalWindow
import GW.LEANFULLB.WindowScales

/-! The score gain at a successful Poisson window, centered at the
original rather than the tilted intensity. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open GW.KMONL_5B (Configuration markSum)
open private measurable_retainedCellEndpoint measurable_retainedLogTilt
  abs_retainedCellWeight_le windowBump_bounds abs_retainedLogTilt_le
  from GW.LEANFULLB.MixedTrial

noncomputable section

/-- The lower rectangle gives a gain in the real compensator. A
successful tilted prefix therefore gives a positive score centered at
`nP`, uniformly over monotone fits close to the truth on the core. -/
theorem mixed_retained_score_of_success {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) (n : ℕ) (w : Configuration Cell)
    {a h b D c A : ℝ} (hh : 0 < h) (hhb : 2*h ≤ b) (hbD : b ≤ D) (hc : 0 ≤ c)
    {F : ℝ → ℝ} (hF : Monotone F)
    (hrect : ∀ p : ℝ × ℝ, p.1 ∈ Ioc (a-h/8) (a+h/8) → p.2-p.1 ∈ Icc b D →
      p ∈ orderedTriangle 0 1 ∧ c ≤ J p)
    (hclose : ∀ t ∈ Ioc (a-h/8) (a+h/8), |F t - t| ≤ h/8) :
    let P := (cellBase μ).withDensity (fun x => ENNReal.ofReal (cellMass id x))
    let ρ := (n : ℝ≥0∞) • P
    let ν := ρ.withDensity (fun x => ENNReal.ofReal (Real.exp (retainedLogTilt a h b D x)))
    let e := retainedCellEndpoint a h
    let g := retainedCellWeight a h b D
    let f := fun x => g x * windowBump a h (F (e x))
    (∀ t ∈ Icc (a-2*h) (a+2*h), |weightedPrefix ν e g (a-2*h) t w| ≤ A) →
    (n : ℝ) * (h/4) * ((c*h^2/32) * Real.log (D/b)) - h*A ≤ markSum f w - ∫ x, f x ∂ρ := by
  dsimp only
  let P := (cellBase μ).withDensity (fun x => ENNReal.ofReal (cellMass id x))
  let ρ := (n : ℝ≥0∞) • P
  let ℓ := retainedLogTilt a h b D
  let ν := ρ.withDensity (fun x => ENNReal.ofReal (Real.exp (ℓ x)))
  let e := retainedCellEndpoint a h
  let g := retainedCellWeight a h b D
  let f := fun x => g x * windowBump a h (F (e x))
  let gain := fun x => f x * (Real.exp (ℓ x) - 1)
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  letI : IsFiniteMeasure ρ := P.smul_finite (by simp [ρ])
  have hb : 0 < b := by linarith
  have hℓ := measurable_retainedLogTilt a h b D
  have hexp : Measurable (fun x => Real.exp (ℓ x)) := Real.continuous_exp.measurable.comp hℓ
  have hsmall (x : Cell) : |Real.exp (ℓ x) - 1| ≤ 1/2 := by
    have hx : |ℓ x| ≤ 1/4 := abs_retainedLogTilt_le hh.le hb hhb x
    exact (Real.abs_exp_sub_one_le (hx.trans (by norm_num))).trans (by linarith)
  have hνle : ν ≤ ENNReal.ofReal (3/2) • ρ := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x =>
      ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hsmall x)).2]))
  letI : IsFiniteMeasure (ENNReal.ofReal (3/2) • ρ) := ρ.smul_finite ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hνle
  have hf : Measurable f := (measurable_retainedCellWeight a h b D).mul
    ((windowBump_lipschitz a h).continuous.measurable.comp
      (hF.measurable.comp (measurable_retainedCellEndpoint a h)))
  have hbound (x : Cell) : |f x| ≤ (1/b)*(h/2) := by
    have hx := windowBump_bounds (a := a) hh.le (F (e x))
    rw [show f x = g x * windowBump a h (F (e x)) by rfl, abs_mul, abs_of_nonneg hx.1]
    exact mul_le_mul (abs_retainedCellWeight_le hb x) hx.2 hx.1 (one_div_pos.mpr hb).le
  have hscaled (x : Cell) : |Real.exp (ℓ x) * f x| ≤ (3/2)*((1/b)*(h/2)) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (by linarith [(abs_le.mp (hsmall x)).2]) (hbound x) (abs_nonneg _)
      (by norm_num)
  have hfi : Integrable f ρ := (integrable_const _).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hbound x)
  have hscaledInt : Integrable (fun x => Real.exp (ℓ x) * f x) ρ :=
    (integrable_const _).mono' (hexp.mul hf).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hscaled x)
  have hgainMeas : Measurable gain := hf.mul (hexp.sub_const 1)
  have hgainInt : Integrable gain P := (integrable_const (((1/b)*(h/2))*(1/2 : ℝ))).mono'
    hgainMeas.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, show gain x = f x * (Real.exp (ℓ x)-1) by rfl, abs_mul]
      exact mul_le_mul (hbound x) (hsmall x) (abs_nonneg _) (by positivity))
  have hgainNonneg (x : Cell) : 0 ≤ gain x := by
    have hx := (windowBump_bounds (a := a) hh.le (F (e x))).1
    have hw := (windowBump_bounds (a := a) hh.le (e x)).1
    change 0 ≤ (g x * windowBump a h (F (e x))) *
      (Real.exp (g x * windowBump a h (e x)) - 1)
    rcases le_total 0 (g x) with hg | hg
    · exact mul_nonneg (mul_nonneg hg hx) (sub_nonneg.mpr
        (Real.one_le_exp_iff.mpr (mul_nonneg hg hw)))
    · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hg hx)
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hg hw)))
  have hDrift := mixed_retained_tilt_drift hμ hF.measurable hh (by linarith : h ≤ b) hbD hc hrect hclose
  dsimp only at hDrift
  have hGainForm : (fun x => ENNReal.ofReal (gain x)) = Sum.elim (fun _ => 0)
      (Sum.elim (fun p => ENNReal.ofReal (windowBump a h (F (retainedEndpoint a h p)) *
        retainedWeight a h b D p * (Real.exp (retainedWeight a h b D p *
          windowBump a h (retainedEndpoint a h p)) - 1))) (fun _ => 0)) := by
    funext x
    rcases x with x | p | x
    · simp [gain, f, g, retainedCellWeight]
    · simp only [gain, f, ℓ, g, e, retainedLogTilt, retainedCellWeight, retainedCellEndpoint,
        Sum.elim_inr, Sum.elim_inl]
      rw [mul_comm (retainedWeight a h b D p) (windowBump a h (F (retainedEndpoint a h p)))]
    · simp [gain, f, g, retainedCellWeight]
  rw [← hGainForm, ← ofReal_integral_eq_lintegral_ofReal hgainInt (ae_of_all _ hgainNonneg),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ h/4)] at hDrift
  have hgainLower : (h/4) * ((c*h^2/32) * Real.log (D/b)) ≤ ∫ x, gain x ∂P :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hgainNonneg)).mp hDrift
  have hCenter : (∫ x, f x ∂ν) - (∫ x, f x ∂ρ) = (n : ℝ) * ∫ x, gain x ∂P := by
    change (∫ x, f x ∂ρ.withDensity (fun x => ENNReal.ofReal (Real.exp (ℓ x)))) - _ = _
    rw [integral_withDensity_eq_integral_toReal_smul hexp.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    rw [← integral_sub hscaledInt hfi]
    have heq : (fun x => Real.exp (ℓ x) * f x - f x) = gain := by
      funext x
      dsimp only [gain]
      ring
    rw [heq, show ρ = (n : ℝ≥0∞) • P by rfl, integral_smul_measure]
    simp only [ENNReal.toReal_natCast, smul_eq_mul, gain]
  intro hp
  have hPrefix := retained_fitted_score_of_prefix ν w hh.le hb hF hp
  dsimp only at hPrefix
  have hGained := mul_le_mul_of_nonneg_left hgainLower (Nat.cast_nonneg (α := ℝ) n)
  have heq : (n : ℝ) * (h/4) * ((c*h^2/32) * Real.log (D/b)) =
      (n : ℝ) * ((h/4) * ((c*h^2/32) * Real.log (D/b))) := by ring
  rw [heq]
  linarith [neg_le_of_abs_le hPrefix]

/-- The logarithmic gain leaves a fixed fraction of `n h³ log n`
after paying the error of a successful tilted prefix. -/
theorem eventually_retained_drift_budget {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let h := ε * cubeRate n
      let L := Real.log n
      let b := h * L ^ (1/4 : ℝ)
      let D := (n : ℝ) ^ (-(1/12) : ℝ)
      (c/2048) * ((n : ℝ)*h^3*L) ≤
        (n : ℝ) * (h/4) * ((c*h^2/32) * Real.log (D/b)) - h*((c/2048)*n*h^2*L) := by
  have hratio := (tendsto_window_gap_log hε).eventually
    (lt_mem_nhds (by norm_num : (1/8 : ℝ) < 1/4))
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hratio, hnat.eventually_gt_atTop 1] with n hratio hn
  let h := ε * cubeRate n
  let L := Real.log n
  let b := h * L ^ (1/4 : ℝ)
  let D := (n : ℝ) ^ (-(1/12) : ℝ)
  have hL : 0 < L := Real.log_pos hn
  have hh : 0 < h := mul_pos hε (Real.rpow_pos_of_pos (zero_lt_one.trans hn) _)
  have hgap : L/8 ≤ Real.log (D/b) := by
    have hr : (1/8 : ℝ) < Real.log (D/b) / L := hratio
    have := (lt_div_iff₀ hL).mp hr
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hgap (show 0 ≤ (n : ℝ)*(h/4)*(c*h^2/32) by positivity)
  change (c/2048) * ((n : ℝ)*h^3*L) ≤
    (n : ℝ)*(h/4)*((c*h^2/32)*Real.log (D/b)) - h*((c/2048)*n*h^2*L)
  nlinarith only [hscaled]

#print axioms mixed_retained_score_of_success
#print axioms eventually_retained_drift_budget

end
end GW.LEANFULLB
