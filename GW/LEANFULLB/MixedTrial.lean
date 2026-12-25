import GW.LEANFULLB.MixedWindow
import GW.LEANFULLB.WindowTrial

/-! The trial probability for a retained window at the observed-cell
Poisson intensity. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open GW.KMONL_5B (intensityPoisson)

noncomputable section

def retainedCellEndpoint (a h : ℝ) : Cell → ℝ :=
  Sum.elim id (Sum.elim (retainedEndpoint a h) id)

def retainedLogTilt (a h b D : ℝ) (c : Cell) : ℝ :=
  retainedCellWeight a h b D c * windowBump a h (retainedCellEndpoint a h c)

private theorem measurable_retainedCellEndpoint (a h : ℝ) :
    Measurable (retainedCellEndpoint a h) :=
  measurable_id.sumElim ((measurable_retainedEndpoint a h).sumElim measurable_id)

private theorem measurable_retainedLogTilt (a h b D : ℝ) :
    Measurable (retainedLogTilt a h b D) :=
  (measurable_retainedCellWeight a h b D).mul
    ((windowBump_lipschitz a h).continuous.measurable.comp (measurable_retainedCellEndpoint a h))

private theorem abs_retainedCellWeight_le {a h b D : ℝ} (hb : 0 < b) (c : Cell) :
    |retainedCellWeight a h b D c| ≤ 1 / b := by
  rcases c with x | p | x
  · simpa [retainedCellWeight] using (one_div_pos.mpr hb).le
  · exact abs_retainedWeight_le hb p
  · simpa [retainedCellWeight] using (one_div_pos.mpr hb).le

private theorem windowBump_bounds {a h : ℝ} (hh : 0 ≤ h) (v : ℝ) :
    0 ≤ windowBump a h v ∧ windowBump a h v ≤ h/2 :=
  ⟨le_max_left _ _, max_le (by positivity) (sub_le_self _ (abs_nonneg _))⟩

private theorem abs_retainedLogTilt_le {a h b D : ℝ} (hh : 0 ≤ h) (hb : 0 < b)
    (hhb : 2*h ≤ b) (c : Cell) : |retainedLogTilt a h b D c| ≤ 1/4 := by
  obtain ⟨hlo, hhi⟩ := windowBump_bounds (a := a) hh (retainedCellEndpoint a h c)
  rw [retainedLogTilt, abs_mul, abs_of_nonneg hlo]
  calc
    _ ≤ (1/b) * (h/2) := mul_le_mul (abs_retainedCellWeight_le hb c) hhi hlo
      (one_div_pos.mpr hb).le
    _ = (h/2) / b := by ring
    _ ≤ 1/4 := (div_le_iff₀ hb).mpr (by linarith)

/-- At intensity `nP`, the square of the log tilt is of order
`n h³ log(D/b)` and the tilted prefix variance is of order
`n h log(D/b)`. Both constants are uniform in the window center. -/
theorem mixed_window_variances {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {a h b D C : ℝ}
    (hh : 0 ≤ h) (hb : 0 < b) (hhb : 2*h ≤ b) (hbD : b ≤ D) (hC : 0 ≤ C)
    (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C) (n : ℕ) :
    let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
    let ρ := (n : ℝ≥0∞) • P
    let e := retainedCellEndpoint a h
    let g := retainedCellWeight a h b D
    let ℓ := retainedLogTilt a h b D
    let ν := ρ.withDensity (fun c => ENNReal.ofReal (Real.exp (ℓ c)))
    (∫ c, ℓ c ^ 2 ∂ρ) ≤ (2*C) * n * h^3 * Real.log (D/b) ∧
      (∫ c in e ⁻¹' Icc (a-2*h) (a+2*h), g c ^ 2 ∂ν) ≤
        (12*C) * n * h * Real.log (D/b) := by
  dsimp only
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  let ρ := (n : ℝ≥0∞) • P
  let e := retainedCellEndpoint a h
  let g := retainedCellWeight a h b D
  let ℓ := retainedLogTilt a h b D
  let ν := ρ.withDensity (fun c => ENNReal.ofReal (Real.exp (ℓ c)))
  have hlog : 0 ≤ Real.log (D/b) := Real.log_nonneg ((le_div_iff₀ hb).mpr (by simpa))
  have hg := measurable_retainedCellWeight a h b D
  have hℓ := measurable_retainedLogTilt a h b D
  have hsquare : (∫⁻ c, ENNReal.ofReal (g c ^ 2) ∂ρ) ≤
      ENNReal.ofReal (8*C * n * h * Real.log (D/b)) := by
    have hP := mixed_retained_square_budget hμ (a := a) (h := h) hb hbD hC
      (fun p hp _ => hcap p hp)
    change (∫⁻ c, ENNReal.ofReal (g c ^ 2) ∂((n : ℝ≥0∞) • P)) ≤ _
    rw [lintegral_smul_measure, smul_eq_mul]
    calc
      _ ≤ (n : ℝ≥0∞) * (2 * (ENNReal.ofReal (4*h) * ENNReal.ofReal (C * Real.log (D/b)))) :=
        mul_le_mul_left' hP _
      _ = _ := by
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*h),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1
        ring
  have htilt : ν ≤ ENNReal.ofReal (3/2) • ρ := by
    change ρ.withDensity _ ≤ _
    rw [← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun c => ENNReal.ofReal_le_ofReal ?_)
    have hsmall : |ℓ c| ≤ 1/4 := abs_retainedLogTilt_le hh hb hhb c
    have h := Real.abs_exp_sub_one_le (hsmall.trans (by norm_num))
    linarith [(abs_le.mp h).2]
  have real_bound {σ : Measure Cell} {f : Cell → ℝ} (hm : Measurable f)
      (hn : ∀ c, 0 ≤ f c) {A : ℝ} (hA : 0 ≤ A)
      (hint : (∫⁻ c, ENNReal.ofReal (f c) ∂σ) ≤ ENNReal.ofReal A) :
      (∫ c, f c ∂σ) ≤ A := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable,
      ← ENNReal.toReal_ofReal hA]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hint
  constructor
  · apply real_bound (hℓ.pow_const 2) (fun _ => sq_nonneg _) (by positivity)
    calc
      _ ≤ ∫⁻ c, ENNReal.ofReal ((h/2)^2) * ENNReal.ofReal (g c ^ 2) ∂ρ := by
        apply lintegral_mono
        intro c
        obtain ⟨hlo, hhi⟩ := windowBump_bounds (a := a) hh (e c)
        change ENNReal.ofReal (ℓ c ^ 2) ≤ ENNReal.ofReal ((h/2)^2) * ENNReal.ofReal (g c ^ 2)
        rw [← ENNReal.ofReal_mul (sq_nonneg (h/2))]
        apply ENNReal.ofReal_le_ofReal
        change (g c * windowBump a h (e c)) ^ 2 ≤ _
        rw [mul_pow, mul_comm ((h/2)^2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo hhi 2) (sq_nonneg _)
      _ ≤ ENNReal.ofReal ((h/2)^2) * ENNReal.ofReal (8*C * n * h * Real.log (D/b)) := by
        rw [lintegral_const_mul _ (hg.pow_const 2).ennreal_ofReal]
        exact mul_le_mul_left' hsquare _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg (h/2))]
        congr 1
        ring
  · apply real_bound (hg.pow_const 2) (fun _ => sq_nonneg _) (by positivity)
    calc
      _ ≤ ∫⁻ c, ENNReal.ofReal (g c ^ 2) ∂(ENNReal.ofReal (3/2) • ρ) :=
        lintegral_mono' ((Measure.restrict_le_self).trans htilt) le_rfl
      _ ≤ ENNReal.ofReal (3/2) * ENNReal.ofReal (8*C * n * h * Real.log (D/b)) := by
        rw [lintegral_smul_measure, smul_eq_mul]
        exact mul_le_mul_left' hsquare _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3/2)]
        congr 1
        ring

/-- Under the mixed model, a retained window meets its tilted prefix
cutoff with the probability required by S8. The cutoff and bound apply
uniformly to every center in the grid. -/
theorem eventually_mixed_window_trial {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {ε κ C : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C) :
    ∀ᶠ n : ℕ in atTop, let h := ε * cubeRate n
      let L := Real.log n
      let b := h * L ^ (1/4 : ℝ)
      let D := (n : ℝ) ^ (-(1/12) : ℝ)
      let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
      let ρ := (n : ℝ≥0∞) • P
      ∀ a : ℝ, let e := retainedCellEndpoint a h
        let g := retainedCellWeight a h b D
        let ℓ := retainedLogTilt a h b D
        let ν := ρ.withDensity (fun c => ENNReal.ofReal (Real.exp (ℓ c)))
        ENNReal.ofReal (Real.exp (-((4*(2*C)+1)*ε^3) * L)) * (1/2) ≤
          intensityPoisson ρ {w | ∀ t ∈ Icc (a-2*h) (a+2*h),
            |weightedPrefix ν e g (a-2*h) t w| ≤ κ * n * h^2 * L} := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hNat
  have hbLarge := ((tendsto_rpow_atTop (by norm_num : 0 < (1/4 : ℝ))).comp hL).eventually_ge_atTop 2
  have hgap := tendsto_window_gap_log hε
  filter_upwards [eventually_window_trial_success (α := Cell) hε hκ (2*C) (12*C),
    hNat.eventually_gt_atTop 1,
    hbLarge, hgap.eventually_const_lt (by norm_num : (0 : ℝ) < 1/4),
    hgap.eventually_lt_const (by norm_num : (1/4 : ℝ) < 1)] with n htrial hn hlarge hlo hhi
  dsimp only [Function.comp_apply] at hn hlarge
  let h := ε * cubeRate n
  let L := Real.log n
  let b := h * L ^ (1/4 : ℝ)
  let D := (n : ℝ) ^ (-(1/12) : ℝ)
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  let ρ := (n : ℝ≥0∞) • P
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hh : 0 < h := mul_pos hε (Real.rpow_pos_of_pos hn₀ _)
  have hL₀ : 0 < L := Real.log_pos hn
  have hb : 0 < b := mul_pos hh (Real.rpow_pos_of_pos hL₀ _)
  have hD : 0 < D := Real.rpow_pos_of_pos hn₀ _
  have hhb : 2*h ≤ b := by simpa [b, mul_comm] using mul_le_mul_of_nonneg_left hlarge hh.le
  have hlog₀ : 0 < Real.log (D/b) := (div_pos_iff_of_pos_right hL₀).mp hlo
  have hbD : b ≤ D := by
    have hratio := (Real.log_pos_iff (div_nonneg hD.le hb.le)).mp hlog₀
    simpa using ((lt_div_iff₀ hb).mp hratio).le
  have hlog₁ : Real.log (D/b) ≤ L := by
    have := (div_lt_iff₀ hL₀).mp hhi
    simpa only [one_mul] using this.le
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  letI : IsFiniteMeasure ρ := P.smul_finite (by simp)
  dsimp only at htrial ⊢
  intro a
  have hv := mixed_window_variances hμ (a := a) hh.le hb hhb hbD hC hcap n
  dsimp only at hv
  refine htrial ρ (measurable_retainedCellEndpoint a h) (measurable_retainedCellWeight a h b D)
    (measurable_retainedLogTilt a h b D) (abs_retainedLogTilt_le hh.le hb hhb)
    (one_div_pos.mpr hb).le (abs_retainedCellWeight_le hb) (a := a-2*h) (b := a+2*h)
    (by linarith) ?_ ?_
  · calc
      _ ≤ (2*C) * n * h^3 * Real.log (D/b) := hv.1
      _ ≤ (2*C) * n * h^3 * L :=
        mul_le_mul_of_nonneg_left hlog₁ (by positivity)
      _ = _ := by dsimp only [h, L]; ring
  · exact hv.2.trans (mul_le_mul_of_nonneg_left hlog₁
      (show 0 ≤ (12*C) * (n : ℝ) * h by positivity))

#print axioms mixed_window_variances
#print axioms eventually_mixed_window_trial

end
end GW.LEANFULLB
