import GW.LEANC3.Annular
import GW.LEANANN.Localized
import GW.LEANH2.Oracle

/-! Population terms for the localized annular score on the quantile scale.
The left and right partners use the same increasing radius coordinate. -/

open Set MeasureTheory
open scoped Interval

namespace GW.LEANANN

private theorem frozen_side {window remote : Set ℝ} {e f φ k : ℝ → ℝ} {s : ℝ}
    (hφ : IntegrableOn φ window) (heφ : IntegrableOn (fun t => e t * φ t) window)
    (hk : IntegrableOn k remote) (hkf : IntegrableOn (fun d => k d * f d) remote)
    (hnorm : ∫ t in window, φ t = s) (hs : s ≠ 0) :
    (∫ t in window, ∫ d in remote, k d * (e t - f d) * φ t) / s =
      ((∫ t in window, e t * φ t) / s) * (∫ d in remote, k d) -
      (∫ d in remote, k d * f d) := by
  have hinner (t : ℝ) : (∫ d in remote, k d * (e t - f d) * φ t) =
      (∫ d in remote, k d) * (e t * φ t) - (∫ d in remote, k d * f d) * φ t := by
    simp_rw [show ∀ d, k d * (e t - f d) * φ t =
        k d * (e t * φ t) - (k d * f d) * φ t by intro d; ring]
    rw [integral_sub (hk.mul_const _) (hkf.mul_const _), integral_mul_const, integral_mul_const]
  simp_rw [hinner]
  rw [integral_sub (heφ.const_mul _) (hφ.const_mul _), integral_const_mul, integral_const_mul,
    hnorm, sub_div, mul_div_assoc, mul_div_cancel_right₀ _ hs, mul_comm]

/-- Factor the two frozen scores and compare their sum to the exact target
in (10). The two oriented row errors are added before taking an absolute
value. The discarded band begins at the original radius s. -/
theorem folded_frozen_annular_score
    (window : Set ℝ) {φ e k₁ k₂ e₁ e₂ : ℝ → ℝ} {s D j C M Δ : ℝ}
    (hs : 0 < s) (hD : 8 * s ≤ D)
    (hφ : IntegrableOn φ window) (heφ : IntegrableOn (fun t => e t * φ t) window)
    (hnorm : ∫ t in window, φ t = s)
    (havg : |(∫ t in window, e t * φ t) / s| ≤ Δ)
    (hk₁ : IntervalIntegrable (fun d => k₁ d / d) volume (8 * s) D)
    (hk₂ : IntervalIntegrable (fun d => k₂ d / d) volume (8 * s) D)
    (he₁ : IntervalIntegrable (fun d => (k₁ d / d) * e₁ d) volume (8 * s) D)
    (he₂ : IntervalIntegrable (fun d => (k₂ d / d) * e₂ d) volume (8 * s) D)
    (hcut : IntervalIntegrable (fun d => (k₁ d * e₁ d + k₂ d * e₂ d) / d) volume s (8 * s))
    (hcutBound : ∀ d ∈ Icc s (8 * s), |k₁ d * e₁ d + k₂ d * e₂ d| ≤ M)
    (hrow : ∀ d ∈ Icc (8 * s) D, |k₁ d + k₂ d - 2 * j| ≤ C * d) :
    let avg := (∫ t in window, e t * φ t) / s
    let frozen := ((∫ t in window, ∫ d in Ioc (8 * s) D, (k₁ d / d) * (e t - e₁ d) * φ t) +
      (∫ t in window, ∫ d in Ioc (8 * s) D, (k₂ d / d) * (e t - e₂ d) * φ t)) / s
    |2 * j * Real.log (1 / s) * avg -
      LEANTILT.radialTilt (fun d => k₁ d * e₁ d + k₂ d * e₂ d) D s - frozen| ≤
      (C * (D - 8 * s) + |2 * j * Real.log (D / 8)|) * Δ + M * Real.log 8 := by
  let avg := (∫ t in window, e t * φ t) / s
  let k := fun d => k₁ d + k₂ d
  let q := fun d => k₁ d * e₁ d + k₂ d * e₂ d
  let frozen := ((∫ t in window, ∫ d in Ioc (8 * s) D, (k₁ d / d) * (e t - e₁ d) * φ t) +
    (∫ t in window, ∫ d in Ioc (8 * s) D, (k₂ d / d) * (e t - e₂ d) * φ t)) / s
  have hk_eq (d : ℝ) : k d / d = k₁ d / d + k₂ d / d := add_div _ _ _
  have hq_eq (d : ℝ) : q d / d = (k₁ d / d) * e₁ d + (k₂ d / d) * e₂ d := by
    dsimp [q]
    ring
  have hk : IntervalIntegrable (fun d => k d / d) volume (8 * s) D := by
    simp_rw [hk_eq]
    exact hk₁.add hk₂
  have hq : IntervalIntegrable (fun d => q d / d) volume (8 * s) D := by
    simp_rw [hq_eq]
    exact he₁.add he₂
  have hfactor₁ := frozen_side hφ heφ hk₁.1 he₁.1 hnorm hs.ne'
  have hfactor₂ := frozen_side hφ heφ hk₂.1 he₂.1 hnorm hs.ne'
  have hfrozen : frozen =
      avg * LEANTILT.radialTilt k D (8 * s) - LEANTILT.radialTilt q D (8 * s) := by
    unfold frozen LEANTILT.radialTilt
    rw [add_div, hfactor₁, hfactor₂]
    simp_rw [hk_eq, hq_eq]
    rw [intervalIntegral.integral_add hk₁ hk₂, intervalIntegral.integral_add he₁ he₂]
    simp only [intervalIntegral.integral_of_le hD, avg]
    ring
  have hcoeff := LEANTILT2.frozen_log_coefficient hs hD hk hrow
  have hband := LEANTILT2.annular_cutoff_error hs hcut hq hcutBound
  have hA : 0 ≤ C * (D - 8 * s) + |2 * j * Real.log (D / 8)| :=
    (abs_nonneg _).trans hcoeff
  change |2 * j * Real.log (1 / s) * avg - LEANTILT.radialTilt q D s - frozen| ≤ _
  rw [hfrozen, show 2 * j * Real.log (1 / s) * avg - LEANTILT.radialTilt q D s -
      (avg * LEANTILT.radialTilt k D (8 * s) - LEANTILT.radialTilt q D (8 * s)) =
      (2 * j * Real.log (1 / s) - LEANTILT.radialTilt k D (8 * s)) * avg +
      (LEANTILT.radialTilt q D (8 * s) - LEANTILT.radialTilt q D s) by ring]
  apply (abs_add_le _ _).trans
  apply add_le_add _ hband
  rw [abs_mul, abs_sub_comm]
  exact mul_le_mul hcoeff havg (abs_nonneg _) hA

#print axioms folded_frozen_annular_score


/-- Split the two replacement integrals at the fitting buffer. The inner
band uses the local error ball. On the outer band only the quadratic
term uses the coarse envelope, while the linear term uses visit energy. -/
theorem buffered_radial_replacements
    {e : ℝ → ℝ} {a b D Δ δ E : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbD : b ≤ D) (hΔ : 0 ≤ Δ)
    (hinner : ∀ d ∈ Icc a b, |e d| ≤ Δ)
    (houter : ∀ d ∈ Icc b D, |e d| ≤ δ)
    (hLp : MemLp e 2 (volume.restrict (Ioc b D)))
    (hE : Real.sqrt (∫ d in b..D, (e d)^2) ≤ E)
    (hlin₁ : IntervalIntegrable (fun d => (Δ + |e d|) / d) volume a b)
    (hlin₂ : IntervalIntegrable (fun d => (Δ + |e d|) / d) volume b D)
    (hquad₁ : IntervalIntegrable (fun d => ((Δ + |e d|) / d)^2) volume a b)
    (hquad₂ : IntervalIntegrable (fun d => ((Δ + |e d|) / d)^2) volume b D) :
    (∫ d in a..D, (Δ + |e d|) / d) ≤
      2 * Δ * Real.log (b / a) + Δ * Real.log (D / b) + E / Real.sqrt b ∧
    (∫ d in a..D, ((Δ + |e d|) / d)^2) ≤
      (2 * Δ)^2 / a + (Δ + δ)^2 / b := by
  have hb := ha.trans_le hab
  have hD := hb.trans_le hbD
  obtain ⟨h₁, h₂⟩ := LEANC3.radial_replacement_budgets ha hab hΔ hinner hlin₁ hquad₁
  obtain ⟨_, h₃⟩ := LEANC3.radial_replacement_budgets hb hbD hΔ houter hlin₂ hquad₂
  have hex := (LEANC3.radial_error_l2 hb hbD hLp).trans
    (div_le_div_of_nonneg_right hE (Real.sqrt_nonneg _))
  have hinv : IntervalIntegrable (fun d : ℝ => Δ * d⁻¹) volume b D := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul (continuousOn_id.inv₀ _)
    rw [uIcc_of_le hbD]
    exact fun x hx => (hb.trans_le hx.1).ne'
  have herror : IntervalIntegrable (fun d => |e d| / d) volume b D := by
    convert hlin₂.sub hinv using 1
    ext d
    simp only [Pi.sub_apply, div_eq_mul_inv]
    ring
  have hsplit : (∫ d in b..D, (Δ + |e d|) / d) =
      Δ * Real.log (D / b) + ∫ d in b..D, |e d| / d := by
    have hdiv (d : ℝ) : Δ / d = Δ * d⁻¹ := div_eq_mul_inv _ _
    simp_rw [add_div, hdiv]
    rw [intervalIntegral.integral_add hinv herror, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hb hD]
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals hlin₁ hlin₂, hsplit]
    linarith only [h₁, hex]
  · rw [← intervalIntegral.integral_add_adjacent_intervals hquad₁ hquad₂]
    rw [← two_mul Δ] at h₂
    exact add_le_add h₂ h₃

#print axioms buffered_radial_replacements


open LEANMIX LEANG1 LEANK1B

/-- Equation (6) on the compact sampling law. The three fitted gaps
telescope before integration, including a vanishing fitted middle gap. -/
theorem signed_population_score_of_design (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {F φ ψ : ℝ → ℝ} (hF : Measurable F)
    (hφ : ∀ x, HasDerivAt φ (ψ x) x) (hψ : Continuous ψ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (hm : Measurable (fun o => weakScore (LEANTILT2.score ψ) F (reduce o)))
    {K : ℝ} (hK : ∀ o, |weakScore (LEANTILT2.score ψ) F (reduce o)| ≤ K) :
    -(∫ o, weakScore (LEANTILT2.score ψ) F (reduce o) ∂observationLaw μ id) =
      ∫ p in orderedTriangle 0 1, (Real.toNNReal (J p) : ℝ) *
        ((F p.1 - p.1) * LEANTILT2.score ψ 0 (F p.1) +
          ((F p.2 - p.2) - (F p.1 - p.1)) * LEANTILT2.score ψ (F p.1) (F p.2) -
          (F p.2 - p.2) * LEANTILT2.score ψ (F p.2) 1) := by
  let D := LEANTILT2.score ψ
  let Q (i : Fin 3) (v : Schedule 1) :=
    cellMass id (occupied v i) * weakScore D F (reduce (v,i))
  have hbound (i : Fin 3) (v : Schedule 1) : ‖Q i v‖ ≤ K := by
    have hmass0 := cellMass_nonneg validCDF_id v i
    have hmass1 : cellMass id (occupied v i) ≤ 1 := by
      have ht := v.property.2 0
      have hv := v.property.2 1
      rw [show cellMass id (occupied v i) = markedGap i (visitPair v) from markedGap_cell v i]
      fin_cases i <;> simp [markedGap, visitPair] <;> linarith [ht.1, ht.2, hv.1, hv.2]
    change |Q i v| ≤ K
    dsimp only [Q]
    rw [abs_mul, abs_of_nonneg hmass0]
    exact (mul_le_mul_of_nonneg_right hmass1 (abs_nonneg _)).trans (by simpa using hK (v,i))
  have hi (i : Fin 3) : Integrable (Q i) μ := by
    have hQ : Measurable (Q i) :=
      ((measurable_cellMass measurable_id).comp (measurable_occupied i)).mul
        (hm.comp (measurable_id.prodMk measurable_const))
    exact ⟨hQ.aestronglyMeasurable, hasFiniteIntegral_of_bounded (Filter.Eventually.of_forall (hbound i))⟩
  let G (p : ℝ × ℝ) :=
    (F p.1 - p.1) * D 0 (F p.1) + ((F p.2 - p.2) - (F p.1 - p.1)) * D (F p.1) (F p.2) -
      (F p.2 - p.2) * D (F p.2) 1
  have hD : Measurable (fun p : ℝ × ℝ => D p.1 p.2) := by
    simp only [D, LEANTILT2.score]
    exact (show Measurable (fun p : (ℝ × ℝ) × ℝ =>
      ψ ((1 - p.2) * p.1.1 + p.2 * p.1.2)) by fun_prop).stronglyMeasurable.integral_prod_right'.measurable
  have hG : Measurable G := by
    have hFt := hF.comp (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
    have hFv := hF.comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
    have ht := hFt.sub measurable_fst
    have hv := hFv.sub measurable_snd
    exact ((ht.mul (hD.comp (measurable_const.prodMk hFt))).add
      ((hv.sub ht).mul (hD.comp (hFt.prodMk hFv)))).sub
      (hv.mul (hD.comp (hFv.prodMk measurable_const)))
  have heq (v : Schedule 1) : -(∑ i, Q i v) = G (visitPair v) := by
    rw [Fin.sum_univ_three]
    have hmid : occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) :=
      occupied_middle v 0
    have hlast : occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) := occupied_last v
    simpa only [Q, reduce, occupied_zero, hmid, hlast, cellMass, weakScore, G, visitPair, id_eq,
      D, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] using
      LEANTILT2.signed_three_cell_score hφ hψ h0 h1 (v.val 0) (v.val 1) (F (v.val 0)) (F (v.val 1))
  rw [LEANH2.integral_observation μ hm hK]
  change -(∑ i, ∫ v, Q i v ∂μ) = _
  rw [← integral_finset_sum (s := Finset.univ) (f := Q) (fun i _ => hi i), ← integral_neg]
  simp_rw [heq]
  rw [← integral_map visitPair_embedding.measurable.aemeasurable hG.aestronglyMeasurable, hμ,
    originalDesign]
  exact integral_withDensity_eq_integral_smul hJ.real_toNNReal G

#print axioms signed_population_score_of_design


private theorem radial_inv_sq_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ d in a..b, (d ^ 2)⁻¹) ≤ a⁻¹ := by
  have hz : (0 : ℝ) ∉ [[a, b]] := by
    rw [uIcc_of_le hab]
    exact fun h => (not_le_of_gt ha) h.1
  have hp (d : ℝ) : (d ^ 2)⁻¹ = d ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -(2 : ℤ) by decide, zpow_neg, zpow_ofNat]
  simp_rw [hp]
  rw [integral_zpow (Or.inr ⟨by decide, hz⟩)]
  norm_num [zpow_neg]
  linarith [inv_nonneg.mpr (ha.le.trans hab)]

/-- Freezing the true kernel at the local center costs the local fit
radius and the outer band's L² error, after accounting for the scale
factor multiplying the inverse-square singularity. -/
theorem buffered_kernel_freeze_budget
    {e : ℝ → ℝ} {s b D Δ E : ℝ}
    (hs : 0 < s) (hsb : 8 * s ≤ b) (hbD : b ≤ D) (hΔ : 0 ≤ Δ) (hE : 0 ≤ E)
    (hscale : s ≤ b * Real.sqrt b)
    (hinner : ∀ d ∈ Icc (8 * s) b, |e d| ≤ Δ)
    (hLp : MemLp e 2 (volume.restrict (Ioc b D)))
    (hNorm : Real.sqrt (∫ d in b..D, (e d)^2) ≤ E)
    (hi₁ : IntervalIntegrable (fun d => (Δ + |e d|) * (d^2)⁻¹) volume (8 * s) b)
    (hi₂ : IntervalIntegrable (fun d => (Δ + |e d|) * (d^2)⁻¹) volume b D)
    (hlin : IntervalIntegrable (fun d => |e d| / d) volume b D) :
    s * (∫ d in (8 * s)..D, (Δ + |e d|) * (d^2)⁻¹) ≤ (5 / 4 : ℝ) * Δ + E := by
  have h8 : 0 < 8 * s := by positivity
  have hb := h8.trans_le hsb
  have hsp : s ≤ b := by linarith
  have hInv {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      IntervalIntegrable (fun d : ℝ => (d^2)⁻¹) volume x y := by
    apply ContinuousOn.intervalIntegrable
    apply (continuousOn_id.pow 2).inv₀
    rw [uIcc_of_le hxy]
    exact fun d hd => pow_ne_zero _ (hx.trans_le hd.1).ne'
  have hin : (∫ d in (8 * s)..b, (Δ + |e d|) * (d^2)⁻¹) ≤ 2 * Δ * (8 * s)⁻¹ := by
    calc
      _ ≤ ∫ d in (8*s)..b, (2*Δ) * (d^2)⁻¹ := by
        apply intervalIntegral.integral_mono_on hsb hi₁ ((hInv h8 hsb).const_mul _)
        intro d hd
        exact mul_le_mul_of_nonneg_right (by linarith [hinner d hd]) (by positivity)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (radial_inv_sq_bound h8 hsb) (by positivity)
  have hout : (∫ d in b..D, (Δ + |e d|) * (d^2)⁻¹) ≤ Δ * b⁻¹ + (E / Real.sqrt b) / b := by
    calc
      _ ≤ ∫ d in b..D, Δ * (d^2)⁻¹ + (|e d| / d) / b := by
        refine intervalIntegral.integral_mono_on hbD hi₂
          (((hInv hb hbD).const_mul Δ).add (hlin.div_const b)) ?_
        intro d hd
        have hd₀ := hb.trans_le hd.1
        rw [add_mul]
        apply add_le_add_left
        have hdiv : |e d| * (d^2)⁻¹ = (|e d| / d) / d := by
          rw [div_div, pow_two, div_eq_mul_inv]
        rw [hdiv]
        exact div_le_div_of_nonneg_left (div_nonneg (abs_nonneg _) hd₀.le) hb hd.1
      _ ≤ _ := by
        rw [intervalIntegral.integral_add ((hInv hb hbD).const_mul Δ) (hlin.div_const b),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
        exact add_le_add (mul_le_mul_of_nonneg_left (radial_inv_sq_bound hb hbD) hΔ)
          (div_le_div_of_nonneg_right
            ((LEANC3.radial_error_l2 hb hbD hLp).trans
              (div_le_div_of_nonneg_right hNorm (Real.sqrt_nonneg _))) hb.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, mul_add]
  have hin' : s * (2 * Δ * (8 * s)⁻¹) = Δ / 4 := by field_simp; ring
  have hQr : s * (Δ * b⁻¹) ≤ Δ := by
    rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ hb]
    exact mul_le_mul_of_nonneg_right hsp hΔ |>.trans_eq (mul_comm _ _)
  have hEr : s * ((E / Real.sqrt b) / b) ≤ E := by
    rw [div_div, mul_comm (Real.sqrt b) b, ← mul_div_assoc,
      div_le_iff₀ (mul_pos hb (Real.sqrt_pos.2 hb))]
    exact mul_le_mul_of_nonneg_right hscale hE |>.trans_eq (mul_comm _ _)
  linarith only [mul_le_mul_of_nonneg_left hin hs.le, mul_le_mul_of_nonneg_left hout hs.le,
    hin', hQr, hEr, mul_add s (Δ * b⁻¹) ((E / Real.sqrt b) / b)]

#print axioms buffered_kernel_freeze_budget

end GW.LEANANN
