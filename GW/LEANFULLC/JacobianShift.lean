import GW.LEANFULLC.RowCriterion

/-! A bounded Hölder Jacobian preserves integrated shift control. -/

open Function MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

private abbrev unitInterval := Icc (0 : ℝ) 1
private abbrev square := unitInterval ×ˢ unitInterval

set_option maxHeartbeats 1200000 in
/-- Multiplying a bounded pair density by the two clock derivatives adds
one Hölder increment, because only the first coordinate is shifted. -/
theorem integrated_shift_with_jacobian {R J : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hR : Measurable R) (hJ : Measurable J)
    (heq : EqOn J (fun p => R p * (w p.1 * w p.2)) square)
    {B M A : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hRcap : ∀ p ∈ square, |R p| ≤ B) (hwcap : ∀ x ∈ unitInterval, |w x| ≤ M)
    {C α γ : ℝ≥0} (hwreg : HolderOnWith C α w unitInterval) (hγα : γ ≤ α)
    (hshift : ∀ t : ℝ, 0 < t → t < 1 → (∫ x in Icc (0 : ℝ) (1-t), ∫ v in unitInterval,
      |R (x+t,v) - R (x,v)|) ≤ A * t ^ (γ : ℝ)) :
    ∀ t : ℝ, 0 < t → t < 1 → (∫ x in Icc (0 : ℝ) (1-t), ∫ v in unitInterval,
      |J (x+t,v) - J (x,v)|) ≤ (M^2 * A + B * M * (C : ℝ)) * t ^ (γ : ℝ) := by
  intro t ht ht'
  let s := Icc (0 : ℝ) (1-t)
  let T := s ×ˢ unitInterval
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let shift (p : ℝ × ℝ) := (p.1+t,p.2)
  let q (D : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := |D (shift p) - D p|
  let K := B * M * (C : ℝ) * t ^ (γ : ℝ)
  have hT : MeasurableSet T := measurableSet_Icc.prod measurableSet_Icc
  have hvol : μ T = ENNReal.ofReal (1-t) := by
    change (volume.prod volume) (Icc (0 : ℝ) (1-t) ×ˢ unitInterval) = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    simp
  have hfin : μ T < ⊤ := by rw [hvol]; exact ENNReal.ofReal_lt_top
  have hpoints (p : ℝ × ℝ) (hp : p ∈ T) : p ∈ square ∧ shift p ∈ square := by
    have hx : p.1 ∈ Icc 0 (1-t) := hp.1
    have hx' : p.1+t ∈ unitInterval := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨⟨⟨hx.1, by linarith [hx.2]⟩, hp.2⟩, ⟨hx', hp.2⟩⟩
  have hm (D : ℝ × ℝ → ℝ) (hD : Measurable D) : Measurable (q D) :=
    continuous_abs.measurable.comp
      ((hD.comp ((measurable_fst.add_const t).prodMk measurable_snd)).sub hD)
  have hint (D : ℝ × ℝ → ℝ) (hD : Measurable D) (U : ℝ)
      (hU : ∀ p ∈ square, |D p| ≤ U) : IntegrableOn (q D) T μ := by
    have hi : IntegrableOn (fun _ : ℝ × ℝ => 2*U) T μ := integrableOn_const.2 (Or.inr hfin)
    refine hi.mono' (hm D hD).aestronglyMeasurable ((ae_restrict_mem hT).mono ?_)
    intro p hp
    rw [Real.norm_eq_abs]
    change abs (abs (D (shift p) - D p)) ≤ 2 * U
    rw [abs_abs]
    exact (abs_sub _ _).trans (by linarith [hU _ (hpoints p hp).1, hU _ (hpoints p hp).2])
  have hcapJ (p : ℝ × ℝ) (hp : p ∈ square) : |J p| ≤ B * (M*M) := by
    rw [heq hp, abs_mul, abs_mul]
    exact mul_le_mul (hRcap p hp) (mul_le_mul (hwcap _ hp.1) (hwcap _ hp.2) (abs_nonneg _) hM)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB
  have hiR := hint R hR B hRcap
  have hiJ := hint J hJ (B * (M*M)) hcapJ
  have hKi : IntegrableOn (fun _ : ℝ × ℝ => K) T μ := integrableOn_const.2 (Or.inr hfin)
  have htα := Real.rpow_le_rpow_of_exponent_ge' ht.le ht'.le γ.coe_nonneg (NNReal.coe_le_coe.mpr hγα)
  have hbnd (p : ℝ × ℝ) (hp : p ∈ T) : q J p ≤ M^2 * q R p + K := by
    obtain ⟨hp₁, hp₂⟩ := hpoints p hp
    have hd := hwreg.dist_le hp₂.1 hp₁.1
    change dist (w (p.1+t)) (w p.1) ≤ (C : ℝ) * dist (p.1+t) p.1 ^ (α : ℝ) at hd
    rw [Real.dist_eq, show dist (p.1+t) p.1 = t by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht]] at hd
    have hdiff := hd.trans (mul_le_mul_of_nonneg_left htα C.coe_nonneg)
    change |J (shift p) - J p| ≤ M^2 * |R (shift p) - R p| + K
    rw [heq hp₁, heq hp₂]
    change |R (shift p) * (w (p.1+t) * w p.2) - R p * (w p.1 * w p.2)| ≤ _
    rw [show R (shift p) * (w (p.1+t) * w p.2) - R p * (w p.1 * w p.2) =
      (R (shift p) - R p) * (w (p.1+t) * w p.2) + R p * ((w (p.1+t) - w p.1) * w p.2)
      by ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ |R (shift p) - R p| * (M*M) + B * (((C : ℝ) * t ^ (γ : ℝ)) * M) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (mul_le_mul (hwcap _ hp₂.1) (hwcap _ hp₁.2) (abs_nonneg _) hM) (abs_nonneg _))
          (mul_le_mul (hRcap p hp₁) (mul_le_mul hdiff (hwcap _ hp₁.2) (abs_nonneg _) (by positivity))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB)
      _ = _ := by dsimp only [K]; ring
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcap : (∫ _ in T, K ∂μ) ≤ K := by
    rw [setIntegral_const, smul_eq_mul]
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr ht'.le)]
    exact mul_le_of_le_one_left hK (by linarith)
  have hscale : IntegrableOn (fun p => M^2 * q R p) T μ := hiR.const_mul (M^2)
  have henv : IntegrableOn (fun p => M^2 * q R p + K) T μ := hscale.add hKi
  have hmono : (∫ p in T, q J p ∂μ) ≤ ∫ p in T, M^2 * q R p + K ∂μ :=
    setIntegral_mono_on hiJ henv hT hbnd
  have hprodR : (∫ p in T, q R p ∂μ) = ∫ x in s, ∫ v in unitInterval, q R (x,v) :=
    setIntegral_prod (q R) hiR
  have hprodJ : (∫ p in T, q J p ∂μ) = ∫ x in s, ∫ v in unitInterval, q J (x,v) :=
    setIntegral_prod (q J) hiJ
  have hscaleR : (∫ p in T, M^2 * q R p ∂μ) = M^2 * (∫ p in T, q R p ∂μ) :=
    integral_const_mul (M^2) (q R)
  have hsplit : (∫ p in T, M^2 * q R p + K ∂μ) =
      (∫ p in T, M^2 * q R p ∂μ) + ∫ _ in T, K ∂μ := integral_add hscale hKi
  have hRbound : (∫ p in T, q R p ∂μ) ≤ A * t ^ (γ : ℝ) :=
    hprodR.trans_le (hshift t ht ht')
  calc
    _ = ∫ p in T, q J p ∂μ := hprodJ.symm
    _ ≤ ∫ p in T, M^2 * q R p + K ∂μ := hmono
    _ = M^2 * (∫ p in T, q R p ∂μ) + ∫ _ in T, K ∂μ :=
      hsplit.trans (congrArg (fun z => z + ∫ _ in T, K ∂μ) hscaleR)
    _ ≤ M^2 * (A * t ^ (γ : ℝ)) + K :=
      add_le_add (mul_le_mul_of_nonneg_left hRbound (sq_nonneg _)) hcap
    _ = _ := by dsimp only [K]; ring

#print axioms integrated_shift_with_jacobian

end GW.LEANFULLC
