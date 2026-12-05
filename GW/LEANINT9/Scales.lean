import GW.LEANINT9.Sampling

/-! The radius used by the signed population correction lies in the
range reached by the manuscript's anchored annular propagation. -/

open Filter
open scoped Topology

namespace GW.LEANINT9

open LEANANCH LEANUNIF LEANJ4A

/-- Uniform geometry for the Volterra handoff after the halving step.
The local error bound is enlarged to at least the preliminary fit scale. -/
theorem eventual_volterra_scales {A D : ℝ} (hA : 1 ≤ A) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log n
      let Δ := A*fitScale n
      let d := LEANI1.scale n * clock n^24
      let b := 1/L
      1 < n ∧ 1 ≤ L ∧ 0 < LEANI1.scale n ∧ 0 < Δ ∧
      fitScale n ≤ Δ ∧ Δ ≤ coarseRadius n ∧
      Δ/L ≤ d ∧ d ≤ Δ*L^6 ∧ Δ*L^6 ≤ anchorScale n ∧
      8*anchorScale n ≤ b ∧ b ≤ D ∧ -Real.log (Δ*L^6) ≤ L := by
  let on : ℕ → ℝ := Nat.cast
  have hnat : Tendsto on atTop atTop := tendsto_natCast_atTop_atTop
  have hratio (a : ℝ) (ha : a < 0) (p : ℝ) :
      ∀ᶠ n : ℕ in atTop, A*((n:ℝ)^a * (Real.log n)^p) ≤ 1 := by
    have h := ((LeanHalv.power_log_vanishes ha p).comp hnat).const_mul A
    rw [mul_zero] at h
    exact h.eventually_le_const (by norm_num : (0:ℝ) < 1)
  have hgeo := hnat.eventually (LEANANN3.manuscript_annular_uniform_inputs (c := 1) (by norm_num) hD)
  have hclock : Tendsto clock atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).comp (Real.tendsto_log_atTop.comp hnat)
  have hc := hclock.eventually_ge_atTop (max 1 A)
  filter_upwards [hgeo, hc, eventually_gt_atTop (1:ℕ),
    hratio (-2/15) (by norm_num) 0, hratio (-399/1200) (by norm_num) 6] with n hg ht hn hco hsep
  dsimp only [on] at hg
  obtain ⟨hn₀,hL,hbD,_,_,hinputs⟩ := hg
  let L := Real.log n
  let Δ := A*fitScale n
  let t := clock n
  let r := LEANI1.scale n
  have ht₁ : 1 ≤ t := (le_max_left _ _).trans ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have hAt : A ≤ t := (le_max_right _ _).trans ht
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hr : 0 < r := by
    dsimp [r, LEANI1.scale]
    exact inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hn₀ hL₀) _)
  have hf : 0 < fitScale n := Real.rpow_pos_of_pos hn₀ _
  have hΔ : 0 < Δ := mul_pos (zero_lt_one.trans_le hA) hf
  have hfΔ : fitScale n ≤ Δ := le_mul_of_one_le_left hf.le hA
  have hcoarse : Δ ≤ coarseRadius n := by
    have h := mul_le_mul_of_nonneg_right hco (Real.rpow_nonneg hn₀.le (-1/5:ℝ))
    simp only [Real.rpow_zero, mul_one] at h
    rw [mul_assoc, ← Real.rpow_add hn₀] at h
    norm_num at h
    simpa only [Δ, fitScale, coarseRadius, neg_div] using h
  have hshort : Δ*L^6 ≤ anchorScale n := by
    have h := mul_le_mul_of_nonneg_right hsep (Real.rpow_nonneg hn₀.le (-1/1200:ℝ))
    rw [one_mul] at h
    calc
      Δ*L^6 = (A*((n:ℝ)^(-399/1200:ℝ)*(Real.log n)^(6:ℝ)))*(n:ℝ)^(-1/1200:ℝ) := by
        rw [show (Real.log n)^(6:ℝ) = (Real.log n)^(6:ℕ) by exact Real.rpow_natCast _ 6]
        simp only [Δ, L, fitScale, ← neg_div]
        rw [show (n:ℝ)^(-1/3:ℝ) = (n:ℝ)^(-399/1200:ℝ)*(n:ℝ)^(-1/1200:ℝ) by
          rw [← Real.rpow_add hn₀]; norm_num]
        ring
      _ ≤ anchorScale n := by simpa only [anchorScale, neg_div] using h
  obtain ⟨_,h8,_,_,_,_⟩ := hinputs Δ (anchorScale n) hfΔ hshort le_rfl
  obtain ⟨htL,_,hΔeq,_⟩ := fitting_radii_on_clock hn (0:ℝ) A
  have hΔeq' : Δ = A*(r*t^4) := by
    simpa only [Δ, fittingFloor, fitScale, neg_div] using hΔeq
  have htL' : t^12 = L := htL
  have hlower : Δ/L ≤ r*t^24 := by
    rw [hΔeq', ← htL', div_le_iff₀ (pow_pos ht₀ _)]
    calc
      A*(r*t^4) ≤ t*(r*t^4) := mul_le_mul_of_nonneg_right hAt (by positivity)
      _ = r*t^5 := by ring
      _ ≤ r*t^(24+12) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht₁ (by decide)) hr.le
      _ = r*t^24*t^12 := by ring
  have hupper : r*t^24 ≤ Δ*L^6 := by
    rw [hΔeq', ← htL']
    calc
      r*t^24 ≤ r*t^(4+12*6) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht₁ (by decide)) hr.le
      _ = (r*t^4)*(t^12)^6 := by ring
      _ ≤ A*(r*t^4)*(t^12)^6 := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hA) (by positivity)
  have hlog : Real.log (fitScale n) ≤ Real.log (Δ*L^6) := Real.log_le_log hf
    (hfΔ.trans (le_mul_of_one_le_right hΔ.le (one_le_pow₀ hL)))
  rw [fitScale, Real.log_rpow hn₀] at hlog
  have hlogbound : -Real.log (Δ*L^6) ≤ Real.log n := by
    change -(Real.log (Δ*L^6)) ≤ Real.log (n:ℝ)
    linarith only [hlog,hL]
  exact ⟨hn,hL,hr,hΔ,hfΔ,hcoarse,hlower,hupper,hshort,h8,hbD,hlogbound⟩

/-- The error in the normalized Volterra estimate tends to zero even
after retaining the logarithmic cost of extending below the annular range. -/
theorem normalized_volterra_rate (A B C : ℝ) :
    Tendsto (fun n : ℕ =>
      C*(B*(Real.log n)^(-1/2:ℝ) + A*(Real.log n)^(-2/3:ℝ)*(1+Real.log (Real.log n))))
      atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp hlog
  have h₂ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).comp hlog
  have h₃ := (LeanHalv.power_log_vanishes (by norm_num : (-2/3:ℝ) < 0) 1).comp hlog
  simp only [Real.rpow_one, ← neg_div] at h₁ h₂ h₃
  convert (((h₁.const_mul B).add ((h₂.add h₃).const_mul A)).const_mul C) using 1
  · ext n
    dsimp only [Function.comp_apply]
    ring
  · simp

#print axioms eventual_volterra_scales
#print axioms normalized_volterra_rate

end GW.LEANINT9
