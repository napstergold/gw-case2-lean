import GW.LEANANN3.Scales

/-! Uniform finite-scale inputs for the annular score and its Hölder
remainder at the paper's buffer `c₀ / log n`. -/

open Filter
open scoped Topology

namespace GW.LEANFULLC

/-- The inverse square root of the buffer grows more slowly than the
logarithm used in the chart remainder. -/
theorem eventual_inverse_sqrt_annular_buffer {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℝ in atTop, 1 / Real.sqrt (c / Real.log n) ≤ Real.log n := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (1/c))] with n hn
  let L := Real.log n
  have hL : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hn)
  have hcL : 1 ≤ c*L := by
    have h := (div_le_iff₀ hc).mp ((le_max_right 1 (1/c)).trans hn)
    nlinarith only [h]
  have hbuf : 1/L^2 ≤ c/L := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hL) hL).2
    nlinarith only [mul_le_mul_of_nonneg_right hcL hL.le]
  have h := Real.sqrt_le_sqrt hbuf
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_sq hL.le] at h
  calc
    _ ≤ 1/(1/L) := one_div_le_one_div_of_le (div_pos one_pos hL) h
    _ = _ := one_div_one_div _

/-- Identify the power cutoff with the starting point in the log-radius
form of the signed estimate. -/
theorem power_cutoff_eq_log_radius {n θ : ℝ} (hn : 0 < n) :
    n ^ (-θ) = Real.exp (-(θ * Real.log n)) := by
  rw [Real.rpow_def_of_pos hn]
  congr 1
  ring

/-- The upper scale can use the positive exponent chosen for (R6).
The parts of the smooth scale argument that do not depend on the
cutoff are used directly. -/
theorem holder_manuscript_uniform_inputs {c D θ : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hθ : 0 < θ) (hθmax : θ < 1/5) :
    ∀ᶠ n : ℝ in atTop,
      let L := Real.log n
      let b := c/L
      let δ := n ^ (-1/5 : ℝ)
      let S := n ^ (-θ)
      0 < n ∧ 1 ≤ L ∧ b ≤ D ∧ 0 ≤ δ ∧ δ ≤ b/16 ∧
      8*S ≤ b ∧ 2*δ*L^6 ≤ S ∧ 1/Real.sqrt b ≤ L ∧
      ∀ Δ s : ℝ, LEANANCH.fitScale n ≤ Δ → Δ*L^6 ≤ s → s ≤ S →
        0 < s ∧ 8*s ≤ b ∧ Δ ≤ s/2 ∧ s ≤ b*Real.sqrt b ∧
          1 ≤ L^6*Real.sqrt b ∧ 16*δ^2/b ≤ Δ := by
  have hsep := LeanHalv.power_log_vanishes (neg_neg_of_pos hθ) 1
  have hwide := LeanHalv.power_log_vanishes (neg_neg_of_pos hθ) (3/2)
  have hstart := LeanHalv.power_log_vanishes (sub_neg.mpr hθmax) 6
  filter_upwards [LEANANN3.manuscript_scales_eventually hc,
    eventual_inverse_sqrt_annular_buffer hc,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (c/D)),
    (tendsto_order.1 hsep).2 _ (show 0 < c/8 by positivity),
    (tendsto_order.1 hwide).2 _ (show 0 < c*Real.sqrt c by positivity),
    (tendsto_order.1 hstart).2 _ (show (0:ℝ) < 1/2 by norm_num)] with n h₀ hinv hlarge hsep hwide hstart
  dsimp only at h₀ ⊢
  let L := Real.log n
  let b := c/L
  let δ := n ^ (-1/5 : ℝ)
  let S := n ^ (-θ)
  obtain ⟨hn,hL,_,_,hδ,_,hroot,houter⟩ := h₀
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hlarge
  have hL₀ : 0 < L := by linarith
  have hbuf : b ≤ D := by
    apply (div_le_iff₀ hL₀).2
    change c ≤ D * Real.log n
    simpa only [mul_comm (Real.log n) D] using
      (div_le_iff₀ hD).1 ((le_max_right 2 (c/D)).trans hlarge)
  have hδ₀ : 0 ≤ δ := Real.rpow_nonneg hn.le _
  have hsep' : 8*S ≤ b := by
    change S * L ^ (1 : ℝ) < c/8 at hsep
    rw [Real.rpow_one] at hsep
    exact (le_div_iff₀ hL₀).2 (by linarith)
  have hpow : L ^ (3/2 : ℝ) = L * Real.sqrt L := by
    rw [show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add hL₀,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hwide' : S ≤ b*Real.sqrt b := by
    change S * L ^ (3/2 : ℝ) < c*Real.sqrt c at hwide
    rw [hpow] at hwide
    rw [show b = c/L from rfl, Real.sqrt_div hc.le, div_mul_div_comm]
    exact (le_div_iff₀ (mul_pos hL₀ (Real.sqrt_pos.2 hL₀))).2 hwide.le
  have hstart' : 2*δ*L^6 ≤ S := by
    change n ^ (θ-1/5) * L ^ (6 : ℝ) < 1/2 at hstart
    have hpow6 : L ^ (6 : ℝ) = L ^ (6 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast L 6
    rw [hpow6] at hstart
    have heq : S * n ^ (θ-1/5) = δ := by
      dsimp only [S,δ]
      rw [← Real.rpow_add hn, show -θ + (θ-1/5) = (-1/5 : ℝ) by ring]
    have hS : 0 ≤ S := Real.rpow_nonneg hn.le _
    have h := mul_le_mul_of_nonneg_left hstart.le hS
    rw [← mul_assoc, heq] at h
    linarith
  have hδbound : δ ≤ b/16 := by
    change 32*δ ≤ b at hδ
    linarith
  refine ⟨hn,hL,hbuf,hδ₀,hδbound,hsep',hstart',hinv,?_⟩
  intro Δ s hΔ hs hS
  have hΔ₀ := (Real.rpow_pos_of_pos hn (-1/3 : ℝ)).trans_le hΔ
  have hpos : 0 < s := (show 0 < Δ*L^6 by positivity).trans_le hs
  have hL₆ : (2:ℝ) ≤ L^6 := hL₂.trans (by
    simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 6))
  have hsmall := (mul_le_mul_of_nonneg_left hL₆ hΔ₀.le).trans hs
  exact ⟨hpos,(mul_le_mul_of_nonneg_left hS (by norm_num)).trans hsep',
    by linarith, hS.trans hwide',hroot,houter.trans hΔ⟩

#print axioms eventual_inverse_sqrt_annular_buffer
#print axioms power_cutoff_eq_log_radius
#print axioms holder_manuscript_uniform_inputs

end GW.LEANFULLC
