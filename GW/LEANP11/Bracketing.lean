import GW.LEANEMP.Peeling
import GW.LEANHALV.Comparison
import GW.LEANHALV.Scales
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Strict window boundaries in the GW manuscript (`prop:boundary`).
The inputs are measurable, data-only envelopes for the three prefix errors
and the terminal directional penalty. Their statistical construction is separate. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace GW.LEANP11

private theorem markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hX₀ : ∀ ω, 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    μ {ω | t ≤ X ω} ≤ ENNReal.ofReal ((∫ ω, X ω ∂μ) / t) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (div_nonneg (integral_nonneg hX₀) ht.le)]
  exact (le_div_iff₀ ht).2 (by
    rw [mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hX₀) hX t)

/-- Summation of the block probabilities. Here `a = R/2`, and `H j` majorizes
the oracle noise, exterior error and *unweighted* short count on the entire
parent prefix of length at most `2 * a * 2^j`. -/
theorem dyadic_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a κ C δ : ℝ} (ha : 1 ≤ a) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (H : ℕ → Ω → ℝ)
    (hH : ∀ j, Integrable (H j) μ) (hH₀ : ∀ j ω, 0 ≤ H j ω)
    (hmean : ∀ j : ℕ, let u := a * 2^j
      (∫ ω, H j ω ∂μ) ≤ C * Real.sqrt u + δ * (u + Real.sqrt u)) :
    μ (⋃ j : ℕ, {ω | κ * (a * 2^j)^2 ≤ H j ω}) ≤
      ENNReal.ofReal (2 * (C / (κ * a * Real.sqrt a) + 2 * δ / (κ * a))) := by
  let A := C / (κ * a * Real.sqrt a) + 2 * δ / (κ * a)
  have ha₀ : 0 < a := by linarith
  have hsa := Real.sqrt_pos.2 ha₀
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ ∑' j : ℕ, μ {ω | κ * (a * 2^j)^2 ≤ H j ω} := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (A * (1/2)^j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      let u := a * (2:ℝ)^j
      have hu : a ≤ u := le_mul_of_one_le_right ha₀.le (one_le_pow₀ (by norm_num))
      have hu₀ := ha₀.trans_le hu
      have hsu : Real.sqrt a ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
      have hsu₀ := Real.sqrt_pos.2 hu₀
      have hsquare := Real.sq_sqrt hu₀.le
      have hsone : 1 ≤ Real.sqrt u := by simpa using Real.sqrt_le_sqrt (ha.trans hu)
      have hsle : Real.sqrt u ≤ u := by
        have h := mul_nonneg (sub_nonneg.mpr hsone) hsu₀.le
        nlinarith only [hsquare, h]
      have horacle : C * Real.sqrt u ≤ (C / Real.sqrt a) * u := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hsa).2
        calc
          C * Real.sqrt u * Real.sqrt a ≤ C * Real.sqrt u * Real.sqrt u :=
            mul_le_mul_of_nonneg_left hsu (mul_nonneg hC hsu₀.le)
          _ = C * u := by rw [mul_assoc, ← sq, hsquare]
      have herror : δ * (u + Real.sqrt u) ≤ 2 * δ * u := by
        nlinarith only [mul_le_mul_of_nonneg_left hsle hδ]
      have hscale : A * (1/2)^j * (κ * u^2) = (C / Real.sqrt a + 2 * δ) * u := by
        dsimp [A, u]
        rw [div_pow, one_pow]
        field_simp
        ring
      refine (markov (hH j) (hH₀ j) (show 0 < κ * u^2 by positivity)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ (show 0 < κ * u^2 by positivity), hscale]
      have hm : (∫ ω, H j ω ∂μ) ≤ C * Real.sqrt u + δ * (u + Real.sqrt u) :=
        hmean j
      rw [add_mul]
      exact hm.trans (add_le_add horacle herror)
    _ = ENNReal.ofReal (2 * A) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)]
      · congr 1
        ring
      · exact fun j => mul_nonneg hA (by positivity)
      · exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
          (by norm_num)).mul_left A

private theorem dyadic_cover {a p : ℝ} (ha : 0 < a) (hp : a ≤ p) :
    ∃ j : ℕ, a * 2^j ≤ p ∧ p ≤ 2 * (a * 2^j) := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨0, by simp, by simp; linarith⟩
  obtain ⟨j, h₁, h₂⟩ := GW.LEANEMP.exists_dyadic_shell ha hp
  exact ⟨j, h₁.le, h₂⟩

/-- Equation (16) from the annular estimate (11) and the two fitting balls.
The local radius is `BLoc * r * L^(1/3)` and the global ball is
`B₁ * r * L^(1/2)`, using `h/r = L^(1/3)`. -/
theorem tilt_bound {L r A Δ loss BLoc B₁ C : ℝ} (hL : 1 ≤ L) (hr : 0 < r)
    (hC : 0 ≤ C) (hΔ : Δ ≤ BLoc * r * L ^ (1/3 : ℝ))
    (hloss : loss ≤ B₁ * r * L ^ (1/2 : ℝ))
    (hann : |A| ≤ C * (Δ + loss) + C * Δ * Real.log L) :
    |A / (r * L)| ≤ C * (B₁ * L ^ (-1/2 : ℝ) +
      BLoc * L ^ (-2/3 : ℝ) * (1 + Real.log L)) := by
  have hL₀ : 0 < L := by linarith
  have hd : 0 < r * L := mul_pos hr hL₀
  have hlog := Real.log_nonneg hL
  have hpow (q : ℝ) : L ^ q / L = L ^ (q - 1) := by
    conv_lhs =>
      arg 2
      rw [← Real.rpow_one L]
    rw [← Real.rpow_sub hL₀]
  have hhalf : L ^ (1/2 : ℝ) / L = L ^ (-1/2 : ℝ) := by
    rw [hpow]
    norm_num
  have hthird : L ^ (1/3 : ℝ) / L = L ^ (-2/3 : ℝ) := by
    rw [hpow]
    norm_num
  rw [abs_div, abs_of_pos hd]
  calc
    _ ≤ (C * (BLoc * r * L ^ (1/3 : ℝ) + B₁ * r * L ^ (1/2 : ℝ)) +
        C * (BLoc * r * L ^ (1/3 : ℝ)) * Real.log L) / (r * L) := by
      apply div_le_div_of_nonneg_right _ hd.le
      exact hann.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hΔ hloss) hC)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hC) hlog))
    _ = C * (B₁ * (L ^ (1/2 : ℝ) / L) +
        BLoc * (L ^ (1/3 : ℝ) / L) * (1 + Real.log L)) := by
      field_simp
      ring
    _ = _ := by rw [hhalf, hthird]

/-- The right side of (16), divided by `L^(-1/2)`, tends to the
global-ball coefficient `C * B₁`. -/
theorem tilt_normalized_limit (B₁ BLoc C : ℝ) :
    Tendsto (fun n : ℝ => C * (B₁ * Real.log n ^ (-1/2 : ℝ) +
      BLoc * Real.log n ^ (-2/3 : ℝ) * (1 + Real.log (Real.log n))) /
        Real.log n ^ (-1/2 : ℝ)) atTop (𝓝 (C * B₁)) := by
  have hlog := GW.LeanHalv.loglog_ratio (by norm_num : (0 : ℝ) < 1/6)
  have h := (tendsto_const_nhds (x := C)).mul
    ((tendsto_const_nhds (x := B₁)).add ((tendsto_const_nhds (x := BLoc)).mul hlog))
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with n hn
  let L := Real.log n
  change C * (B₁ + BLoc * ((1 + Real.log L) / L ^ (1/6 : ℝ))) = _
  have hpow : L ^ (-2/3 : ℝ) = L ^ (-1/2 : ℝ) / L ^ (1/6 : ℝ) := by
    rw [← Real.rpow_sub hn]
    congr 1
    norm_num
  rw [hpow]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hn (1/6 : ℝ)),
    ne_of_gt (Real.rpow_pos_of_pos hn (-1/2 : ℝ))]
  ring

/-- At fixed dyadic starting radius the normalized tilt eventually fits
in any positive linear drift budget. -/
theorem tilt_budget_vanishes (B₁ BLoc C : ℝ) :
    Tendsto (fun n : ℝ => C * (B₁ * Real.log n ^ (-1/2 : ℝ) +
      BLoc * Real.log n ^ (-2/3 : ℝ) * (1 + Real.log (Real.log n)))) atTop (𝓝 0) := by
  have hpow := GW.LeanHalv.log_power_vanishes (by norm_num : (-1/2 : ℝ) < 0)
  have h := (tilt_normalized_limit B₁ BLoc C).mul hpow
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hn _))

private theorem eta_le_half {L : ℝ} (hL : 2 ≤ L) : (L^2)⁻¹ ≤ 1/2 := by
  have hL₀ : 0 < L := by linarith
  rw [inv_eq_one_div, div_le_iff₀ (show 0 < L^2 by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (by linarith : 0 ≤ L + 2)]

/-- The truncation of the perturbation is supported below
`x + 2*r*log L` and leaves a plateau of height at least one half. -/
theorem eta_device {L x r v : ℝ} (hL : 2 ≤ L) (hr : 0 < r)
    (hv : x + 2 * r * Real.log L ≤ v) :
    0 < (L^2)⁻¹ ∧ (L^2)⁻¹ ≤ 1/2 ∧ GW.LeanHalv.psi x r (L^2)⁻¹ v = 0 := by
  have hL₀ : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hgap : 0 ≤ v - x := by nlinarith only [hv, mul_nonneg hr.le hlog]
  have hexp : Real.exp (-(v - x) / r) ≤ (L^2)⁻¹ := by
    calc
      _ ≤ Real.exp (-(2 * Real.log L)) := by
        apply Real.exp_le_exp.mpr
        apply (div_le_iff₀ hr).2
        linarith only [hv, mul_comm r (Real.log L)]
      _ = _ := by
        rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hL₀]
  refine ⟨by positivity, eta_le_half hL, ?_⟩
  unfold GW.LeanHalv.psi GW.LeanHalv.damping
  rw [max_eq_left hgap, max_eq_right (sub_nonpos.mpr hexp)]

theorem eta_count_power {L α : ℝ} (hL : 0 < L) :
    (L^2)⁻¹ * (L ^ (1/3 : ℝ) * L ^ (2*α - 1)) = L ^ (2*α - 8/3) := by
  rw [← Real.rpow_natCast L 2, ← Real.rpow_neg hL.le,
    ← Real.rpow_add hL, ← Real.rpow_add hL]
  congr 1
  push_cast
  ring

theorem short_count_savings {α : ℝ} (hα : α < 1/2) :
    Tendsto (fun n : ℝ => (Real.log n) ^ (2*α - 1)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℝ => (Real.log n) ^ (2*α - 8/3)) atTop (𝓝 0) :=
  ⟨GW.LeanHalv.log_power_vanishes (by linarith),
    GW.LeanHalv.log_power_vanishes (by linarith)⟩

/-- On the common prefix event, each prefix gets its own dyadic block.
The deterministic tilt budget is linear in prefix length. -/
theorem prefix_drift {a κ P tilt : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (htilt : |tilt| ≤ κ * a) {score : ℝ → ℝ} {H : ℕ → ℝ}
    (hgood : ∀ j : ℕ, H j < κ * (a * 2^j)^2)
    (hscore : ∀ (j : ℕ) (p : ℝ), a * 2^j ≤ p → p ≤ min (2 * (a * 2^j)) P →
      3 * κ * (p * (2 * a + p)) - p * |tilt| - H j ≤ score p)
    {p : ℝ} (hp : a ≤ p) (hpP : p ≤ P) :
    κ * (p * (2*a + p)) ≤ score p := by
  obtain ⟨j, hj, hj'⟩ := dyadic_cover ha hp
  have hu : 0 ≤ a * (2:ℝ)^j := by positivity
  have hp₀ := ha.le.trans hp
  have hsq := pow_le_pow_left₀ hu hj 2
  have htilt' := mul_le_mul_of_nonneg_left htilt hp₀
  have hH := (hgood j).le.trans (mul_le_mul_of_nonneg_left hsq hκ.le)
  have hmain := hscore j p hj (le_min hj' hpP)
  nlinarith only [htilt', hH, hmain, mul_nonneg hκ.le (mul_nonneg hp₀ ha.le),
    mul_nonneg hκ.le (sq_nonneg p)]

/-- Finite Abel comparison at the plateau, using LEANHALV. The prefix data
are indexed by buckets including the evaluation coordinate. `p` supplies
the length of each bucket prefix where the weight can drop or terminate. -/
theorem strict_of_drift {m k : ℕ} {F B p : ℕ → ℝ} {x r η a κ penalty S : ℝ}
    (hk : 0 < k) (hkm : k ≤ m) (hF : Monotone F) (hr : 0 < r) (hη : η ≤ 1/2)
    (ha : 0 < a) (hκ : 0 < κ)
    (hlen : ∀ j, k ≤ j → j ≤ m → a ≤ p j)
    (hprefix : ∀ j, k ≤ j → j ≤ m →
      κ * (p j * (2*a + p j)) ≤ GW.LeanHalv.prefix B j)
    (hpen : penalty < κ * a^2)
    (hdir : (∑ i ∈ Finset.range m, GW.LeanHalv.psi x r η (F i) * B i) - penalty ≤ S)
    (hopt : S ≤ 0) : x < F (k - 1) := by
  apply GW.LeanHalv.strict_of_prefix_event (D := 2 * κ * a^2)
    hk hkm hF hr (by linarith) _ _ hdir hopt
  · intro j hj hj'
    have hp := hlen j hj hj'
    have hprod : 2 * a^2 ≤ p j * (2*a + p j) := by
      nlinarith only [sq_nonneg a,
        mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p j + 3*a by linarith)]
    have hm := (mul_le_mul_of_nonneg_left hprod hκ.le).trans (hprefix j hj hj')
    simpa only [mul_assoc, mul_left_comm κ 2] using hm
  · exact hpen.trans_le (by
      nlinarith only [mul_nonneg (show 0 ≤ 1/2 - η by linarith)
        (show 0 ≤ κ * a^2 by positivity)])

/-- The finite score identification for a single fit. The last bucket in the
initial segment of length `k` includes the actual evaluation point. -/
structure DirectionalBuckets (score : ℝ → ℝ) (right x r η a P penalty : ℝ) where
  m : ℕ
  k : ℕ
  level : ℕ → ℝ
  increment : ℕ → ℝ
  length : ℕ → ℝ
  derivative : ℝ
  k_pos : 0 < k
  k_le : k ≤ m
  level_mono : Monotone level
  point_value : level (k - 1) = right
  length_mem : ∀ j, k ≤ j → j ≤ m → length j ∈ Icc a P
  prefix_eq : ∀ j, k ≤ j → j ≤ m →
    score (length j) = GW.LeanHalv.prefix increment j
  direction_le : (∑ i ∈ Finset.range m, GW.LeanHalv.psi x r η (level i) * increment i) -
    penalty ≤ derivative
  optimality : derivative ≤ 0

/-- A measurable exceptional set for one orientation, shared by every fit.
`penalty` majorizes the scaled terminal damping cost and `η` times the
whole-window short count. The bucket score has already subtracted the
unweighted count. -/
theorem one_sided_event {Ω Fit : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (fits : Ω → Set Fit) (score : Ω → Fit → ℝ → ℝ)
    (right tilt : Fit → ℝ) {a κ C δ P x M L r : ℝ}
    (ha : 1 ≤ a) (hκ : 0 < κ) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hL : 2 ≤ L) (hr : 0 < r)
    (H : ℕ → Ω → ℝ) (penalty : Ω → ℝ)
    (hHmeas : ∀ j, Measurable (H j)) (hPmeas : Measurable penalty)
    (hH : ∀ j, Integrable (H j) μ) (hP : Integrable penalty μ)
    (hH₀ : ∀ j ω, 0 ≤ H j ω) (hP₀ : ∀ ω, 0 ≤ penalty ω)
    (hmean : ∀ j : ℕ, let u := a * 2^j
      (∫ ω, H j ω ∂μ) ≤ C * Real.sqrt u + δ * (u + Real.sqrt u))
    (hpen : (∫ ω, penalty ω ∂μ) ≤ M)
    (htilt : ∀ ω f, f ∈ fits ω → |tilt f| ≤ κ * a)
    (hscore : ∀ ω f, f ∈ fits ω → ∀ (j : ℕ) (p : ℝ),
      a * 2^j ≤ p → p ≤ min (2 * (a * 2^j)) P →
      3 * κ * (p * (2 * a + p)) - p * |tilt f| - H j ω ≤ score ω f p)
    (buckets : ∀ ω f, f ∈ fits ω →
      DirectionalBuckets (score ω f) (right f) x r (L^2)⁻¹ a P (penalty ω)) :
    ∃ bad : Set Ω, MeasurableSet bad ∧
      (∀ ω ∉ bad, ∀ f ∈ fits ω, x < right f) ∧
      μ bad ≤ ENNReal.ofReal
        (2 * (C / (κ * a * Real.sqrt a) + 2 * δ / (κ * a)) + M / (κ * a^2)) := by
  let blocks := ⋃ j : ℕ, {ω | κ * (a * 2^j)^2 ≤ H j ω}
  let terminal := {ω | κ * a^2 ≤ penalty ω}
  refine ⟨blocks ∪ terminal, ?_, ?_, ?_⟩
  · exact (MeasurableSet.iUnion fun j => measurableSet_le measurable_const (hHmeas j)).union
      (measurableSet_le measurable_const hPmeas)
  · intro ω hω f hf
    have hb (j : ℕ) : H j ω < κ * (a * 2^j)^2 :=
      lt_of_not_ge fun h => hω (Or.inl (mem_iUnion.2 ⟨j, h⟩))
    have ht : penalty ω < κ * a^2 := lt_of_not_ge fun h => hω (Or.inr h)
    let b := buckets ω f hf
    have ha₀ : 0 < a := by linarith
    have hpref (j : ℕ) (hj : b.k ≤ j) (hj' : j ≤ b.m) :
        κ * (b.length j * (2 * a + b.length j)) ≤
        GW.LeanHalv.prefix b.increment j := by
      rw [← b.prefix_eq j hj hj']
      exact prefix_drift ha₀ hκ (htilt ω f hf) hb (hscore ω f hf)
        (b.length_mem j hj hj').1 (b.length_mem j hj hj').2
    rw [← b.point_value]
    exact strict_of_drift b.k_pos b.k_le b.level_mono hr (eta_le_half hL) ha₀ hκ
      (fun j hj hj' => (b.length_mem j hj hj').1) hpref ht b.direction_le b.optimality
  · have ha₀ : 0 < a := by linarith
    have hd : 0 < κ * a^2 := by positivity
    have hM := (integral_nonneg hP₀).trans hpen
    calc
      _ ≤ μ blocks + μ terminal := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * (C / (κ * a * Real.sqrt a) + 2 * δ / (κ * a))) +
          ENNReal.ofReal (M / (κ * a^2)) :=
        add_le_add (dyadic_markov μ ha hκ hC hδ H hH hH₀ hmean)
          ((markov hP hP₀ hd).trans
            (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hpen hd.le)))
      _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- Reflect point values and take a union. The bad sets can be measurable
even if the existential event over maximizing fits has no measurability proof. -/
theorem strict_window_event {Ω Fit : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (fits : Ω → Set Fit) (left right : Fit → ℝ) {x eRight eLeft : ℝ}
    (heRight : 0 ≤ eRight) (heLeft : 0 ≤ eLeft)
    (hRight : ∃ bad : Set Ω, MeasurableSet bad ∧
      (∀ ω ∉ bad, ∀ f ∈ fits ω, x < right f) ∧ μ bad ≤ ENNReal.ofReal eRight)
    (hLeft : ∃ bad : Set Ω, MeasurableSet bad ∧
      (∀ ω ∉ bad, ∀ f ∈ fits ω, 1-x < 1-left f) ∧ μ bad ≤ ENNReal.ofReal eLeft) :
    ∃ bad : Set Ω, MeasurableSet bad ∧
      (∀ ω ∉ bad, ∀ f ∈ fits ω, left f < x ∧ x < right f) ∧
      μ bad ≤ ENNReal.ofReal (eRight + eLeft) := by
  obtain ⟨ERight, hmRight, hgRight, hpRight⟩ := hRight
  obtain ⟨ELeft, hmLeft, hgLeft, hpLeft⟩ := hLeft
  refine ⟨ERight ∪ ELeft, hmRight.union hmLeft, ?_, ?_⟩
  · intro ω hω f hf
    exact ⟨by linarith only [hgLeft ω (fun h => hω (Or.inr h)) f hf],
      hgRight ω (fun h => hω (Or.inl h)) f hf⟩
  · rw [ENNReal.ofReal_add heRight heLeft]
    exact (measure_union_le _ _).trans (add_le_add hpRight hpLeft)

/-- The reflected terminal exponential is bounded by the same expression
with `|z|`; either orientation can use this common budget. -/
theorem reflected_penalty {a z : ℝ} :
    Real.exp (-(a-z)/2) + Real.exp (-(a+z)/2) ≤
      2 * Real.exp (-(a - |z|)/2) := by
  have h₁ : Real.exp (-(a-z)/2) ≤ Real.exp (-(a - |z|)/2) :=
    Real.exp_le_exp.mpr (by linarith only [le_abs_self z])
  have h₂ : Real.exp (-(a+z)/2) ≤ Real.exp (-(a - |z|)/2) :=
    Real.exp_le_exp.mpr (by linarith only [neg_le_abs z])
  linarith

/-- Equation (18) at fixed `R = 2*a`, with constants absorbing the
rescaling by two. A single vanishing remainder may collect the exterior
block errors and both terminal weighted short counts. -/
theorem window_limsup {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    (bad : ℕ → Set Ω) {a z K₁ K₂ : ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, μ n (bad n) ≤ ENNReal.ofReal
      (K₁ / (a * Real.sqrt a) + K₂ / a^2 * Real.exp (-(a - |z|)/2) + ε n)) :
    limsup (fun n => μ n (bad n)) atTop ≤ ENNReal.ofReal
      (K₁ / (a * Real.sqrt a) + K₂ / a^2 * Real.exp (-(a - |z|)/2)) := by
  have hlim := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x :=
    K₁ / (a * Real.sqrt a) + K₂ / a^2 * Real.exp (-(a - |z|)/2))).add hε)
  rw [add_zero] at hlim
  apply (limsup_le_iff (f := atTop) (u := fun n => μ n (bad n))).mpr
  intro b hb
  exact (hbound.and (hlim.eventually_lt_const hb)).mono fun _ hn => hn.1.trans_lt hn.2

/-- The union of the two oriented exceptions has the manuscript's limsup
bound, with the common constant doubled. -/
theorem reflected_window_limsup {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    (badRight badLeft : ℕ → Set Ω) {a z C₁ C₂ : ℝ} {ε : ℕ → ℝ}
    (ha : 0 < a) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hε : Tendsto ε atTop (𝓝 0)) (hε₀ : ∀ n, 0 ≤ ε n)
    (hRight : ∀ᶠ n in atTop, μ n (badRight n) ≤ ENNReal.ofReal
      (C₁ / (a * Real.sqrt a) + C₂ / a^2 * Real.exp (-(a-z)/2) + ε n))
    (hLeft : ∀ᶠ n in atTop, μ n (badLeft n) ≤ ENNReal.ofReal
      (C₁ / (a * Real.sqrt a) + C₂ / a^2 * Real.exp (-(a+z)/2) + ε n)) :
    limsup (fun n => μ n (badRight n ∪ badLeft n)) atTop ≤ ENNReal.ofReal
      ((2*C₁) / (a * Real.sqrt a) + (2*C₂) / a^2 * Real.exp (-(a - |z|)/2)) := by
  apply window_limsup μ _ (show Tendsto (fun n => ε n + ε n) atTop (𝓝 0) by
    simpa only [add_zero] using hε.add hε)
  filter_upwards [hRight, hLeft] with n hnRight hnLeft
  have hεn := hε₀ n
  refine ((measure_union_le _ _).trans (add_le_add hnRight hnLeft)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hpen := mul_le_mul_of_nonneg_left (reflected_penalty (a := a) (z := z))
    (show 0 ≤ C₂ / a^2 by positivity)
  linear_combination hpen

end GW.LEANP11
