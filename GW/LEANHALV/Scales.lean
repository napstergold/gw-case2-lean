import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic grid iteration and real-power bookkeeping for the GW comparisons. -/

namespace GW.LeanHalv

open Set Filter
open scoped Topology

/-- Transfer pointwise control from two mesh neighbors by monotonicity. -/
theorem mesh_interpolation {F : ℝ → ℝ} {a t b Δ μ : ℝ} (hF : Monotone F)
    (hat : a ≤ t) (htb : t ≤ b) (hla : t - a ≤ μ) (hrb : b - t ≤ μ)
    (hmesh : μ ≤ Δ / 4) (ha : |F a - a| ≤ Δ / 4) (hb : |F b - b| ≤ Δ / 4) :
    |F t - t| ≤ Δ / 2 := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith [ha.1, hb.2, hF hat, hF htb]

def fitsOn (F : ℝ → ℝ) (y d Δ : ℝ) : Prop :=
  ∀ t ∈ Icc (y - d) (y + d), |F t - t| ≤ Δ

theorem shrink_one_step {F : ℝ → ℝ} {G : Set ℝ} {y d b Δ μ : ℝ}
    (hF : Monotone F) (hb : 0 ≤ b) (hμ : μ ≤ b) (hmesh : μ ≤ Δ / 4)
    (grid : ∀ t ∈ Icc (y - d) (y + d),
      ∃ l ∈ G, ∃ u ∈ G, l ≤ t ∧ t ≤ u ∧ t - l ≤ μ ∧ u - t ≤ μ)
    (localBound : ∀ s ∈ G, s ∈ Icc (y - d) (y + d) →
      (∀ t ∈ Icc (s - b) (s + b), |F t - t| ≤ Δ) →
      |F s - s| ≤ Δ / 4)
    (fit : fitsOn F y d Δ) :
    fitsOn F y (d - 2 * b) (Δ / 2) := by
  intro t ht
  obtain ⟨l, hl, u, hu, hlt, htu, hdistl, hdistu⟩ := grid t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  apply mesh_interpolation hF hlt htu hdistl hdistu hmesh
  · refine localBound l hl ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
    intro v hv
    exact fit v ⟨by linarith [ht.1, hv.1], by linarith [ht.2, hv.2]⟩
  · refine localBound u hu ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
    intro v hv
    exact fit v ⟨by linarith [ht.1, hv.1], by linarith [ht.2, hv.2]⟩

theorem dyadic_stop {D H : ℝ} (hH : 0 < H) (hD : H ≤ D) :
    ∃ k : ℕ, H ≤ D / 2 ^ k ∧ D / 2 ^ k < 2 * H ∧
      ∀ j < k, 2 * H ≤ D / 2 ^ j := by
  have hex : ∃ k : ℕ, D / 2 ^ k < 2 * H := by
    obtain ⟨k, _, hk⟩ := exists_nat_pow_near
      ((le_div_iff₀ (show 0 < H from hH)).mpr (by simpa using hD))
      (show 1 < (2 : ℝ) by norm_num)
    refine ⟨k + 1, (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr ?_⟩
    have h := (div_lt_iff₀ hH).mp hk
    nlinarith only [h, mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1)) hH]
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j hj => le_of_not_gt (Nat.find_min hex hj)⟩
  cases h : Nat.find hex with
  | zero => simpa using hD
  | succ j =>
    have hj : j < Nat.find hex := by omega
    have hprev := le_of_not_gt (Nat.find_min hex hj)
    rw [pow_succ]
    have heq : D / (2 ^ j * 2) = (D / 2 ^ j) / 2 := by ring
    rw [heq]
    linarith

/-- Round the coarse radius upwards to the dyadic ladder based at K₀h. -/
theorem dyadic_start {H δ : ℝ} (hH : 0 < H) (hδ : H ≤ δ) :
    ∃ j : ℕ, δ ≤ H * 2 ^ j ∧ H * 2 ^ j < 2 * δ := by
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((le_div_iff₀ hH).mpr (by simpa using hδ))
    (show 1 < (2 : ℝ) by norm_num)
  by_cases he : δ = H * 2 ^ j
  · exact ⟨j, he.le, by linarith [hH.trans_le hδ]⟩
  · refine ⟨j + 1, ?_, ?_⟩
    · exact ((div_lt_iff₀ hH).mp hj').le.trans_eq (mul_comm _ _)
    · have hh := (le_div_iff₀ hH).mp hj
      rw [pow_succ]
      have hl : H * (2 : ℝ) ^ j < δ := lt_of_le_of_ne (by linarith only [hh]) (Ne.symm he)
      linarith only [hl]

theorem dyadic_step_count {A D H L : ℝ} {k : ℕ} (hA : 0 < A) (hH : 0 < H)
    (hfloor : H ≤ D / 2 ^ k)
    (hinit : D ≤ H * A * Real.exp ((2 / 15 : ℝ) * L))
    (hlarge : Real.log A < (11 / 30 : ℝ) * L) :
    (k : ℝ) < L := by
  have hpow : (2 : ℝ) ^ k ≤ A * Real.exp ((2 / 15 : ℝ) * L) := by
    have h := (le_div_iff₀ (by positivity)).mp hfloor
    apply le_of_mul_le_mul_left _ hH
    calc
      H * 2 ^ k ≤ D := h
      _ ≤ H * (A * Real.exp ((2 / 15 : ℝ) * L)) := by simpa only [mul_assoc] using hinit
  have hlog := Real.strictMonoOn_log.monotoneOn
    (show (2 : ℝ) ^ k ∈ Ioi 0 by exact pow_pos (by norm_num : (0 : ℝ) < 2) _)
    (show A * Real.exp ((2 / 15 : ℝ) * L) ∈ Ioi 0 by exact mul_pos hA (Real.exp_pos _)) hpow
  rw [Real.log_pow, Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at hh
    norm_num at hh
    linarith
  nlinarith only [hlog, hlarge, mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg k)]

/-- Proposition 9's deterministic iteration, with the dyadic start supplied.
The single-scale event is uniform in the mesh center and eligible scale. -/
theorem cube_root_halving {F : ℝ → ℝ} {G : Set ℝ} {y d b μ D H L : ℝ}
    (hF : Monotone F) (hH : 0 < H) (hD : H ≤ D) (hb : 0 ≤ b)
    (hμ : μ ≤ b) (hmesh : μ ≤ H / 4) (hbuf : 4 * L * b ≤ d)
    (hsteps : ∀ k : ℕ, H ≤ D / 2 ^ k → (k : ℝ) ≤ L)
    (grid : ∀ t ∈ Icc (y - d) (y + d),
      ∃ l ∈ G, ∃ u ∈ G, l ≤ t ∧ t ≤ u ∧ t - l ≤ μ ∧ u - t ≤ μ)
    (single : ∀ j : ℕ, H ≤ D / 2 ^ j → ∀ s ∈ G, s ∈ Icc (y - d) (y + d) →
      (∀ t ∈ Icc (s - b) (s + b), |F t - t| ≤ D / 2 ^ j) →
      |F s - s| ≤ (D / 2 ^ j) / 4)
    (fit : fitsOn F y d D) : fitsOn F y (d / 2) (2 * H) := by
  obtain ⟨k, hk, hstop, hprev⟩ := dyadic_stop hH hD
  have hiter : ∀ j ≤ k, fitsOn F y (d - 2 * (j : ℝ) * b) (D / 2 ^ j) := by
    intro j
    induction j with
    | zero => simpa using fun _ : (0 : ℕ) ≤ k => fit
    | succ j ih =>
      intro hj
      have hjk : j < k := by omega
      have hjH : H ≤ D / 2 ^ j := by linarith [hprev j hjk]
      have hcurrent := ih hjk.le
      have inside : Icc (y - (d - 2 * (j : ℝ) * b)) (y + (d - 2 * (j : ℝ) * b)) ⊆
          Icc (y - d) (y + d) := by
        intro t ht
        have hjb : 0 ≤ (j : ℝ) * b := by positivity
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hs := shrink_one_step hF hb hμ
        (hmesh.trans (div_le_div_of_nonneg_right hjH (by norm_num)))
        (fun t ht => grid t (inside ht))
        (fun s hs hcenter => single j hjH s hs (inside hcenter))
        hcurrent
      have hrad : d - 2 * (j : ℝ) * b - 2 * b = d - 2 * ((j + 1 : ℕ) : ℝ) * b := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [hrad, div_div, ← pow_succ] at hs
      exact hs
  have hrad : d / 2 ≤ d - 2 * (k : ℝ) * b := by
    nlinarith only [hbuf, mul_le_mul_of_nonneg_right (hsteps k hk) hb]
  intro t ht
  exact (hiter k le_rfl t ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans hstop.le

/-- Every strictly negative power of the logarithm vanishes. -/
theorem log_power_vanishes {q : ℝ} (hq : q < 0) :
    Tendsto (fun n : ℝ => (Real.log n) ^ q) atTop (𝓝 0) := by
  simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr hq)).comp Real.tendsto_log_atTop

/-- Every polynomial saving dominates any fixed logarithmic factor. -/
theorem power_log_vanishes {p : ℝ} (hp : p < 0) (q : ℝ) :
    Tendsto (fun n : ℝ => n ^ p * (Real.log n) ^ q) atTop (𝓝 0) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop (neg_pos.mpr hp) (-q)).tendsto_div_nhds_zero
  apply (h.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
  simp only [Function.comp_apply, neg_neg, Real.rpow_def_of_pos (zero_lt_one.trans hn)]
  rw [Real.rpow_neg (Real.log_nonneg hn.le), div_eq_mul_inv, inv_inv, mul_comm p]

/-- The two logarithmic inequalities required of the window exponent are strict. -/
theorem window_power_signs {α : ℝ} (hlo : 1 / 3 < α) (hhi : α < 1 / 2) :
    1 / 3 - α < 0 ∧ 2 * α - 1 < 0 ∧ α - 1 / 2 < 0 ∧
    α - 1 < 0 ∧ 2 * α - 8 / 3 < 0 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- A uniform preliminary bound. X is nΔ³ and is bounded below by K³.
The second output is the discarded-count factor before multiplication by C/ε. -/
theorem halving_penalties {L X K α : ℝ} (hL : 0 < L) (hK : 0 < K) (hX : K ^ 3 ≤ X) :
    X ^ (-1 / 2 : ℝ) + X⁻¹ * L ^ (-α) ≤
        K ^ (-3 / 2 : ℝ) + K ^ (-3 : ℝ) * L ^ (-α) ∧
    L ^ (2 * α - 1) + X ^ (-1 / 2 : ℝ) * L ^ (α - 1 / 2) + X⁻¹ ≤
        L ^ (2 * α - 1) + K ^ (-3 / 2 : ℝ) * L ^ (α - 1 / 2) + K ^ (-3 : ℝ) := by
  have hK3 : 0 < K ^ 3 := pow_pos hK _
  have hhalf := Real.rpow_le_rpow_of_nonpos hK3 hX (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
  have hinv := Real.rpow_le_rpow_of_nonpos hK3 hX (show (-1 : ℝ) ≤ 0 by norm_num)
  rw [show (K ^ 3 : ℝ) = K ^ (3 : ℝ) from (Real.rpow_natCast K 3).symm, ← Real.rpow_mul hK.le] at hhalf hinv
  rw [show (3 : ℝ) * (-1 / 2) = -3 / 2 by norm_num] at hhalf
  rw [show (3 : ℝ) * (-1) = -3 by norm_num, Real.rpow_neg_one] at hinv
  constructor
  · exact add_le_add hhalf (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hL.le _))
  · exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_right hhalf
      (Real.rpow_nonneg hL.le _)) _) hinv

/-- The power pairs used after absorbing nΔ³ ≥ K₀³. Each term is
n to the first power times log(n) to the second power. Pure K₀ penalties
are handled separately and are held fixed in the n limit. -/
noncomputable def halvingPowers (α : ℝ) : List (ℝ × ℝ) :=
  [(0, α - 1), (0, -α),
   (0, -1 - α), (0, -1 / 2 - 2 * α), (0, -3 * α), (0, -(1 + α) / 2),
   (-1 / 15, 0), (-2 / 5, 3 / 2), (-11 / 15, 3), (-1 / 10, 0), (-1 / 3, 1),
   (0, -1 / 2), (-1 / 3, 0), (0, -5 / 6),
   (0, -1 / 2 - α), (0, -2 * α), (0, 2 * α - 1), (0, α - 1 / 2),
   (-1 / 5, 1), (-1 / 5, 1 + α), (-11 / 3, 0)]

noncomputable def windowPowers (α : ℝ) : List (ℝ × ℝ) :=
  [(0, 1 / 3 - α), (0, -1 / 2), (0, -2 / 3), (0, -1 / 3 - α),
   (0, -1 / 3 - α / 2), (0, α - 1), (0, 2 * α - 1), (0, 2 * α - 8 / 3),
   (0, -1 / 3), (-1 / 3, 0), (-1 / 3, α - 1 / 3)]

private theorem monomial_vanishes {p q : ℝ} (hs : p < 0 ∨ p = 0 ∧ q < 0) :
    Tendsto (fun n : ℝ => n ^ p * (Real.log n) ^ q) atTop (𝓝 0) := by
  rcases hs with h | ⟨rfl, h⟩
  · exact power_log_vanishes h _
  · simpa using log_power_vanishes h

theorem halving_power_audit {α : ℝ} (ha : 1 / 3 < α) (hb : α < 1 / 2)
    {a : ℝ × ℝ} (h : a ∈ halvingPowers α) :
    Tendsto (fun n : ℝ => n ^ a.1 * (Real.log n) ^ a.2) atTop (𝓝 0) := by
  apply monomial_vanishes
  simp only [halvingPowers, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (left; norm_num; done) | (right; exact ⟨rfl, by dsimp only; linarith⟩)

theorem window_power_audit {α : ℝ} (ha : 1 / 3 < α) (hb : α < 1 / 2)
    {a : ℝ × ℝ} (h : a ∈ windowPowers α) :
    Tendsto (fun n : ℝ => n ^ a.1 * (Real.log n) ^ a.2) atTop (𝓝 0) := by
  apply monomial_vanishes
  simp only [windowPowers, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (left; norm_num; done) | (right; exact ⟨rfl, by dsimp only; linarith⟩)

/-- This treats the extra log log factors in (11), (16), and (17). -/
theorem loglog_ratio {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℝ => (1 + Real.log (Real.log n)) / (Real.log n) ^ q) atTop (𝓝 0) := by
  have hlog := ((isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero).comp
    Real.tendsto_log_atTop
  have hconst : Tendsto (fun n : ℝ => 1 / (Real.log n) ^ q) atTop (𝓝 0) := by
    apply (log_power_vanishes (neg_lt_zero.mpr hq)).congr'
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 0] with n hn
    rw [Real.rpow_neg hn, one_div]
  simpa only [Function.comp_apply, ← add_div, add_zero] using hconst.add hlog

/-- The normalizations h, r, and the identity n r³ log n = 1. -/
theorem cube_root_identities {n L : ℝ} (hn : 0 < n) (hL : 0 < L) :
    let h := n ^ (-1 / 3 : ℝ)
    let r := (n * L) ^ (-1 / 3 : ℝ)
    n * h ^ 3 = 1 ∧ n * r ^ 3 * L = 1 ∧ h / r = L ^ (1 / 3 : ℝ) := by
  dsimp only
  have hc (a : ℝ) (ha : 0 < a) : (a ^ (-1 / 3 : ℝ)) ^ 3 = a⁻¹ := by
    rw [← Real.rpow_mul_natCast ha.le]
    norm_num [Real.rpow_neg_one]
  rw [hc n hn, hc (n * L) (mul_pos hn hL)]
  refine ⟨mul_inv_cancel₀ hn.ne', by field_simp, ?_⟩
  rw [Real.mul_rpow hn.le hL.le, div_mul_eq_div_div, div_self (Real.rpow_pos_of_pos hn _).ne',
    one_div, ← Real.rpow_neg hL.le]
  congr 1
  ring

/-- Exact normalized width and short-count factor for the growing window. -/
theorem growing_window_identities {n L α : ℝ} (hn : 0 < n) (hL : 0 < L) :
    let h := n ^ (-1 / 3 : ℝ)
    let r := (n * L) ^ (-1 / 3 : ℝ)
    let b := r * L ^ α
    h / b = L ^ (1 / 3 - α) ∧ n * r * b ^ 2 = L ^ (2 * α - 1) := by
  dsimp only
  obtain ⟨_, hr, hhr⟩ := cube_root_identities hn hL
  have hnr : n * ((n * L) ^ (-1 / 3 : ℝ)) ^ 3 = 1 / L := (eq_div_iff hL.ne').mpr hr
  constructor
  · rw [div_mul_eq_div_div, hhr, Real.rpow_sub hL]
  · let r := (n * L) ^ (-1 / 3 : ℝ)
    change n * r * (r * L ^ α) ^ 2 = _
    calc
      _ = (n * r ^ 3) * (L ^ α) ^ 2 := by ring
      _ = L ^ (2 * α - 1) := by
        rw [show n * r ^ 3 = 1 / L from hnr, ← Real.rpow_mul_natCast hL.le,
          Real.rpow_sub_one hL.ne']
        push_cast
        simp only [mul_comm α 2, div_eq_mul_inv, one_mul]
        ac_rfl

/-- The logarithmic width that enters the oracle information in (17). -/
theorem log_inverse_window_width {n : ℝ} (hn : 1 < n) (α : ℝ) :
    let L := Real.log n
    let b := (n * L) ^ (-1 / 3 : ℝ) * L ^ α
    Real.log (1 / b) / L = 1 / 3 + (1 / 3 - α) * (Real.log L / L) := by
  dsimp only
  have hn0 := zero_lt_one.trans hn
  have hL := Real.log_pos hn
  rw [one_div, Real.log_inv, Real.log_mul (Real.rpow_pos_of_pos (mul_pos hn0 hL) _).ne'
    (Real.rpow_pos_of_pos hL _).ne', Real.log_rpow (mul_pos hn0 hL),
    Real.log_rpow hL, Real.log_mul hn0.ne' hL.ne']
  field_simp [hL.ne']
  ring

/-- The limiting logarithmic factor used for the two sides of the cutoff. -/
theorem log_inverse_window_width_limit (α : ℝ) :
    Tendsto (fun n : ℝ =>
      Real.log (1 / ((n * Real.log n) ^ (-1 / 3 : ℝ) * (Real.log n) ^ α)) / Real.log n)
      atTop (𝓝 (1 / 3)) := by
  have hlog : Tendsto (fun n : ℝ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.rpow_one] using
      ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).comp Real.tendsto_log_atTop
  have h : Tendsto (fun n : ℝ => 1 / 3 + (1 / 3 - α) * (Real.log (Real.log n) / Real.log n))
      atTop (𝓝 (1 / 3)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hlog.const_mul (1 / 3 - α))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
  exact (log_inverse_window_width hn α).symm

/-- The piecewise lower cutoff for the annular cancellation lemma. -/
theorem cutoff_range {L B α : ℝ} (hL : 1 ≤ L) (hB : 1 ≤ B)
    (hb : α ≤ 1 / 2)
    (hlarge : B ≤ L ^ (α + 2 / 3)) :
    B * L ^ (1 / 3 : ℝ) / L ≤ L ^ α ∧
       L ^ α ≤ B * L ^ (1 / 3 : ℝ) * L ^ (6 : ℝ) := by
  constructor
  · rw [mul_div_assoc, ← Real.rpow_sub_one (by linarith : L ≠ 0)]
    calc
      _ ≤ L ^ (α + 2 / 3) * L ^ (1 / 3 - 1 : ℝ) :=
        mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg (by linarith) _)
      _ = L ^ α := by
        rw [← Real.rpow_add (by linarith : 0 < L)]
        congr 1
        ring
  · rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < L)]
    exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hB)

/-- Fits above K h have the cubic effective sample size used in (13)--(15). -/
theorem effective_size_lower {n K Δ : ℝ} (hn : 0 < n) (hK : 0 < K)
    (hle : K * n ^ (-1 / 3 : ℝ) ≤ Δ) : K ^ 3 ≤ n * Δ ^ 3 := by
  have hh := (cube_root_identities hn one_pos).1
  have hu : 0 ≤ K * n ^ (-1 / 3 : ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hle 3) hn.le
  rw [mul_pow, ← mul_left_comm, hh, mul_one] at h
  exact h

/-- The fixed small-epsilon choice is available before selecting K₀ and n. -/
theorem exponential_penalty_choice {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε * Real.exp (-(1 / (16 * ε))) < δ := by
  refine ⟨δ / 2, by positivity, ?_⟩
  have he : Real.exp (-(1 / (16 * (δ / 2)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact (mul_le_of_le_one_right (by positivity) he).trans_lt (by linarith)

end GW.LeanHalv
