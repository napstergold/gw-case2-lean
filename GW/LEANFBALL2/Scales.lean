import GW.LEANFBALL.SingleScale
import GW.LEANG4.Score

/-! Uniform cutoff geometry on the entire preliminary range. -/

open Filter Set
open scoped Topology

namespace GW.LEANFBALL2

open LEANJ4A

/-- Both logarithmic bounds and the omitted-strip bias are uniform over
all sizes between the cube-root floor and the coarse fitting radius. -/
theorem eventual_preliminary_cutoff {α q D M drift K : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hq : 0 < q) (hD : 0 < D)
    (hM : 0 ≤ M) (hd : 0 < drift) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log ((n : ℝ)+1) ∧
      ∀ Δ ∈ Icc (fittingFloor K n) (coarseRadius n),
        let b := Δ * Real.log n ^ α
        0 < Δ ∧ 24*Δ ≤ b ∧ b ≤ q ∧ b ≤ D ∧
          (1/20 : ℝ)*Real.log ((n : ℝ)+1) ≤ Real.log (D/b) ∧
          Real.log (1/b) ≤ (1/3 : ℝ)*Real.log ((n : ℝ)+1) ∧
          4*M*b ≤ drift*Δ*Real.log ((n : ℝ)+1) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hN
  have htail := (tendsto_rpow_neg_atTop (sub_pos.mpr hα₁)).comp hL
  have hθ : 0 < drift/(4*M+1) := div_pos hd (by positivity)
  have hsmallLog := (hL.eventually
    (Real.isLittleO_log_id_atTop.bound (show 0 < (1/20 : ℝ) by norm_num)))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hL.eventually_ge_atTop 1,
    hL.eventually_ge_atTop (20*|Real.log D|),
    hL.eventually_ge_atTop (20*|Real.log q|),
    (tendsto_rpow_atTop hα).comp hL |>.eventually_ge_atTop 24,
    htail.eventually_le_const hθ, hsmallLog] with n hn hL₁ hLD hLq hret hsmall hlog
  let L := Real.log n
  let L' := Real.log ((n : ℝ)+1)
  change 20*|Real.log D| ≤ L at hLD
  change 20*|Real.log q| ≤ L at hLq
  change 24 ≤ L^α at hret
  have hN₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN₀ : (0 : ℝ) < n := by linarith
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hLle : L ≤ L' := Real.log_le_log hN₀ (by linarith)
  have hL'le : L' ≤ 2*L := by
    have hprod := mul_nonneg (show 0 ≤ (n : ℝ)-2 by linarith)
      (show 0 ≤ (n : ℝ)+1 by positivity)
    have hle : (n : ℝ)+1 ≤ (n : ℝ)^2 := by nlinarith only [hprod,hN₂]
    have h := Real.log_le_log (by positivity : 0 < (n : ℝ)+1) hle
    simpa [L,L',Real.log_pow] using h
  simp only [Real.norm_eq_abs, Function.comp_apply, id_eq] at hlog
  change |Real.log L| ≤ (1/20)*|L| at hlog
  rw [abs_of_nonneg hL₀.le] at hlog
  have hL'₀ : 0 < L' := hL₀.trans_le hLle
  refine ⟨hL₁.trans hLle, ?_⟩
  intro Δ hΔ
  let b := Δ*L^α
  have hΔ₀ : 0 < Δ := (mul_pos (by linarith) (Real.rpow_pos_of_pos hN₀ _)).trans_le hΔ.1
  have hb₀ : 0 < b := mul_pos hΔ₀ (Real.rpow_pos_of_pos hL₀ _)
  have hret' : 24*Δ ≤ b := by
    simpa [b,mul_comm Δ] using mul_le_mul_of_nonneg_left hret hΔ₀.le
  have hΔlo : (n : ℝ)^(-(1/3):ℝ) ≤ Δ := by
    exact (le_mul_of_one_le_left (Real.rpow_nonneg hN₀.le _) hK).trans hΔ.1
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hN₀ (-(1/3):ℝ)) hΔlo
  rw [Real.log_rpow hN₀] at hlo
  change -(1/3)*L ≤ Real.log Δ at hlo
  have hupp := Real.log_le_log hΔ₀ hΔ.2
  rw [coarseRadius, Real.log_rpow hN₀] at hupp
  have hlogb : Real.log b = Real.log Δ + α*Real.log L := by
    rw [show b = Δ*L^α by rfl, Real.log_mul hΔ₀.ne' (Real.rpow_pos_of_pos hL₀ _).ne',
      Real.log_rpow hL₀]
  have hlogL : α*Real.log L ≤ L/20 := by
    have hlog₀ : 0 ≤ Real.log L := Real.log_nonneg hL₁
    exact (mul_le_of_le_one_left hlog₀ hα₁.le).trans (by
      linarith only [(le_abs_self (Real.log L)).trans hlog])
  have hlogupper : Real.log b ≤ -(3/20)*L := by
    rw [hlogb]
    linarith only [hlogL,hupp]
  have hDlog : (1/20 : ℝ)*L' ≤ Real.log (D/b) := by
    rw [Real.log_div hD.ne' hb₀.ne']
    linarith only [hL'le,hlogupper,hLD,neg_abs_le (Real.log D)]
  have hbD : b ≤ D := by
    have h := (Real.log_nonneg_iff (div_pos hD hb₀)).mp
      (le_trans (by positivity : 0 ≤ (1/20 : ℝ)*L') hDlog)
    simpa only [one_mul] using (le_div_iff₀ hb₀).mp h
  have hbq : b ≤ q := by
    apply le_of_not_gt
    intro h
    have H := Real.log_lt_log hq h
    linarith only [H,hlogupper,hLq,neg_abs_le (Real.log q),hL₀]
  have hLpow : L ^ (α - 1) = L ^ α / L := by
    rw [Real.rpow_sub hL₀, Real.rpow_one]
  have hsmall' : L ^ (α-1) ≤ drift/(4*M+1) := by
    simpa only [Function.comp_apply, neg_sub] using hsmall
  rw [hLpow, div_le_iff₀ hL₀] at hsmall'
  have hA := mul_le_mul_of_nonneg_left hsmall' (show 0 ≤ 4*M by positivity)
  have hratio : 4*M*(drift/(4*M+1)) ≤ drift := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 4*M+1)]
    nlinarith only [hd]
  have hB : 4*M*L^α ≤ drift*L :=
    hA.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hratio hL₀.le)
  refine ⟨hΔ₀,hret',hbq,hbD,hDlog,?_,?_⟩
  · change Real.log (1/b) ≤ (1/3)*L'
    have hlogb₀ : -(1/3)*L ≤ Real.log b := hlo.trans (by
      rw [hlogb]
      exact le_add_of_nonneg_right (mul_nonneg hα.le (Real.log_nonneg hL₁)))
    rw [Real.log_div one_ne_zero hb₀.ne',Real.log_one,zero_sub]
    calc
      _ ≤ (1/3)*L := by linarith only [hlogb₀]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLle (by norm_num)
  · change 4*M*b ≤ drift*Δ*L'
    calc
      _ = Δ*(4*M*L^α) := by dsimp only [b]; ring
      _ ≤ Δ*(drift*L) := mul_le_mul_of_nonneg_left hB hΔ₀.le
      _ ≤ Δ*(drift*L') := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hLle hd.le) hΔ₀.le
      _ = drift*Δ*L' := by ring

/-- The exact normalized Bernstein error. Every dependence on the eligible
scale appears through the cubic floor and the ratio between scale and cutoff. -/
theorem preliminary_bernstein_ratio {N Δ L b C : ℝ} (hN : 0 < N) (hΔ : 0 < Δ)
    (hL : 0 < L) (hb : 0 < b) (hC : 0 ≤ C) :
    (2*Real.sqrt (N*(C*Δ*L)*(20*L))+(8/b)*(20*L))/(N*Δ^2*L) =
      2*Real.sqrt (20*C)/Real.sqrt (N*Δ^3) + 160/(N*Δ^2*b) := by
  have hR : 0 < N*Δ^3 := by positivity
  have hroot : Real.sqrt (N*(C*Δ*L)*(20*L)) * Δ =
      L*Real.sqrt (20*C)*Real.sqrt (N*Δ^3) := by
    rw [show N*(C*Δ*L)*(20*L) = (L^2*(20*C))*(N*Δ) by ring,
      Real.sqrt_mul (show 0 ≤ L^2*(20*C) by positivity), Real.sqrt_mul (sq_nonneg L),
      Real.sqrt_sq hL.le, show N*Δ^3 = Δ^2*(N*Δ) by ring,
      Real.sqrt_mul (sq_nonneg Δ), Real.sqrt_sq hΔ.le]
    ring
  rw [show Real.sqrt (N*(C*Δ*L)*(20*L)) =
      (L*Real.sqrt (20*C)*Real.sqrt (N*Δ^3))/Δ from (eq_div_iff hΔ.ne').2 hroot,
      add_div]
  congr 1
  · have hS : (Real.sqrt (N*Δ^3)) ^ 2 = N*Δ^3 := Real.sq_sqrt hR.le
    apply (div_eq_div_iff (show N*Δ^2*L ≠ 0 by positivity)
      (Real.sqrt_pos.2 hR).ne').2
    calc
      _ = (2*L*Real.sqrt (20*C))*((Real.sqrt (N*Δ^3))^2/Δ) := by ring
      _ = _ := by rw [hS]; field_simp [hΔ.ne']; ring
  · field_simp [hN.ne',hΔ.ne',hL.ne',hb.ne']
    ring

/-- A fixed cubic floor absorbs the Bernstein error on every eligible
cutoff. The constant is chosen before the centre, scale and sample. -/
theorem preliminary_bernstein_absorbed {C m : ℝ} (hC : 0 ≤ C) (hm : 0 < m) :
    ∃ K ≥ (1 : ℝ), ∀ {N Δ L b : ℝ}, 0 < N → 0 < Δ → 0 < L → Δ ≤ b →
      K^3 ≤ N*Δ^3 →
      2*Real.sqrt (N*(C*Δ*L)*(20*L))+(8/b)*(20*L) ≤ m*(N*Δ^2*L) := by
  let K := max 1 (max (4*Real.sqrt (20*C)/m) (320/m))
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hC' : 4*Real.sqrt (20*C)/m ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h320 : 320/m ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hK,fun {N Δ L b} hN hΔ hL hb hcubic => ?_⟩
  have hb₀ : 0 < b := hΔ.trans_le hb
  have hK₂ : K^2 ≤ K^3 := by
    nlinarith only [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hK)]
  have hKr : K ≤ Real.sqrt (N*Δ^3) := by
    rw [← Real.sqrt_sq hK₀.le]
    exact Real.sqrt_le_sqrt (hK₂.trans hcubic)
  have hKc : K ≤ N*Δ^2*b := by
    calc
      K ≤ K^2 := by nlinarith only [mul_nonneg hK₀.le (sub_nonneg.mpr hK)]
      _ ≤ K^3 := hK₂
      _ ≤ N*Δ^3 := hcubic
      _ = (N*Δ^2)*Δ := by ring
      _ ≤ (N*Δ^2)*b := mul_le_mul_of_nonneg_left hb (by positivity)
  have hfirst : 2*Real.sqrt (20*C)/Real.sqrt (N*Δ^3) ≤ m/2 := by
    refine (div_le_iff₀ (Real.sqrt_pos.2 (by positivity))).2 ?_
    have h := (div_le_iff₀ hm).1 hC'
    nlinarith only [h,mul_le_mul_of_nonneg_left hKr hm.le]
  have hsecond : 160/(N*Δ^2*b) ≤ m/2 := by
    refine (div_le_iff₀ (by positivity)).2 ?_
    have h := (div_le_iff₀ hm).1 h320
    nlinarith only [h,mul_le_mul_of_nonneg_left hKc hm.le]
  apply (div_le_iff₀ (by positivity : 0 < N*Δ^2*L)).1
  rw [preliminary_bernstein_ratio hN hΔ hL hb₀ hC]
  linarith only [hfirst,hsecond]

/-- The predecessor's halving floor is exactly the cubic condition used
to absorb the empirical oracle fluctuation. -/
theorem cubic_floor_of_fittingFloor {n : ℕ} (hn : 0 < n) {K Δ : ℝ} (hK : 0 ≤ K)
    (h : fittingFloor K n ≤ Δ) : K^3 ≤ (n : ℝ)*Δ^3 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm : (n : ℝ)*((n : ℝ)^(-(1/3):ℝ))^3 = 1 := by
    simpa [Real.rpow_neg hn'.le] using LEANG4.cube_root_normalization hn' zero_lt_one
  have hh : K*(n : ℝ)^(-(1/3):ℝ) ≤ Δ := h
  have hp := pow_le_pow_left₀
    (mul_nonneg hK (Real.rpow_nonneg hn'.le _)) hh 3
  have hm := mul_le_mul_of_nonneg_left hp hn'.le
  rw [mul_pow, mul_left_comm, hnorm, mul_one] at hm
  exact hm

#print axioms eventual_preliminary_cutoff
#print axioms preliminary_bernstein_ratio
#print axioms preliminary_bernstein_absorbed
#print axioms cubic_floor_of_fittingFloor

end GW.LEANFBALL2
