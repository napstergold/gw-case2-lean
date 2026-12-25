import GW.LEANFULLB.FixedTruthRemoteScales

/-! The scale of the true score in the zero-diagonal comparison. -/

open Filter
open scoped Topology

namespace GW.LEANFULLB

theorem fixed_truth_slower_rate_cube {n : ℕ} (hn : (1 : ℝ) < n) :
    (n : ℝ)*slowerRate n^3 = Real.log n := by
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn
  have hL := Real.log_nonneg hn.le
  rw [slowerRate, cubeRate, mul_pow, ← Real.rpow_mul_natCast hn₀.le,
    ← Real.rpow_mul_natCast hL]
  norm_num only [Nat.cast_ofNat]
  rw [Real.rpow_neg_one, Real.rpow_one]
  rw [← mul_assoc, mul_inv_cancel₀ hn₀.ne', one_mul]

private theorem slower_rate_tendsto_zero : Tendsto slowerRate atTop (𝓝 0) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have h := ((isLittleO_log_rpow_rpow_atTop (s := (1/3 : ℝ)) (1/3) (by positivity)).tendsto_div_nhds_zero).comp hN
  refine h.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 1] with n hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn
  dsimp [slowerRate, cubeRate]
  rw [Real.rpow_neg hn₀.le, ← div_eq_inv_mul]

private theorem eventual_true_shell_factor {B : ℝ} (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop,
      (1+Real.log (1/(2*(B*slowerRate n)))/Real.log 2)*
        Real.sqrt ((n : ℝ)^(-(1/5) : ℝ)) ≤ 1 := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hN
  have hlog₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let A := 1+|Real.log (2*B)|/Real.log 2
  let q := fun n : ℕ => (n : ℝ)^(-(1/10) : ℝ)
  have hq := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/10 by norm_num)).comp hN
  have hql := ((isLittleO_log_rpow_rpow_atTop (s := (1/10 : ℝ)) 1 (by positivity)).tendsto_div_nhds_zero).comp hN
  have hqL : Tendsto (fun n : ℕ => q n*Real.log n) atTop (𝓝 0) := by
    refine hql.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 1] with n hn
    have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn
    dsimp [q]
    rw [Real.rpow_one, Real.rpow_neg hn₀.le, ← div_eq_inv_mul]
  have hq' : Tendsto q atTop (𝓝 0) := hq
  have hbnd : Tendsto (fun n : ℕ => A*q n+(1/(3*Real.log 2))*(q n*Real.log n)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hq'.const_mul A).add (hqL.const_mul (1/(3*Real.log 2)))
  filter_upwards [hN.eventually_gt_atTop 1, hlog.eventually_ge_atTop 1,
    hbnd.eventually_le_const zero_lt_one] with n hn hL hbound
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn
  change 1 ≤ Real.log (n : ℝ) at hL
  have hL₀ := zero_lt_one.trans_le hL
  have hq₀ : 0 ≤ q n := Real.rpow_nonneg hn₀.le _
  have hslog : Real.log (1/(2*(B*slowerRate n))) ≤
      |Real.log (2*B)|+Real.log n/3 := by
    have hh : 0 < slowerRate n :=
      mul_pos (Real.rpow_pos_of_pos hn₀ _) (Real.rpow_pos_of_pos hL₀ _)
    rw [show 2*(B*slowerRate n) = (2*B)*slowerRate n by ring,
      Real.log_div one_ne_zero (mul_ne_zero (by positivity) hh.ne'),
      Real.log_one, zero_sub, Real.log_mul (by positivity) hh.ne', slowerRate, cubeRate,
      Real.log_mul (Real.rpow_pos_of_pos hn₀ _).ne' (Real.rpow_pos_of_pos hL₀ _).ne',
      Real.log_rpow hn₀, Real.log_rpow hL₀]
    linarith [neg_le_abs (Real.log (2*B)), Real.log_nonneg hL]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn₀.le,
    show (-(1/5) : ℝ)*(1/2) = -(1/10) by norm_num]
  change (1+Real.log (1/(2*(B*slowerRate n)))/Real.log 2)*q n ≤ 1
  calc
    _ ≤ (1+(|Real.log (2*B)|+Real.log n/3)/Real.log 2)*q n :=
      mul_le_mul_of_nonneg_right (add_le_add_left (div_le_div_of_nonneg_right hslog hlog₂.le) _) hq₀
    _ = A*q n+(1/(3*Real.log 2))*(q n*Real.log n) := by dsimp only [A]; ring
    _ ≤ 1 := hbound

private theorem scaled_sqrt_le {x A U : ℝ} (hU : 0 ≤ U) (hx : x ≤ A*U^2) :
    Real.sqrt x ≤ Real.sqrt A*U := by
  calc
    Real.sqrt x ≤ Real.sqrt (A*U^2) := Real.sqrt_le_sqrt hx
    _ = Real.sqrt A*U := by rw [Real.sqrt_mul' _ (sq_nonneg U), Real.sqrt_sq hU]

/-- Divide the explicit true-score bound by the comparison scale.
The resulting constant is independent of the cut parameters. -/
theorem eventual_fixed_truth_true_envelope_scale {K M m : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hm : 0 < m) :
    ∃ C ≥ (0 : ℝ), ∀ {η B ε : ℝ}, 0 ≤ η → 0 < B → 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        let h := slowerRate n
        let U := (n : ℝ)*h^2
        let ρ := (n : ℝ)^(-(1/5) : ℝ)
        let s := 2*(B*h)
        let ℓ := η*(B*h)
        let u := 20*Real.log ((n : ℝ)+1)
        2*(24*Real.sqrt (9*K*ℓ*n*u)*((1+Real.log (1/s)/Real.log 2)*Real.sqrt ρ+6) + 120*u/s) +
          2*((2/m)*(2*Real.sqrt (n*(3*M*ℓ)*u)+5*u)) +
          2*((n : ℝ)*K*(ρ+ℓ+s)*ℓ*s) ≤ (C*(Real.sqrt (η*B)+1/B)+ε)*U := by
  let A := 336*Real.sqrt (360*K)+(8/m)*Real.sqrt (120*M)
  let C := A+4800
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro η B ε hη hB hε
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hρ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/5 by norm_num)).comp hN
  have hh := slower_rate_tendsto_zero
  have hrem : Tendsto (fun n : ℕ => (800/m)*slowerRate n +
      (4*K*η*B^2)*((n : ℝ)^(-(1/5) : ℝ)+η*(B*slowerRate n)+2*(B*slowerRate n)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using
      (hh.const_mul (800/m)).add
        (((hρ.add ((hh.const_mul B).const_mul η)).add ((hh.const_mul B).const_mul 2)).const_mul
          (4*K*η*B^2))
  filter_upwards [hN.eventually_ge_atTop 2, eventual_true_shell_factor hB,
    hrem.eventually_le_const hε] with n hn hshell hsmall
  dsimp only
  change (2 : ℝ) ≤ n at hn
  let N : ℝ := n
  let L := Real.log N
  let h := slowerRate n
  let U := N*h^2
  let ρ := N^(-(1/5) : ℝ)
  let s := 2*(B*h)
  let ℓ := η*(B*h)
  let u := 20*Real.log (N+1)
  have hn₁ : 1 < N := lt_of_lt_of_le (by norm_num) hn
  have hN₀ := zero_lt_one.trans hn₁
  have hL : 0 < L := Real.log_pos hn₁
  have hh₀ : 0 < h := mul_pos (Real.rpow_pos_of_pos hN₀ _) (Real.rpow_pos_of_pos hL _)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hℓ : 0 ≤ ℓ := by dsimp [ℓ]; positivity
  have hu : u ≤ 40*L := by
    have hnn : 0 ≤ N-2 := by linarith
    have hsq : N+1 ≤ N^2 := by nlinarith only [mul_nonneg hnn hN₀.le, hn]
    have hlog := Real.log_le_log (by positivity : 0 < N+1) hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    change 20*Real.log (N+1) ≤ 40*Real.log N
    linarith only [hlog]
  have hLU : L = h*U := by
    calc
      L = N*h^3 := (fixed_truth_slower_rate_cube hn₁).symm
      _ = h*U := by dsimp only [U]; ring
  have hrootK : Real.sqrt (9*K*ℓ*N*u) ≤ Real.sqrt (360*K)*Real.sqrt (η*B)*U := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 360*K)]
    apply scaled_sqrt_le hU
    calc
      _ ≤ (9*K*ℓ*N)*(40*L) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by rw [hLU]; dsimp only [ℓ,U]; ring
  have hrootM : Real.sqrt (N*(3*M*ℓ)*u) ≤ Real.sqrt (120*M)*Real.sqrt (η*B)*U := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 120*M)]
    apply scaled_sqrt_le hU
    calc
      _ ≤ (N*(3*M*ℓ))*(40*L) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by rw [hLU]; dsimp only [ℓ,U]; ring
  have hrecip : u/s ≤ (20/B)*U := by
    apply (div_le_iff₀ hs).mpr
    calc
      _ ≤ 40*L := hu
      _ = (20/B)*U*s := by rw [hLU]; dsimp only [s]; field_simp; ring
  have hret : 2*(24*Real.sqrt (9*K*ℓ*N*u)*((1+Real.log (1/s)/Real.log 2)*Real.sqrt ρ+6) +
      120*u/s) ≤ (336*Real.sqrt (360*K)*Real.sqrt (η*B)+4800/B)*U := by
    have hfactor : (1+Real.log (1/s)/Real.log 2)*Real.sqrt ρ+6 ≤ 7 := by
      change (1+Real.log (1/s)/Real.log 2)*Real.sqrt ρ ≤ 1 at hshell
      linarith only [hshell]
    have hr := (mul_le_mul_of_nonneg_left hfactor (Real.sqrt_nonneg (9*K*ℓ*N*u))).trans
      (mul_le_mul_of_nonneg_right hrootK (by norm_num : (0 : ℝ) ≤ 7))
    rw [mul_div_assoc 120 u s,
      mul_assoc 24 (Real.sqrt (9*K*ℓ*N*u)) (((1+Real.log (1/s)/Real.log 2)*Real.sqrt ρ)+6)]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 24))
      (mul_le_mul_of_nonneg_left hrecip (by norm_num : (0 : ℝ) ≤ 120)))
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    ring
  have htail : 2*((2/m)*(2*Real.sqrt (N*(3*M*ℓ)*u)+5*u)) ≤
      ((8/m)*Real.sqrt (120*M)*Real.sqrt (η*B)+(800/m)*h)*U := by
    have ht := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hrootM (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 5)))
      (show 0 ≤ 2*(2/m) by positivity)
    rw [hLU] at ht
    rw [← mul_assoc]
    exact ht.trans_eq (by ring)
  have hd : 2*(N*K*(ρ+ℓ+s)*ℓ*s) = ((4*K*η*B^2)*(ρ+ℓ+s))*U := by
    dsimp only [ℓ,s,U]
    ring
  change (800/m)*h+(4*K*η*B^2)*(ρ+ℓ+s) ≤ ε at hsmall
  have hsmallU := mul_le_mul_of_nonneg_right hsmall hU
  change 2*(24*Real.sqrt (9*K*ℓ*N*u)*((1+Real.log (1/s)/Real.log 2)*Real.sqrt ρ+6) +
    120*u/s) + 2*((2/m)*(2*Real.sqrt (N*(3*M*ℓ)*u)+5*u)) +
      2*(N*K*(ρ+ℓ+s)*ℓ*s) ≤ _
  rw [hd]
  calc
    _ ≤ (A*Real.sqrt (η*B)+4800/B+ε)*U := by
      dsimp only [A]
      linarith only [hret,htail,hsmallU]
    _ ≤ (C*(Real.sqrt (η*B)+1/B)+ε)*U := by
      apply mul_le_mul_of_nonneg_right _ hU
      have hAdiv : 0 ≤ A/B := by positivity
      have hCr : 0 ≤ 4800*Real.sqrt (η*B) := by positivity
      calc
        _ ≤ (A*Real.sqrt (η*B)+4800/B+ε)+(A/B+4800*Real.sqrt (η*B)) :=
          le_add_of_nonneg_right (add_nonneg hAdiv hCr)
        _ = _ := by dsimp only [C]; ring

#print axioms fixed_truth_slower_rate_cube
#print axioms eventual_fixed_truth_true_envelope_scale

end GW.LEANFULLB
