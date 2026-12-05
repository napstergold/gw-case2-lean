import GW.LEANUNIF.Sampling
import GW.LEANUNIF.Oracle
import GW.LEANFBALL.FittingBalls

/-! Vanishing costs for the actual growing family of deterministic
Bernstein and short-count parents. -/

open Filter Set
open scoped Topology ENNReal

namespace GW.LEANUNIF

noncomputable section

/-- The logarithmic clock used to normalize the prefix sampling budgets. -/
def clock (n : ℕ) : ℝ := Real.log n ^ (1/12 : ℝ)

private theorem clock_tendsto : Tendsto clock atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/12)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- A polynomial growth bound on the rescaled terminal location controls
the number of dyadic parents on the logarithmic clock. -/
theorem eventual_parent_count {P : ℕ → ℝ} {C : ℝ} {k : ℕ}
    (hP : ∀ᶠ n in atTop, P n ≤ C * clock n ^ k) :
    ∀ᶠ n in atTop, (Nat.clog 2 ⌈max (P n) 1⌉₊ + 1 : ℕ) ≤ ⌈clock n⌉₊ + 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogne := pow_ne_zero k hlog.ne'
  have he := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hclock := Filter.Tendsto.pos_mul_atTop hlog tendsto_const_nhds clock_tendsto
  have hsmall := ((he.comp hclock).const_mul (C / (Real.log 2)^k))
  simp only [mul_zero] at hsmall
  filter_upwards [hP, hsmall.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hn hs
  have hscale : C * clock n ^ k ≤ Real.exp (Real.log 2 * clock n) := by
    have hEq : C / (Real.log 2)^k * (Real.log 2 * clock n)^k = C * clock n^k := by
      rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ hlogne]
    have h := hs
    simp only [Function.comp_apply] at h
    rw [← mul_assoc, hEq, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      one_mul] at h
    exact h
  have hab : Real.exp (Real.log 2 * clock n) ≤ (2 : ℝ)^⌈clock n⌉₊ := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hlog.le)
  have hceil : ⌈max (P n) 1⌉₊ ≤ 2^⌈clock n⌉₊ := by
    apply Nat.ceil_le.mpr
    push_cast
    exact max_le ((hn.trans hscale).trans hab) (one_le_pow₀ (by norm_num))
  exact Nat.succ_le_succ ((Nat.le_pow_iff_clog_le (by decide : 1 < (2:ℕ))).mp hceil)

/-- At cutoff exponent 5/12, both terms coming from the finite family
vanish. The short-count tolerance can itself tend to zero as the inverse
square root of the logarithmic clock. -/
theorem growing_parent_budgets_vanish {P : ℕ → ℝ} {C M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ᶠ n in atTop, P n ≤ C * clock n ^ 4) :
    let Q (n : ℕ) : ℝ := (Nat.clog 2 ⌈max (P n) 1⌉₊ + 1 : ℕ)
    let r := LEANI1.scale
    let b := LEANI1.cutoff (5/12)
    Tendsto (fun n => 2*Q n * Real.exp (-(clock n)^3)) atTop (𝓝 0) ∧
    Tendsto (fun n => Q n * (4*n*M*r n*(b n)^2) / (Real.sqrt (clock n))⁻¹) atTop (𝓝 0) := by
  dsimp only
  have hQ : ∀ᶠ n in atTop, ((Nat.clog 2 ⌈max (P n) 1⌉₊ + 1 : ℕ) : ℝ) ≤ 3 * clock n := by
    filter_upwards [eventual_parent_count hP, clock_tendsto.eventually_ge_atTop (1 : ℝ)]
      with n hn ht
    have h := Nat.ceil_lt_add_one (zero_le_one.trans ht)
    have hcast : ((Nat.clog 2 ⌈max (P n) 1⌉₊ + 1 : ℕ) : ℝ) ≤ (⌈clock n⌉₊ : ℝ)+1 := by
      exact_mod_cast hn
    linarith
  have hbern := LEANPEEL.peeling_parent_failure_vanishes (by norm_num : (0 : ℝ) ≤ 3)
    clock_tendsto hQ
  constructor
  · simpa only [Function.comp_apply, mul_zero, mul_assoc] using hbern.const_mul 2
  have hvanish := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).comp
    clock_tendsto).const_mul (12*M)
  rw [mul_zero] at hvanish
  apply squeeze_zero' (Eventually.of_forall fun n => by
    have hL : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    unfold LEANI1.scale LEANI1.cutoff clock
    positivity) _ hvanish
  filter_upwards [hQ, clock_tendsto.eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (1 : ℕ)]
    with n hQn ht hn
  let T := clock n
  let r := LEANI1.scale n
  let b := LEANI1.cutoff (5/12) n
  have hnp : (1 : ℝ) < n := by exact_mod_cast hn
  have hLn := Real.log_pos hnp
  have hTp : 0 < T := zero_lt_one.trans_le ht
  have hb : b = r*T^5 := by
    unfold b LEANI1.cutoff T clock r
    rw [← Real.rpow_mul_natCast hLn.le]
    norm_num
  have hT : T^12 = Real.log n := by
    unfold T clock
    rw [← Real.rpow_mul_natCast hLn.le]
    norm_num
  have hnorm : (n : ℝ)*r^3*T^12 = 1 := by
    rw [hT]
    exact LEANG4.cube_root_normalization (zero_lt_one.trans hnp) hLn
  have hnr : (n : ℝ)*r^3 = 1/T^12 := (eq_div_iff (pow_ne_zero _ hTp.ne')).mpr hnorm
  have hshort : 4*(n : ℝ)*M*r*b^2 = 4*M/T^2 := by
    rw [hb]
    calc
      _ = (4*M)*((n : ℝ)*r^3)*T^10 := by ring
      _ = _ := by rw [hnr]; field_simp [hTp.ne']; ring
  change ((Nat.clog 2 ⌈max (P n) 1⌉₊ + 1 : ℕ) : ℝ) *
    (4*(n : ℝ)*M*r*b^2) / (Real.sqrt T)⁻¹ ≤ (12*M)*T^(-(1/2) : ℝ)
  rw [hshort]
  calc
    _ ≤ 3*T*(4*M/T^2)/(Real.sqrt T)⁻¹ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQn (by positivity)) (by positivity)
    _ = (12*M)*T^(-(1/2) : ℝ) := by
      rw [div_inv_eq_mul, Real.rpow_neg hTp.le, ← Real.sqrt_eq_rpow]
      have hs := Real.sq_sqrt hTp.le
      field_simp [hTp.ne', (Real.sqrt_pos_of_pos hTp).ne']
      linear_combination (12*M*T) * hs

#print axioms eventual_parent_count
#print axioms growing_parent_budgets_vanish

private theorem inv_clock_pow (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => (clock n ^ k)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < k by exact_mod_cast hk)).comp clock_tendsto
  refine h.congr' ?_
  filter_upwards [clock_tendsto.eventually_ge_atTop (1 : ℝ)] with n hn
  simp [Real.rpow_neg (zero_le_one.trans hn), Real.rpow_natCast]

private theorem scale_mul_clock_pow (k : ℕ) :
    Tendsto (fun n => LEANI1.scale n * clock n ^ k) atTop (𝓝 0) := by
  have h := (LeanHalv.power_log_vanishes (by norm_num : (-(1/3) : ℝ) < 0)
    ((1/12 : ℝ)*k - 1/3)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hL := Real.log_pos hn'
  dsimp [Function.comp_apply, LEANI1.scale, clock]
  rw [Real.mul_rpow hN hL.le, mul_inv, ← Real.rpow_neg hN, ← Real.rpow_neg hL.le,
    mul_assoc, ← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL]
  congr 2
  ring

/-- Every term of the normalized exterior estimate is uniformly small
relative to p + sqrt p + 1. The proof covers the fixed window by bounding
p, and the growing windows by keeping the p dependence. -/
theorem normalized_exterior_budgets_vanish
    {B C A M K U₀ H N₀ D : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hU : 0 ≤ U₀) (hH : 0 ≤ H) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ p q N : ℝ, 0 ≤ p → 0 ≤ q → q ≤ max 1 (2*p) →
        0 ≤ N → N ≤ N₀ * clock n →
        let t := clock n
        let r := LEANI1.scale n
        2 * ((64/49)*(2*B*(3*M)*q*N/t^8+3*B/t^3) +
          (11*Real.sqrt (U₀*B*(3*M)*p/t^20)+18*U₀/t^12) +
          (((7*D/8)^2)⁻¹ * (2*Real.sqrt (U₀*H*C*p*(r*t^6)) + 5*U₀*r*t^12 + H*C*p/t^6))) +
          (72*B*(A+B)*M + 2*(K+M)*A*B)*p/t^28 ≤ δ n*(p+Real.sqrt p+1) := by
  let G := ((7*D/8)^2)⁻¹
  let F := 72*B*(A+B)*M + 2*(K+M)*A*B
  let δ (n : ℕ) :=
    let t := clock n
    let r := LEANI1.scale n
    2*((64/49)*(4*B*(3*M)*N₀/t^7+3*B/t^3) +
      (11*Real.sqrt (U₀*B*(3*M)/t^20)+18*U₀/t^12) +
      G*(2*Real.sqrt (U₀*H*C*(r*t^6))+5*U₀*(r*t^12)+H*C/t^6)) + F/t^28
  refine ⟨δ, ?_, ?_⟩
  · have hp (k : ℕ) (hk : 0 < k) (c : ℝ) :
        Tendsto (fun n => c / clock n ^ k) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using (inv_clock_pow k hk).const_mul c
    have h₁ := ((hp 7 (by decide) (4*B*(3*M)*N₀)).add (hp 3 (by decide) (3*B))).const_mul (64/49)
    have h₂ := (((hp 20 (by decide) (U₀*B*(3*M))).sqrt.const_mul 11).add (hp 12 (by decide) (18*U₀)))
    have h₃ := ((((scale_mul_clock_pow 6).const_mul (U₀*H*C)).sqrt.const_mul 2).add
      ((scale_mul_clock_pow 12).const_mul (5*U₀))).add (hp 6 (by decide) (H*C))
    have h := ((((h₁.add h₂).add (h₃.const_mul G)).const_mul 2).add (hp 28 (by decide) F))
    simpa only [δ, mul_assoc, mul_zero, Real.sqrt_zero, add_zero] using h
  filter_upwards [clock_tendsto.eventually_ge_atTop (1 : ℝ)] with n ht
  intro p q N hp hq hq' hn hn'
  dsimp only
  let t := clock n
  let r := LEANI1.scale n
  let S := p+Real.sqrt p+1
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hr₀ : 0 ≤ r := by
    unfold r LEANI1.scale
    exact inv_nonneg.mpr (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) _)
  have hS₁ : 1 ≤ S := by dsimp [S]; linarith [Real.sqrt_nonneg p]
  have hSp : p ≤ S := by dsimp [S]; linarith [Real.sqrt_nonneg p]
  have hSs : Real.sqrt p ≤ S := by dsimp [S]; linarith
  have hqS : q ≤ 2*S := hq'.trans (max_le (by linarith) (by linarith))
  have hInner : 2*B*(3*M)*q*N/t^8 ≤ (4*B*(3*M)*N₀/t^7)*S := by
    calc
      _ ≤ 2*B*(3*M)*(2*S)*(N₀*t)/t^8 := by gcongr
      _ = _ := by field_simp [ht₀.ne']; ring
  have hMid : Real.sqrt (U₀*B*(3*M)*p/t^20) ≤ Real.sqrt (U₀*B*(3*M)/t^20)*S := by
    rw [show U₀*B*(3*M)*p/t^20 = (U₀*B*(3*M)/t^20)*p by ring, Real.sqrt_mul (by positivity : 0 ≤ U₀*B*(3*M)/t^20)]
    exact mul_le_mul_of_nonneg_left hSs (Real.sqrt_nonneg _)
  have hFar : Real.sqrt (U₀*H*C*p*(r*t^6)) ≤ Real.sqrt (U₀*H*C*(r*t^6))*S := by
    rw [show U₀*H*C*p*(r*t^6) = (U₀*H*C*(r*t^6))*p by ring,
      Real.sqrt_mul (by positivity : 0 ≤ U₀*H*C*(r*t^6))]
    exact mul_le_mul_of_nonneg_left hSs (Real.sqrt_nonneg _)
  have hCst (x : ℝ) (hx : 0 ≤ x) : x ≤ x*S :=
    le_mul_of_one_le_right hx hS₁
  have hLin (x : ℝ) (hx : 0 ≤ x) : x*p ≤ x*S :=
    mul_le_mul_of_nonneg_left hSp hx
  have hG : 0 ≤ G := inv_nonneg.mpr (sq_nonneg _)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hinner := mul_le_mul_of_nonneg_left
    (add_le_add hInner (hCst (3*B/t^3) (by positivity))) (by norm_num : (0 : ℝ) ≤ 64/49)
  have hmiddle := add_le_add (mul_le_mul_of_nonneg_left hMid (by norm_num : (0 : ℝ) ≤ 11))
    (hCst (18*U₀/t^12) (by positivity))
  have hfar := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hFar (by norm_num : (0 : ℝ) ≤ 2))
      (hCst (5*U₀*(r*t^12)) (by positivity))) (hLin (H*C/t^6) (by positivity))) hG
  have hf := hLin (F/t^28) (by positivity)
  have htotal := add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hinner hmiddle) hfar) (by norm_num : (0 : ℝ) ≤ 2)) hf
  change 2 * ((64/49)*(2*B*(3*M)*q*N/t^8+3*B/t^3) +
    (11*Real.sqrt (U₀*B*(3*M)*p/t^20)+18*U₀/t^12) +
    G * (2*Real.sqrt (U₀*H*C*p*(r*t^6)) + 5*U₀*r*t^12 + H*C*p/t^6)) + F*p/t^28 ≤ δ n*S
  unfold δ
  change _ ≤ (2*((64/49)*(4*B*(3*M)*N₀/t^7+3*B/t^3) +
    (11*Real.sqrt (U₀*B*(3*M)/t^20)+18*U₀/t^12) +
    G*(2*Real.sqrt (U₀*H*C*(r*t^6))+5*U₀*(r*t^12)+H*C/t^6)) + F/t^28)*S
  convert htotal using 1 <;> ring

#print axioms normalized_exterior_budgets_vanish

/-- The local and weighted radii of the fitting-ball theorem are exactly
the powers of the clock appearing in the exterior normalization. -/
theorem fitting_radii_on_clock {n : ℕ} (hn : 1 < n) (B BLoc : ℝ) :
    let t := clock n
    let r := LEANI1.scale n
    t^12 = Real.log n ∧
    LEANI1.cutoff (5/12) n = r*t^5 ∧
    LEANJ4A.fittingFloor BLoc n = BLoc*(r*t^4) ∧
    LEANJ4A.preliminaryRadius B n = B*(r*t^6) := by
  dsimp only
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hL := Real.log_pos hn'
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hclock (k : ℕ) : clock n ^ k = Real.log n ^ ((1/12 : ℝ)*k) := by
    unfold clock
    rw [← Real.rpow_mul_natCast hL.le]
  have hr : LEANI1.scale n = (n : ℝ)^(-(1/3) : ℝ) * Real.log n ^ (-(1/3) : ℝ) := by
    rw [LEANI1.scale, Real.mul_rpow hN hL.le, mul_inv, Real.rpow_neg hN, Real.rpow_neg hL.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hclock]; norm_num
  · unfold LEANI1.cutoff
    rw [hclock]
    norm_num
  · rw [hclock,hr]
    simp only [mul_assoc, ← Real.rpow_add hL]
    norm_num [LEANJ4A.fittingFloor]
  · rw [hclock,hr]
    simp only [mul_assoc, ← Real.rpow_add hL]
    norm_num [LEANJ4A.preliminaryRadius, mul_assoc]

/-- The two band depths can be chosen prospectively. Only the inner
depth enters the normalized sampling error. -/
theorem eventual_exterior_band_depths {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let t := clock n
      let r := LEANI1.scale n
      let b := r*t^5
      let d := r*t^24
      ∃ N H : ℕ, b ≤ d ∧ d ≤ D ∧
        d ≤ FG_GWC2.dyad b N ∧ D ≤ FG_GWC2.dyad d H ∧ (N : ℝ) ≤ 3*t := by
  have hcount := eventual_parent_count (P := fun n => clock n ^ 19) (C := 1) (k := 19)
    (Eventually.of_forall fun n => by rw [one_mul])
  filter_upwards [hcount, clock_tendsto.eventually_ge_atTop (1 : ℝ),
    (scale_mul_clock_pow 24).eventually_le_const hD, eventually_gt_atTop (1 : ℕ)]
    with n hcount' ht hd hn
  dsimp only
  let t := clock n
  let r := LEANI1.scale n
  let b := r*t^5
  let d := r*t^24
  let N := Nat.clog 2 ⌈max (t^19) 1⌉₊
  have hnp : (1 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos
    (mul_pos (zero_lt_one.trans hnp) (Real.log_pos hnp)) _)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hb : 0 < b := by dsimp [b]; positivity
  have hd₀ : 0 < d := by dsimp [d]; positivity
  have heq : d = b*t^19 := by dsimp [b,d]; ring
  have hpow : t^(19:ℕ) ≤ (2:ℝ)^N := by
    have hnat₀ : ⌈max (t^(19:ℕ)) 1⌉₊ ≤ (2:ℕ)^N :=
      Nat.le_pow_clog (by decide : (1:ℕ) < 2) _
    have hnat : (⌈max (t^(19:ℕ)) 1⌉₊ : ℝ) ≤ (2:ℝ)^N := by
      exact_mod_cast hnat₀
    exact (le_max_left _ _).trans ((Nat.le_ceil _).trans hnat)
  obtain ⟨H,hH⟩ := pow_unbounded_of_one_lt (D/d) (by norm_num : (1:ℝ) < 2)
  refine ⟨N,H,?_,hd,?_,?_,?_⟩
  · change b ≤ d
    rw [heq]
    exact le_mul_of_one_le_right hb.le (one_le_pow₀ ht)
  · change d ≤ (2:ℝ)^N*b
    rw [heq, mul_comm b]
    exact mul_le_mul_of_nonneg_right hpow hb.le
  · exact (div_le_iff₀ hd₀).mp hH.le
  · have hnat : N ≤ ⌈clock n⌉₊ := Nat.succ_le_succ_iff.mp hcount'
    have hn' : (N : ℝ) ≤ (⌈clock n⌉₊ : ℝ) := by exact_mod_cast hnat
    have hceil := Nat.ceil_lt_add_one ht₀.le
    linarith only [hn', hceil, ht]

#print axioms fitting_radii_on_clock
#print axioms eventual_exterior_band_depths

/-- The total fit-free exception budget in the uniform prefix theorem
eventually fits any fixed positive probability allocation. -/
theorem eventual_sampling_budget {P : ℕ → ℝ} {C M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (hP : ∀ᶠ n in atTop, P n ≤ C*clock n^4) :
    ∀ᶠ n in atTop,
      let Q := Nat.clog 2 ⌈max (P n) 1⌉₊ + 1
      let r := LEANI1.scale n
      let b := LEANI1.cutoff (5/12) n
      let t := clock n
      ENNReal.ofReal (12 / ((n : ℝ)+1)^4) +
        (2*Q : ℕ) * ENNReal.ofReal (Real.exp (-t^3)) +
          ENNReal.ofReal ((Q : ℝ)*(4*n*M*r*b^2)/(Real.sqrt t)⁻¹) ≤ ENNReal.ofReal ε := by
  obtain ⟨hbern, hshort⟩ := growing_parent_budgets_vanish hM hP
  have hε' : 0 < ε/3 := by positivity
  filter_upwards [hbern.eventually_le_const hε', hshort.eventually_le_const hε',
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (36/ε)] with n hb hs hn
  dsimp only
  let Q := Nat.clog 2 ⌈max (P n) 1⌉₊ + 1
  have hrect : 12 / ((n : ℝ)+1)^4 ≤ ε/3 := by
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have h₁ : 1 ≤ (n : ℝ)+1 := by linarith
    have h₂ : (n : ℝ)+1 ≤ ((n : ℝ)+1)^4 := le_self_pow₀ h₁ (by norm_num)
    have hn' := (div_le_iff₀ hε).mp hn
    apply (div_le_iff₀ (by positivity : 0 < ((n : ℝ)+1)^4)).mpr
    nlinarith only [hn', mul_le_mul_of_nonneg_left h₂ hε.le,
      mul_nonneg hε.le (show 0 ≤ (1 : ℝ) by norm_num)]
  change ENNReal.ofReal (12 / ((n : ℝ)+1)^4) +
    ↑(2*Q : ℕ) * ENNReal.ofReal (Real.exp (-(clock n)^3)) + _ ≤ _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hb' : ((2*Q : ℕ) : ℝ)*Real.exp (-(clock n)^3) ≤ ε/3 := by
    push_cast
    exact hb
  calc
    _ ≤ ENNReal.ofReal (ε/3) + ENNReal.ofReal (ε/3) + ENNReal.ofReal (ε/3) :=
      add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hrect) (ENNReal.ofReal_le_ofReal hb'))
        (ENNReal.ofReal_le_ofReal hs)
    _ = _ := by
      rw [← ENNReal.ofReal_add hε'.le hε'.le, ← ENNReal.ofReal_add (by positivity) hε'.le]
      congr 1
      ring

#print axioms eventual_sampling_budget

/-- The terminal partner lattice covers the unit interval and has depth
bounded by a fixed multiple of log n. -/
theorem eventual_terminal_depth :
    ∀ᶠ n : ℕ in atTop, ∃ N : ℕ,
      1 < LEANI1.cutoff (5/12) n * (2 : ℝ)^N ∧
      (N : ℝ) ≤ (2/Real.log 2+1)*Real.log n := by
  filter_upwards [clock_tendsto.eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (1 : ℕ)]
    with n ht hn
  let L := Real.log (n : ℝ)
  let N := ⌈2*L/Real.log 2⌉₊
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans hn'
  have hL : 0 < L := Real.log_pos hn'
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hT,hb,_,_⟩ := fitting_radii_on_clock hn 0 0
  have hL₁ : 1 ≤ L := by
    change 1 ≤ Real.log (n : ℝ)
    rw [← hT]
    exact one_le_pow₀ ht
  have hsmall : (n : ℝ)*L ≤ (n : ℝ)^3 := by
    have hlog := Real.log_le_sub_one_of_pos hn₀
    have hsq : L ≤ (n : ℝ)^2 := by
      change L ≤ _
      dsimp [L]
      nlinarith only [hlog, sq_nonneg ((n:ℝ)-1), hn']
    calc
      _ ≤ (n : ℝ)*(n : ℝ)^2 := mul_le_mul_of_nonneg_left hsq hn₀.le
      _ = _ := by ring
  have hpow : (((n:ℝ)*L)^(1/3:ℝ)) ≤ n := by
    refine (Real.rpow_le_rpow (mul_nonneg hn₀.le hL.le) hsmall (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn₀.le]
    norm_num
  have hr : (n : ℝ)⁻¹ ≤ LEANI1.scale n :=
    inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hn₀ hL) _) hpow
  have hv : (n : ℝ)^2 ≤ (2 : ℝ)^N := by
    rw [← Real.rpow_natCast (2:ℝ) N, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    have h := Nat.le_ceil (2*L/Real.log 2)
    have hh := (div_le_iff₀ h₂).mp (show 2*L/Real.log 2 ≤ (N : ℝ) from h)
    calc
      _ = Real.exp (Real.log 2*(0:ℝ) + L*2) := by
        rw [mul_zero,zero_add, Real.exp_mul, Real.exp_log hn₀]
        exact (Real.rpow_two _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hh])
  have hN : (N : ℝ) ≤ (2/Real.log 2+1)*L := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2*L/Real.log 2 by positivity)
    change (N : ℝ) < 2*L/Real.log 2+1 at h
    calc
      _ ≤ 2*L/Real.log 2+1 := h.le
      _ ≤ _ := by linarith only [hL₁, show 2*L/Real.log 2 = (2/Real.log 2)*L by ring]
  have hbn : (n : ℝ)⁻¹ ≤ LEANI1.cutoff (5/12) n := by
    rw [hb]
    exact hr.trans (le_mul_of_one_le_right (le_trans (by positivity) hr) (one_le_pow₀ ht))
  refine ⟨N, ?_, hN⟩
  calc
    1 < (n : ℝ) := hn'
    _ = (n : ℝ)⁻¹ * (n : ℝ)^2 := by field_simp [hn₀.ne']; ring
    _ ≤ _ := mul_le_mul hbn hv (sq_nonneg _) (le_trans (inv_nonneg.mpr hn₀.le) hbn)

#print axioms eventual_terminal_depth

end
end GW.LEANUNIF
