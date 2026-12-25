import GW.LEANANCH.Scales
import GW.LEANFBALL2.Scales
import GW.LEANHALV.Scales

/-! Uniform absorption of the fitted-exterior costs during preliminary halving. -/

open Filter Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANANCH (fitScale)
open LEANJ4A (coarseRadius preliminaryRadius)

private theorem scaled_sqrt_le {X T a : ℝ} (hT : 0 ≤ T)
    (h : X ≤ a*T^2) : Real.sqrt X ≤ Real.sqrt a*T := by
  calc
    Real.sqrt X ≤ Real.sqrt (a*T^2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt a*T := by rw [Real.sqrt_mul' _ (sq_nonneg T), Real.sqrt_sq hT]

private theorem band_population_rate {n Δ len e a M L G A : ℝ}
    (hn : 0 ≤ n) (hΔ : 0 < Δ) (hlen₁ : len ≤ 4*Δ)
    (he : 0 ≤ e) (ha : 0 < a) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (h : e*(Δ+e) ≤ A*(Δ*a*G)) :
    n*(2*(12*e*(3*Δ+e)*(3*M*len)/a)+2*len*((L+M)*(3*Δ)*e/a)) ≤
      (864*M+24*(L+M))*A*(n*Δ^2*G) := by
  have h₁ : e*(3*Δ+e) ≤ 3*(e*(Δ+e)) := by nlinarith only [sq_nonneg e]
  have h₂ : Δ*e ≤ e*(Δ+e) := by nlinarith only [sq_nonneg e]
  have h₃ : e*(3*Δ+e)/a ≤ 3*A*(Δ*G) := by
    apply (div_le_iff₀ ha).2
    linarith only [h₁,mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3),
      show 3*A*(Δ*G)*a = 3*(A*(Δ*a*G)) by ring]
  have h₄ : Δ*e/a ≤ A*(Δ*G) := by
    apply (div_le_iff₀ ha).2
    linarith only [h₂,h,show A*(Δ*G)*a = A*(Δ*a*G) by ring]
  have h₅ := mul_le_mul hlen₁ h₃ (by positivity : 0 ≤ e*(3*Δ+e)/a) (by positivity : 0 ≤ 4*Δ)
  have h₆ := mul_le_mul hlen₁ h₄ (by positivity : 0 ≤ Δ*e/a) (by positivity : 0 ≤ 4*Δ)
  have h₇ := mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ n*72*M)
  have h₈ := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ n*6*(L+M))
  convert add_le_add h₇ h₈ using 1 <;> ring

private theorem band_centered_rate {n Δ e a M G A B : ℝ}
    (hn : 0 ≤ n) (hΔ : 0 < Δ) (ha : 0 < a) (hM : 0 ≤ M) (hG : 0 < G)
    (hT : 0 ≤ n*Δ^2*G)
    (hA : e ≤ A*(a*(n*Δ^3)*G))
    (hB : 1 ≤ B*(a*n*Δ^2)) :
    11*Real.sqrt ((20*G)*e*n*(10*M*Δ)/a)+18*(20*G)/a ≤
      (11*Real.sqrt (200*M*A)+360*B)*(n*Δ^2*G) := by
  have h₁ : (20*G)*e*n*(10*M*Δ)/a ≤ (200*M*A)*(n*Δ^2*G)^2 := by
    apply (div_le_iff₀ ha).2
    convert mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 200*G*n*M*Δ) using 1 <;> ring
  have h₂ : 18*(20*G)/a ≤ 360*B*(n*Δ^2*G) := by
    apply (div_le_iff₀ ha).2
    convert mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 360*G) using 1 <;> ring
  have h₃ := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt h₁) (by norm_num : (0:ℝ) ≤ 11)
  rw [Real.sqrt_mul' _ (sq_nonneg (n*Δ^2*G)), Real.sqrt_sq hT] at h₃
  nlinarith only [h₂,h₃]

private theorem far_exterior_rate {n Δ E M G C D A B Q : ℝ}
    (hn : 0 ≤ n) (hΔ : 0 < Δ) (hM : 0 ≤ M) (hG : 0 < G)
    (hC : 0 ≤ C) (hE : E ≤ A*(Δ*G))
    (hB : 1 ≤ B*(n*Δ^3*G)) (hQ : 1 ≤ Q*(n*Δ^2)) :
    ((7*D/8)^2)⁻¹*(n*(C*(2*Δ)*E) +
      8*(2*Real.sqrt (n*((3*M)*(8*Δ))*(20*G))+5*(20*G))) ≤
      ((7*D/8)^2)⁻¹*(2*C*A+16*Real.sqrt (480*M*B)+800*Q)*(n*Δ^2*G) := by
  have hT : 0 ≤ n*Δ^2*G := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ n*C*(2*Δ))
  have h₂ : n*((3*M)*(8*Δ))*(20*G) ≤ (480*M*B)*(n*Δ^2*G)^2 := by
    convert mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 480*M*n*Δ*G) using 1 <;> ring
  have h₃ := mul_le_mul_of_nonneg_left
    (scaled_sqrt_le hT h₂) (by norm_num : (0:ℝ) ≤ 16)
  have h₄ := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 800*G)
  have h₅ : n*(C*(2*Δ)*E)+8*(2*Real.sqrt (n*((3*M)*(8*Δ))*(20*G))+5*(20*G)) ≤
      (2*C*A+16*Real.sqrt (480*M*B)+800*Q)*(n*Δ^2*G) := by
    linarith only [h₁,h₃,h₄]
  convert mul_le_mul_of_nonneg_left h₅ (inv_nonneg.mpr (sq_nonneg (7*D/8))) using 1; ring


set_option maxHeartbeats 900000 in
/-- All explicit costs in the one-sided exterior bound are uniformly small
above the cubic floor. The signed tilt can spend half of the budget. -/
theorem mixed_preliminary_exterior_budget_eventually {g D B C M L ε : ℝ}
    (hg : 0 < g) (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ Δ ∈ Icc (fitScale n) (coarseRadius n),
      ∀ E ≤ preliminaryRadius B n, ∀ len ∈ Icc (0:ℝ) (4*Δ),
      ∀ τ ≤ ε/8*(Δ*Real.log n),
      let U := 20*Real.log ((n:ℝ)+1)
      let b := Δ*Real.log n^(2/5:ℝ)
      let d := g/Real.log n
      let pop a e := 2*(12*e*(3*Δ+e)*(3*M*len)/a)+2*len*((L+M)*(3*Δ)*e/a)
      let far := ((7*D/8)^2)⁻¹*(n*(C*(2*Δ)*E) + 8*(2*Real.sqrt (n*((3*M)*(8*Δ))*U)+5*U))
      let centered a e := 11*Real.sqrt (U*e*n*(10*M*Δ)/a)+18*U/a
      n*(len*τ+pop b Δ+pop d (coarseRadius n))+2*far+
        2*centered b Δ+2*centered d (coarseRadius n) ≤ ε*((n:ℝ)*Δ^2*Real.log ((n:ℝ)+1)) := by
  let Q (x : ℝ) := x^(-(1/5):ℝ)
  let lg := Real.log
  let P (x : ℝ) := (864*M+24*(L+M))*(2/(lg x)+(Q x+x^(-1/15:ℝ))/g)
  let A (x : ℝ) := 2*((7*D/8)^2)⁻¹*(2*C*(B*((lg x)^(-5/6:ℝ)))+
    16*Real.sqrt (480*M*(lg x)⁻¹)+800*Q x)
  let S (x : ℝ) := 2*(11*Real.sqrt (200*M*(lg x)⁻¹)+360*(lg x)^(-2/5:ℝ))+
    2*(11*Real.sqrt (200*M*(Q x/g))+360*(Q x*lg x/g))
  have hlog := Real.tendsto_log_atTop
  have hi : Tendsto (fun x : ℝ => (lg x)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hlog
  have hq : Tendsto Q atTop (𝓝 0) := by
    simpa only [Q, neg_div] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5))
  have hq' : Tendsto (fun x : ℝ => x^(-1/15:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/15))
  have hqlog : Tendsto (fun x : ℝ => Q x*lg x) atTop (𝓝 0) := by
    simpa only [Q, lg, Real.rpow_one] using
      (LeanHalv.power_log_vanishes (by norm_num : (-(1/5):ℝ) < 0) 1)
  have ha : Tendsto (fun x : ℝ => (lg x)^(-5/6:ℝ)) atTop (𝓝 0) :=
    LeanHalv.log_power_vanishes (by norm_num)
  have hb : Tendsto (fun x : ℝ => (lg x)^(-2/5:ℝ)) atTop (𝓝 0) :=
    LeanHalv.log_power_vanishes (by norm_num)
  have sqrt_zero {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun x => Real.sqrt (f x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hf
  have hp : Tendsto P atTop (𝓝 0) := by
    simpa only [P, div_eq_mul_inv, mul_zero, zero_mul, add_zero] using
      (((hi.const_mul 2).add (((hq.add hq').mul_const g⁻¹))).const_mul (864*M+24*(L+M)))
  have hf : Tendsto A atTop (𝓝 0) := by
    simp only [A]
    have h := ((ha.const_mul B).const_mul (2*C)).add ((sqrt_zero (by
      simpa only [mul_zero] using hi.const_mul (480*M))).const_mul 16)
    simpa only [mul_zero, zero_add, add_zero] using (h.add (hq.const_mul 800)).const_mul (2*((7*D/8)^2)⁻¹)
  have hs : Tendsto S atTop (𝓝 0) := by
    have h₁ : Tendsto (fun x : ℝ => Real.sqrt (200*M*(lg x)⁻¹)) atTop (𝓝 0) :=
      sqrt_zero (by simpa only [mul_zero] using hi.const_mul (200*M))
    have h₂ : Tendsto (fun x : ℝ => Real.sqrt (200*M*(Q x/g))) atTop (𝓝 0) :=
      sqrt_zero (by simpa only [div_eq_mul_inv, zero_mul, mul_zero] using
        (hq.mul_const g⁻¹).const_mul (200*M))
    simpa only [S, div_eq_mul_inv, mul_zero, zero_mul, add_zero] using
      ((((h₁.const_mul 11).add (hb.const_mul 360)).const_mul 2).add
        (((h₂.const_mul 11).add ((hqlog.mul_const g⁻¹).const_mul 360)).const_mul 2))
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsmall : Tendsto (fun x => P x + A x + S x) atTop (𝓝 0) := by
    simpa only [add_zero] using (hp.add hf).add hs
  filter_upwards [eventually_gt_atTop (1:ℕ), (hlog.comp hNat).eventually_ge_atTop 1,
    (hsmall.comp hNat).eventually_le_const (half_pos hε)] with n hn hlg hsmall
  rintro Δ ⟨hΔmin,hΔmax⟩ E hE len ⟨hlen,hlen'⟩ τ hτ
  intro U b d pop far centered
  let G := Real.log ((n:ℝ)+1)
  let l := lg n
  let m := coarseRadius n
  let T := (n:ℝ)*Δ^2*G
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlg₀ : 0 < l := zero_lt_one.trans_le hlg
  have hlogle : l ≤ G := Real.log_le_log hn₀ (by linarith)
  have hG : 0 < G := hlg₀.trans_le hlogle
  have hΔ : 0 < Δ := (Real.rpow_pos_of_pos hn₀ _).trans_le hΔmin
  have hm : 0 < m := hΔ.trans_le hΔmax
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hd : 0 < d := div_pos hg hlg₀
  have hbΔ : Δ ≤ b := le_mul_of_one_le_right hΔ.le (Real.one_le_rpow hlg (by norm_num))
  have hb₀ := hΔ.trans_le hbΔ
  have hcube : 1 ≤ (n:ℝ)*Δ^3 := by
    have h := LEANFBALL2.cubic_floor_of_fittingFloor (Nat.cast_pos.mp hn₀)
      (by norm_num : (0:ℝ) ≤ 1) (Δ := Δ) (by norm_num [LEANJ4A.fittingFloor,fitScale] at hΔmin ⊢; exact hΔmin)
    simpa using h
  have hm₂ : m^2 ≤ Δ*(n:ℝ)^(-1/15:ℝ) := by
    have heq : m^2 = fitScale n*(n:ℝ)^(-1/15:ℝ) := by
      dsimp [m]
      rw [coarseRadius, fitScale, ← Real.rpow_add hn₀, ← Real.rpow_natCast, ← Real.rpow_mul hn₀.le]
      norm_num
    exact heq.le.trans (mul_le_mul_of_nonneg_right hΔmin (by positivity))
  have hdG : g ≤ d*G := by
    calc
      g = d*l := by dsimp [d,l,lg]; field_simp
      _ ≤ d*G := mul_le_mul_of_nonneg_left hlogle hd.le
  have hnearG : 1 ≤ l⁻¹*G := by
    simpa only [inv_mul_cancel₀ hlg₀.ne'] using mul_le_mul_of_nonneg_left hlogle (inv_nonneg.mpr hlg₀.le)
  have hBM : 1 ≤ m*((n:ℝ)*Δ^2) := by
    have h := mul_le_mul_of_nonneg_left hΔmax (by positivity : 0 ≤ (n:ℝ)*Δ^2)
    linarith only [hcube,h,show (n:ℝ)*Δ^2*Δ = (n:ℝ)*Δ^3 by ring,
      show m*((n:ℝ)*Δ^2) = (n:ℝ)*Δ^2*m by ring]
  have hFG : 1 ≤ l⁻¹*((n:ℝ)*Δ^3*G) := by
    convert (mul_le_mul hcube hnearG (by positivity : 0 ≤ (1:ℝ)) (by positivity : 0 ≤ (n:ℝ)*Δ^3)) using 1 <;> ring
  have hdn : m ≤ (m/g)*(d*((n:ℝ)*Δ^3)*G) := by
    have h := mul_le_mul hcube hdG hg.le (by positivity : 0 ≤ (n:ℝ)*Δ^3)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ m/g)
    have hcancel : m/g*(1*g) = m := by field_simp
    rw [hcancel] at h'
    convert h' using 1; ring
  have hlogb : (lg (n:ℝ))^(-2/5:ℝ)*b = Δ := by
    dsimp only [b]
    change l^(-2/5:ℝ)*(Δ*l^(2/5:ℝ)) = Δ
    rw [mul_left_comm, ← Real.rpow_add hlg₀]
    norm_num
  have hdb : m*l/g*d = m := by
    change m*l/g*(g/l) = m
    field_simp
  have hNpop : n*pop b Δ ≤ (864*M+24*(L+M))*(2/l)*T := by
    apply band_population_rate hn₀.le hΔ hlen' hΔ.le hb₀ hM hL
    have h := mul_le_mul hbΔ hlogle hlg₀.le hb₀.le
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/l*Δ)
    have heq : 2/l*Δ*(Δ*l) = Δ*(Δ+Δ) := by field_simp; ring
    linarith only [h',heq,show 2/l*(Δ*b*G) = 2/l*Δ*(b*G) by ring]
  have hMpop : n*pop d m ≤ (864*M+24*(L+M))*((m+(n:ℝ)^(-1/15:ℝ))/g)*T := by
    apply band_population_rate hn₀.le hΔ hlen' hm.le hd hM hL
    have h := mul_le_mul_of_nonneg_left hdG
      (by positivity : 0 ≤ ((m+(n:ℝ)^(-1/15:ℝ))/g)*Δ)
    have heq : ((m+(n:ℝ)^(-1/15:ℝ))/g)*Δ*g = (m+(n:ℝ)^(-1/15:ℝ))*Δ := by field_simp
    linarith only [h,heq,hm₂,show m*(Δ+m) = m*Δ+m^2 by ring,
      show (m+(n:ℝ)^(-1/15:ℝ))/g*(Δ*d*G) = (m+(n:ℝ)^(-1/15:ℝ))/g*Δ*(d*G) by ring]
  have hNcenter : centered b Δ ≤ (11*Real.sqrt (200*M*l⁻¹)+360*l^(-2/5:ℝ))*T := by
    apply band_centered_rate hn₀.le hΔ hb₀ hM hG hT
    · calc
        Δ ≤ b*1 := by rwa [mul_one]
        _ ≤ b*(l⁻¹*((n:ℝ)*Δ^3*G)) := mul_le_mul_of_nonneg_left hFG hb₀.le
        _ = l⁻¹*(b*((n:ℝ)*Δ^3)*G) := by ring
    · calc
        1 ≤ (n:ℝ)*Δ^3 := hcube
        _ = l^(-2/5:ℝ)*(b*n*Δ^2) := by rw [show l^(-2/5:ℝ)*(b*n*Δ^2) =
          (l^(-2/5:ℝ)*b)*n*Δ^2 by ring, hlogb]; ring
  have hMcenter : centered d m ≤ (11*Real.sqrt (200*M*(m/g))+360*(m*l/g))*T := by
    apply band_centered_rate hn₀.le hΔ hd hM hG hT hdn
    simpa only [← mul_assoc, hdb] using hBM
  have hE' : E ≤ (B*l^(-5/6:ℝ))*(Δ*G) := by
    have heq : preliminaryRadius B n = B*l^(-5/6:ℝ)*(fitScale n*l) := by
      have hpow : l^(-5/6:ℝ)*l = l^(1/6:ℝ) := by
        rw [show l^(-5/6:ℝ)*l = l^(-5/6:ℝ)*l^(1:ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hlg₀]
        norm_num
      change B*(n:ℝ)^(-(1/3):ℝ)*l^(1/6:ℝ) = B*l^(-5/6:ℝ)*(fitScale n*l)
      calc
        _ = B*fitScale n*(l^(-5/6:ℝ)*l) := by rw [hpow, fitScale, neg_div]
        _ = _ := by ring
    exact hE.trans (heq.le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hΔmin hlogle hlg₀.le hΔ.le) (by positivity)))
  have hFar : far ≤ ((7*D/8)^2)⁻¹*(2*C*(B*l^(-5/6:ℝ))+
        16*Real.sqrt (480*M*l⁻¹)+800*m)*T :=
    far_exterior_rate hn₀.le hΔ hM hG hC hE' hFG hBM
  have hTilt : n*(len*τ) ≤ ε/2*T := by
    have h := mul_le_mul_of_nonneg_left hτ hlen
    have h' := mul_le_mul hlen' hlogle hlg₀.le (by positivity : 0 ≤ 4*Δ)
    have h'' := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ ε/8*Δ)
    have hle : len*τ ≤ ε/2*(Δ^2*G) := by linarith only [h,h'']
    simpa only [T] using (show (n:ℝ)*(len*τ) ≤ ε/2*((n:ℝ)*Δ^2*G) by
      linarith only [mul_le_mul_of_nonneg_left hle hn₀.le])
  have hrate := mul_le_mul_of_nonneg_right hsmall hT
  change (P n+A n+S n)*T ≤ ε/2*T at hrate
  have hparts := add_le_add (add_le_add hTilt (add_le_add hNpop hMpop))
    (add_le_add (mul_le_mul_of_nonneg_left hFar (by norm_num : (0:ℝ) ≤ 2))
      (add_le_add (mul_le_mul_of_nonneg_left hNcenter (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hMcenter (by norm_num : (0:ℝ) ≤ 2))))
  change _ ≤ ε*T
  calc
    _ ≤ ε/2*T+(P n+A n+S n)*T := by
      convert hparts using 1
      · ring
      · dsimp only [P,A,S,Q,m,l,lg,coarseRadius]
        ring
    _ ≤ ε/2*T+ε/2*T := add_le_add_left hrate _
    _ = ε*T := by ring

#print axioms mixed_preliminary_exterior_budget_eventually

end GW.LEANFULLA
