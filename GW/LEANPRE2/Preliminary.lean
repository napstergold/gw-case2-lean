import GW.LEANHALV2.Population
import GW.LEANINT9.Main

/-! Normalize the exterior costs on the current halving ball. -/

open Filter MeasureTheory Set
open scoped Topology

namespace GW.LEANPRE2

open LEANJ4A LEANFBALL2

/-- The cubic floor controls both centered terms. The same bound works
for the near and coarse zones since each cutoff exceeds its error radius. -/
private theorem centered_cost_le {N Δ L a e M v : ℝ}
    (hN : 0 < N) (hΔ : 0 < Δ) (hL : 0 < L) (hM : 0 ≤ M)
    (hv : 0 < v) (ha : Δ*v ≤ a) (he : e ≤ a)
    (hc : 1 ≤ N*Δ^3) :
    11*Real.sqrt ((20*L)*e*N*(10*M*Δ)/a)+18*(20*L)/a ≤
      (11*Real.sqrt (200*M/L)+360/v)*(N*Δ^2*L) := by
  have ha₀ : 0 < a := (mul_pos hΔ hv).trans_le ha
  let T := N*Δ^2*L
  have hT : 0 < T := by dsimp [T]; positivity
  have hs : (20*L)*e*N*(10*M*Δ)/a ≤ (200*M/L)*T^2 := by
    calc
      _ = (200*M*(N*Δ*L))*(e/a) := by ring
      _ ≤ (200*M*(N*Δ*L))*1 :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ ha₀).mpr (by simpa using he)) (by positivity)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ 200*M*(N*Δ*L) by positivity)
        dsimp [T]
        calc
          _ ≤ (200*M*(N*Δ*L))*(N*Δ^3) := hh
          _ = _ := by field_simp; ring
  have hr := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul (by positivity : 0 ≤ 200*M/L), Real.sqrt_sq hT.le] at hr
  have hl : 18*(20*L)/a ≤ (360/v)*T := by
    have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ N*Δ^2*L by positivity)
    have hh' := mul_le_mul_of_nonneg_left hc (show 0 ≤ v*L by positivity)
    apply (div_le_iff₀ ha₀).mpr
    rw [show (360/v)*T*a = (360*(T*a))/v by ring]
    apply (le_div_iff₀ hv).mpr
    dsimp [T]
    nlinarith only [hh, hh']
  change _ ≤ _ * T
  linarith only [mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 11), hl,
    show (11 * Real.sqrt (200*M/L) + 360/v) * T =
      11*(Real.sqrt (200*M/L)*T)+(360/v)*T by ring]

private theorem population_cost_le {Δ a e M len : ℝ}
    (hΔ : 0 < Δ) (ha : 0 < a) (hM : 0 ≤ M) (he : Δ ≤ e)
    (hlen : 0 ≤ len) (hlen' : len ≤ 4*Δ) (he2 : e^2/a ≤ Δ) :
    2*(12*e*(3*Δ+e)*(3*M*len)/a)+2*len*((M+M)*(3*Δ)*e/a) ≤
      (1200*M)*Δ^2 := by
  have he₀ : 0 ≤ e := hΔ.le.trans he
  have hs := mul_le_mul_of_nonneg_left he (show 0 ≤ e by positivity)
  have hq : e*(3*Δ+e)/a ≤ 4*Δ := by
    calc
      _ ≤ (4*e^2)/a := div_le_div_of_nonneg_right (by nlinarith only [hs]) ha.le
      _ = 4*(e^2/a) := by ring
      _ ≤ _ := by linarith
  have hp : Δ*e/a ≤ Δ := (div_le_div_of_nonneg_right (by nlinarith only [hs]) ha.le).trans he2
  calc
    _ = (72*M*len)*(e*(3*Δ+e)/a)+(12*M*len)*(Δ*e/a) := by ring
    _ ≤ (72*M*len)*(4*Δ)+(12*M*len)*Δ := add_le_add
      (mul_le_mul_of_nonneg_left hq (by positivity)) (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = (300*M*Δ)*len := by ring
    _ ≤ (300*M*Δ)*(4*Δ) := mul_le_mul_of_nonneg_left hlen' (by positivity)
    _ = _ := by ring

private theorem far_cost_le {N Δ L D M E R : ℝ}
    (hN : 0 < N) (hΔ : 0 < Δ) (hL : 0 < L) (hD : 0 < D)
    (hE : 0 ≤ E) (hR : E ≤ R*(Δ*L))
    (hc : 1 ≤ N*Δ^3) :
    let ℓ := Real.sqrt (4*M)*(13*Δ/4)*E
    ((7*D/8)^2)⁻¹*(2*Real.sqrt ((20*L)*(N*ℓ))+5*(20*L)+N*ℓ) ≤
      ((7*D/8)^2)⁻¹*(120*Δ+(13/2)*Real.sqrt (4*M)*R)*(N*Δ^2*L) := by
  intro ℓ
  have hs := FG_GWC4.two_sqrt_le (U := 20*L) (p := N*ℓ) (c := 1)
    (by positivity) (by dsimp [ℓ]; positivity) (by norm_num)
  simp only [one_mul, div_one] at hs
  have hE' := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2*N*Real.sqrt (4*M)*(13*Δ/4) by positivity)
  have hclock := mul_le_mul_of_nonneg_left hc (show 0 ≤ 120*L by positivity)
  calc
    _ ≤ ((7*D/8)^2)⁻¹*(120*L+2*N*ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs]) (by positivity)
    _ ≤ ((7*D/8)^2)⁻¹*((120*Δ+(13/2)*Real.sqrt (4*M)*R)*(N*Δ^2*L)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [ℓ]
      nlinarith only [hE', hclock]
    _ = _ := by ring

/-- The weighted fitting radius is negligible relative to the
logarithmic drift scale, uniformly down to the fitting floor. -/
theorem preliminary_energy_normalized {B K : ℝ} (hB : 0 ≤ B) (hK : 1 ≤ K)
    {n : ℕ} (hn : 0 < (n:ℝ)) (hL : 0 < Real.log n) {Δ : ℝ}
    (hΔ : fittingFloor K n ≤ Δ) :
    preliminaryRadius B n ≤ (B*(Real.log n)^(-5/6:ℝ))*(Δ*Real.log n) := by
  have hbase : (n:ℝ)^(-(1/3):ℝ) ≤ Δ :=
    (le_mul_of_one_le_left (Real.rpow_nonneg hn.le _) hK).trans hΔ
  rw [preliminaryRadius]
  have hp : (Real.log n)^(1/6:ℝ) = (Real.log n)^(-5/6:ℝ)*Real.log n := by
    calc
      _ = (Real.log n)^((-5/6:ℝ)+1) := by norm_num
      _ = _ := by rw [Real.rpow_add hL,Real.rpow_one]
  rw [hp]
  calc
    _ = (B*(Real.log n)^(-5/6:ℝ)*Real.log n)*((n:ℝ)^(-(1/3):ℝ)) := by ring
    _ ≤ (B*(Real.log n)^(-5/6:ℝ)*Real.log n)*Δ :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = _ := by ring

/-- All unsigned costs, together with a signed tilt budget of size
`η Δ log n / 8`, fit inside `η n Δ² log(n+1)` uniformly on the halving
lattice. No enlarged cubic floor is needed for these costs. -/
theorem eventual_preliminary_costs {r D M B K η : ℝ}
    (hr : 0 < r) (hD : 0 < D) (hM : 0 ≤ M) (hB : 0 ≤ B) (hK : 1 ≤ K) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ Δ ∈ Icc (fittingFloor K n) (coarseRadius n),
      ∀ len ∈ Icc 0 (4*Δ), ∀ τ ≤ (η/8)*Δ*Real.log n,
        let L := Real.log ((n:ℝ)+1)
        let U := 20*L
        let b := Δ*Real.log n^(2/5:ℝ)
        let d := halvingBuffer r n
        let e := coarseRadius n
        let pop a z := 2*(12*z*(3*Δ+z)*(3*M*len)/a)+2*len*((M+M)*(3*Δ)*z/a)
        let ℓ := Real.sqrt (4*M)*(13*Δ/4)*preliminaryRadius B n
        let far := ((7*D/8)^2)⁻¹*(2*Real.sqrt (U*(n*ℓ))+5*U+n*ℓ)
        let centered a z := 11*Real.sqrt (U*z*n*(10*M*Δ)/a)+18*U/a
        n*(len*τ+pop b Δ+pop d e)+2*far+2*centered b Δ+2*centered d e ≤
          η*((n:ℝ)*Δ^2*L) := by
  let L₀ (n : ℕ) := Real.log (n:ℝ)
  let L (n : ℕ) := Real.log ((n:ℝ)+1)
  let v (n : ℕ) := L₀ n^(2/5:ℝ)
  let R (n : ℕ) := B*(L₀ n)^(-5/6:ℝ)
  let A := ((7*D/8)^2)⁻¹
  let C (n : ℕ) := 2400*M/L n+2*A*(120*coarseRadius n+(13/2)*Real.sqrt (4*M)*R n)
      +4*(11*Real.sqrt (200*M/L n)+360/v n)
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hlog' : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 hnat)
  have hv : Tendsto v atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/5)).comp hlog
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa only [R,L₀,Function.comp_apply,mul_zero, neg_div] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/6)).comp hlog).const_mul B)
  have hc : Tendsto coarseRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp hnat
  have hC : Tendsto C atTop (𝓝 0) := by
    have hp (a : ℝ) : Tendsto (fun n => a/L n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp hlog').const_mul a
    have hf := ((hc.const_mul 120).add (hR.const_mul ((13/2)*Real.sqrt (4*M)))).const_mul (2*A)
    have hz := (Real.continuous_sqrt.continuousAt.tendsto.comp (hp (200*M))).const_mul 11
    have hv' := (tendsto_inv_atTop_zero.comp hv).const_mul 360
    simpa only [C, Function.comp_apply, div_eq_mul_inv, mul_zero, add_zero, Real.sqrt_zero]
      using ((hp (2400*M)).add hf).add ((hz.add hv').const_mul 4)
  have hraw := hnat.eventually (LEANANN3.manuscript_scales_eventually (c := r/32) (by positivity))
  have hbuffers := LEANTERM.eventual_terminal_buffers hr hD (show (0:ℝ) < 2/5 by norm_num)
  filter_upwards [hraw, hbuffers,
    hC.eventually_le_const (show 0 < η/2 by positivity)] with n hraw hbuffers hbound
  intro Δ hΔ len hlen τ hτ
  obtain ⟨hN,hL₀,_,_,heD,_,_,he2⟩ := hraw
  let d := halvingBuffer r n
  let b := Δ*v n
  let e := coarseRadius n
  let T := (n:ℝ)*Δ^2*L n
  have hd : d = (r/32)/L₀ n := by dsimp [d,halvingBuffer,L₀]; ring
  have he : e = (n:ℝ)^(-1/5:ℝ) := by simp [e,coarseRadius,neg_div]
  have hlog₀ : 0 < L₀ n := zero_lt_one.trans_le hL₀
  have hlogle : L₀ n ≤ L n := Real.log_le_log hN (by linarith)
  have hlogP : 0 < L n := hlog₀.trans_le hlogle
  have hfit : LEANANCH.fitScale n ≤ Δ :=
    (le_mul_of_one_le_left (show 0 ≤ LEANANCH.fitScale n by exact Real.rpow_nonneg hN.le _) hK).trans (by simpa only [fittingFloor,LEANANCH.fitScale,neg_div] using hΔ.1)
  have hfit₀ : 0 < LEANANCH.fitScale n := Real.rpow_pos_of_pos hN _
  have hpos := hfit₀.trans_le hfit
  have hv₁ : 1 ≤ v n := Real.one_le_rpow hL₀ (by norm_num)
  have hv₀ : 0 < v n := zero_lt_one.trans_le hv₁
  have hb : 0 < b := mul_pos hpos hv₀
  have hΔb : Δ ≤ b := le_mul_of_one_le_right hpos.le hv₁
  have hd₀ : 0 < d := by rw [hd]; positivity
  have hcube : 1 ≤ (n:ℝ)*Δ^3 :=
    (one_le_pow₀ hK).trans (cubic_floor_of_fittingFloor (Nat.cast_pos.mp hN)
      (zero_le_one.trans hK) hΔ.1)
  have hbd : b ≤ d := (hbuffers Δ ⟨hpos,hΔ.2⟩).2.1
  have he2' : e^2/d ≤ Δ := by
    rw [he,hd]
    have hnonneg : 0 ≤ ((n:ℝ)^(-1/5:ℝ))^2/((r/32)/L₀ n) := by positivity
    have h := he2.trans hfit
    rw [mul_div_assoc] at h
    linarith only [h, hnonneg]
  have hcenter₁ := centered_cost_le hN hpos hlogP hM hv₀ (le_refl b) hΔb hcube
  have hed : e ≤ d := by
    rw [he,hd]
    have hh : 0 ≤ (n:ℝ)^(-1/5:ℝ) := by positivity
    linarith only [heD,hh]
  have hcenter₂ := centered_cost_le hN hpos hlogP hM hv₀ hbd hed hcube
  have hpop₁ := population_cost_le hpos hb hM (le_refl Δ) hlen.1 hlen.2
    ((div_le_iff₀ hb).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hΔb hpos.le]))
  have hpop₂ := population_cost_le hpos hd₀ hM hΔ.2 hlen.1 hlen.2 he2'
  have hfar := far_cost_le (M := M) hN hpos hlogP hD
    (show 0 ≤ preliminaryRadius B n by unfold preliminaryRadius; positivity)
    ((preliminary_energy_normalized hB hK hN hlog₀ hΔ.1).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogle hpos.le)
        (show 0 ≤ R n by dsimp [R]; positivity))) hcube
  have ht : len*τ ≤ (η/2)*(Δ^2*L n) := by
    calc
      _ ≤ len*((η/8)*Δ*L₀ n) := mul_le_mul_of_nonneg_left hτ hlen.1
      _ ≤ (4*Δ)*((η/8)*Δ*L₀ n) := mul_le_mul_of_nonneg_right hlen.2 (by positivity)
      _ ≤ (4*Δ)*((η/8)*Δ*L n) := by
        gcongr
      _ = _ := by ring
  have hmean := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht hpop₁) hpop₂) hN.le
  have hsum := mul_le_mul_of_nonneg_right hbound (show 0 ≤ T by dsimp [T]; positivity)
  have hpop_eq : (2400*M/L n)*T = (n:ℝ)*(2*((1200*M)*Δ^2)) := by
    dsimp [T]
    field_simp
    ring
  dsimp only at hfar ⊢
  have hfar' : _ ≤ A*(120*e+(13/2)*Real.sqrt (4*M)*R n)*T := hfar.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hΔ.2 (by norm_num : 0 ≤ (120:ℝ))) _)
        (show 0 ≤ A by positivity))
      (show 0 ≤ T by dsimp [T]; positivity))
  change (n:ℝ)*(len*τ+_+_)+2*_+2*_+2*_ ≤ η*T
  dsimp [C] at hsum
  rw [add_mul,add_mul,hpop_eq] at hsum
  dsimp [A,R,e,v,d,b,T,L₀,L] at hmean hfar' hcenter₁ hcenter₂ hsum ⊢
  nlinarith only [hmean,hfar',hcenter₁,hcenter₂,hsum]

#print axioms centered_cost_le
#print axioms population_cost_le
#print axioms far_cost_le
#print axioms preliminary_energy_normalized
#print axioms eventual_preliminary_costs

end GW.LEANPRE2
