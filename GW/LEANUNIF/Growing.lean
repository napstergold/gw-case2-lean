import GW.LEANUNIF.Slab
import GW.LEANUNIF.Terminal

/-! The right-crossing handoff uses the same uniform score on the concrete
window, then applies the oracle and terminal bounds to the same sample. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace GW.LEANUNIF

open LEANG1 LEANMIX LEANPEEL2 LEANK1 LEANJ5B LEANTERM LEANFBALL
open private clock_tendsto scale_mul_clock_pow from GW.LEANUNIF.Scales

noncomputable section

private theorem midpoint_bound {y b x : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    |midpointLevel y b x t-y| ≤ b/2 := by
  unfold midpointLevel
  apply abs_le.mpr
  constructor
  · linarith [le_max_left (y-b/2) (min (y+b/2) ((x+t)/2))]
  · linarith [max_le (show y-b/2 ≤ y+b/2 by linarith) (min_le_left (y+b/2) ((x+t)/2))]

private theorem midpoint_monotone (y b x : ℝ) : Monotone (midpointLevel y b x) := by
  intro l u hlu
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

/-- The narrow clipping used for the centered estimate and the wider
oracle clipping agree at every real cut in the comparison window. -/
theorem exterior_midpoint_clipping {n : ℕ} (row : Sample n) (F : ℝ → ℝ)
    {l u v y b a x : ℝ} (hvu : v ≤ u)
    (hA : a ≤ b/2) (hx : |x-y| ≤ a)
    (hS : ∀ t ∈ Icc l u, |t-y| ≤ a) :
    exteriorCorrection row F (midpointLevel y (2*a) x) (Ioc l v) y b =
      exteriorCorrection row F (midpointLevel y b x) (Ioc l v) y b := by
  apply exteriorCorrection_congr_on_prefix
  intro t ht
  have h := hS t ⟨ht.1.le,ht.2.trans hvu⟩
  rw [midpointLevel_eq (by linarith) (by linarith),
    midpointLevel_eq (hx.trans hA) (h.trans hA)]

/-- The explicit terminal mean is bounded uniformly in the window
parameter when the numerical clock, lattice and clipping conditions
are met. No fit enters this bound. -/
theorem terminal_budget_le_constant {n r t L M D q N N₀ p C l x : ℝ}
    (hL : 1 ≤ L) (ht : 1 ≤ t) (hr : 0 < r) (hn : 0 ≤ n)
    (hM : 0 ≤ M) (hD : 0 < D) (hq : 0 < q) (hN : 0 ≤ N₀)
    (hP : 0 ≤ p) (hPC : p ≤ C*t^4) (hx : x ≤ l) (hdepth : N ≤ N₀*L)
    (hnorm : n*r^3*L = 1) (hT : t^12 = L) :
    (4*(q^2)⁻¹ + 24*N*((D/2)^2)⁻¹) * n*M*r^3 *
      Real.exp (-(l-x)/(2*r)) / (1-Real.exp (-(1/2 : ℝ))) +
      (t^24)⁻¹*(4*n*M*(r*p)*(r*t^5)^2) ≤
    (4*(q^2)⁻¹ + 24*N₀*((D/2)^2)⁻¹)*M/(1-Real.exp (-(1/2:ℝ))) + 4*M*C := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hnr : n*r^3 = 1/L := (eq_div_iff hLp.ne').mpr hnorm
  have hq' : 0 ≤ 4*(q^2)⁻¹ := by positivity
  have hterm : 4*(q^2)⁻¹ + 24*N*((D/2)^2)⁻¹ ≤
      (4*(q^2)⁻¹ + 24*N₀*((D/2)^2)⁻¹)*L := by
    have hN' := (mul_le_mul_of_nonneg_left hdepth (show 0 ≤ 24*((D/2)^2)⁻¹ by positivity))
    have hqL := le_mul_of_one_le_right hq' hL
    linarith only [hN',hqL]
  have hden : 0 < 1-Real.exp (-(1/2:ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hexp : Real.exp (-(l-x)/(2*r)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left (hP.trans hPC) (pow_pos ht₀ 4)
  have hpart :
      (4*(q^2)⁻¹ + 24*N*((D/2)^2)⁻¹) * n*M*r^3 *
        Real.exp (-(l-x)/(2*r)) / (1-Real.exp (-(1/2 : ℝ))) ≤
        (4*(q^2)⁻¹ + 24*N₀*((D/2)^2)⁻¹)*M/(1-Real.exp (-(1/2:ℝ))) := by
    apply div_le_div_of_nonneg_right _ hden.le
    calc
      _ ≤ ((4*(q^2)⁻¹ + 24*N₀*((D/2)^2)⁻¹)*L) * n*M*r^3 * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hterm hn) hM)
          (by positivity)) hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by
        calc
          _ = ((4*(q^2)⁻¹ + 24*N₀*((D/2)^2)⁻¹)*M)*(n*r^3*L) := by ring
          _ = _ := by rw [hnorm,mul_one]
  have hshort :
      (t^24)⁻¹*(4*n*M*(r*p)*(r*t^5)^2) ≤ 4*M*C := by
    calc
      _ = (4*M*p)*((n*r^3)*t^10)/(t^24) := by ring
      _ = (4*M*p)/t^26 := by rw [hnr, ← hT]; field_simp [ht₀.ne']; ring_nf
      _ ≤ (4*M*(C*t^4))/t^26 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPC (by positivity)) (by positivity)
      _ = (4*M*C)/t^22 := by field_simp [ht₀.ne']; ring
      _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ ht)
  exact add_le_add hpart hshort

#print axioms exterior_midpoint_clipping
#print axioms terminal_budget_le_constant

set_option maxHeartbeats 1000000 in
/-- The right-crossing premise of LEANINT8 follows from the same two
fitting balls and signed tilt used for the fixed slab. -/
theorem rightCrossings_of_fitting_and_tilt
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y D : ℝ} (hK : 0 < K) (hD : 0 < D) (hcont : ContinuousAt J (y,y))
    (hdiag : 0 < J (y,y)) (hbound : ∀ p, |J p| ≤ K)
    (hJ₀ : ∀ p ∈ closedTriangle, 0 ≤ J p)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    (hD₀ : 0 < y-D) (hD₁ : y+D < 1) (hfit : FittingAndTilt μ J y D) :
    LEANINT8.RightCrossings μ y := by
  intro z ε hε
  have hsmallε : 0 < ε/5 := by positivity
  obtain ⟨B,hB,BLoc,hBloc,τ,hτ,hfin⟩ := hfit (ε/5) hsmallε
  let C := 2*BLoc+2
  let A := C+BLoc+|z|
  let q := min y (1-y)/2
  let κ := (2*J (y,y)/3)/64
  let V := 16*(2*J (y,y)/3+1)
  let V₁ := 96*(4*V+V^2)
  let N₀ := 2/Real.log 2+1
  let M := (4*(q^2)⁻¹+24*N₀*((D/2)^2)⁻¹)*K/(1-Real.exp (-(1/2:ℝ)))+4*K*C
  have hy : 0 < y := by linarith
  have hy' : y < 1 := by linarith
  have hq : 0 < q := half_pos (lt_min hy (sub_pos.mpr hy'))
  have hq₀ : q < y := (half_lt_self (lt_min hy (sub_pos.mpr hy'))).trans_le (min_le_left _ _)
  have hq₁ : y < 1-q := by
    have h := (half_lt_self (lt_min hy (sub_pos.mpr hy'))).trans_le (min_le_right _ _)
    dsimp [q]
    linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hV₁ : 0 ≤ V₁ := by dsimp [V₁]; positivity
  have hN₀ : 0 ≤ N₀ := by dsimp [N₀]; positivity
  have hM : 0 ≤ M := by
    have hden : 0 < 1-Real.exp (-(1/2:ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    dsimp [M]; positivity
  have hD₂ : D ≤ 1 := by linarith
  let a (R : ℕ) := (R : ℝ)/2
  have haLim : Tendsto a atTop atTop :=
    Filter.Tendsto.pos_mul_atTop (by norm_num : (0:ℝ) < 1/2) tendsto_const_nhds
      (tendsto_natCast_atTop_atTop (R := ℝ)) |>.congr (fun R => by dsimp [a]; ring)
  have hi := tendsto_inv_atTop_zero.comp haLim
  have hVlim := (hi.pow 6).const_mul ((64/63)*V₁/κ^4)
  have hMlim := (hi.pow 2).const_mul (M/κ)
  simp only [zero_pow (by decide : 6 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero] at hVlim hMlim
  filter_upwards [haLim.eventually_ge_atTop (max 1 (4*|z|)), hVlim.eventually_le_const hsmallε,
    hMlim.eventually_le_const hsmallε] with R hRa hVR hMR
  let aR := a R
  let h (n : ℕ) := LEANI1.scale n * clock n^4
  let P (n : ℕ) := C*clock n^4-aR
  let l (n : ℕ) := y+LEANI1.scale n*aR
  let u (n : ℕ) := y+C*h n
  let x (n : ℕ) := LEANINT.testLevel y z n
  let w (n : ℕ) := midpointLevel y (2*(A*h n)) (x n)
  have ha : 1 ≤ aR := (le_max_left _ _).trans hRa
  have haz : z ≤ aR/2 := by
    have h := (le_max_right _ _).trans hRa
    linarith only [h, le_abs_self z, abs_nonneg z]
  have hP : ∀ᶠ n in atTop, P n ≤ C*clock n^4 :=
    Eventually.of_forall fun n => by dsimp [P]; linarith only [ha]
  have hxc : ∀ᶠ n : ℕ in atTop,
      1 ≤ clock n ∧ 2*aR ≤ C*clock n^4 ∧ |z| ≤ A*clock n^4 := by
    have hT := (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp clock_tendsto
    filter_upwards [clock_tendsto.eventually_ge_atTop (1:ℝ),
      (Filter.Tendsto.pos_mul_atTop hC tendsto_const_nhds hT).eventually_ge_atTop (2*aR)]
      with n ht hu
    exact ⟨ht,hu,(show |z| ≤ A by dsimp [A]; linarith).trans
      (le_mul_of_one_le_right hA.le (one_le_pow₀ ht))⟩
  have hgeom : ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let Aₙ := A*(r*clock n^4)
      0 ≤ P n ∧ y-Aₙ ≤ l n ∧ l n+r*P n ≤ y+Aₙ ∧
        Monotone (w n) ∧ ∀ v, |w n v-y| ≤ Aₙ := by
    filter_upwards [hxc] with n ⟨ht, hpc,hzx⟩
    dsimp only
    have hr : 0 ≤ LEANI1.scale n := inv_nonneg.mpr (Real.rpow_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) _)
    have hhn : 0 ≤ h n := mul_nonneg hr (by positivity)
    have hAn : 0 ≤ A*h n := mul_nonneg hA.le hhn
    have hlu : l n+LEANI1.scale n*P n = u n := by dsimp [l,P,u,h]; ring
    have hCA : C ≤ A := by dsimp [A]; linarith [abs_nonneg z]
    refine ⟨by dsimp [P]; linarith only [hpc,ha], ?_, ?_, midpoint_monotone .., fun v => ?_⟩
    · change y-A*h n ≤ y+LEANI1.scale n*aR
      linarith only [hAn,mul_nonneg hr (zero_le_one.trans ha)]
    · rw [hlu]; exact add_le_add_left (mul_le_mul_of_nonneg_right hCA hhn) _
    · have hh := midpoint_bound (b := 2*(A*h n)) (y := y) (x := x n) (by positivity) v
      change |w n v-y| ≤ 2*(A*h n)/2 at hh
      change |w n v-y| ≤ A*h n
      exact hh.trans_eq (by ring)
  obtain ⟨δ,hδ,hext⟩ := eventual_uniform_exterior μ hJ hμ hK hD hJ₀
    (fun p _ => (le_abs_self _).trans (hbound p)) hLip hD₀ hD₁
    hA.le hB.le hBloc.le l P w hgeom τ hfin
  have hξ := (tendsto_inv_atTop_zero.comp ((show Tendsto Real.sqrt atTop atTop from by
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).congr fun x => (Real.sqrt_eq_rpow x).symm).comp clock_tendsto))
  have hvan := (hδ.abs.add hτ.abs).add (hξ.const_mul 2)
  simp only [abs_zero, mul_zero, add_zero] at hvan
  have hκ' : 0 < κ/8 := by positivity
  have hwidth := scale_mul_clock_pow 4
  have hwidth' := (hwidth.const_mul A)
  rw [mul_zero] at hwidth'
  have hdepth := eventual_terminal_depth
  have hOracle := eventual_moving_oracle_budgets μ hJ hμ (C := A) hbound hcont hdiag
    hy hy' (α := 5/12) (by norm_num) (by norm_num)
  filter_upwards [hext, hfin, eventual_sampling_budget hK.le hsmallε hP,
    hvan.eventually_le_const hκ', hxc, hOracle, hdepth,
    (scale_mul_clock_pow 5).eventually_le_const hD,
    LEANI1.eventually_cutoff_geometry (z := z) (R := 0) hy hy' (α := 5/12) (by norm_num),
    clock_tendsto.eventually_ge_atTop (max 2 (max (8*(A+BLoc)+1) (24+|z|))),
    hwidth'.eventually_le_const (lt_min (sub_pos.mpr hq₀) (sub_pos.mpr hq₁)),
    eventually_gt_atTop (1 : ℕ)]
    with n hext' hfit' hprob hvan' ⟨ht,htR,htz⟩ hor ⟨N,hN,hN'⟩ hbD
      ⟨hb,h₀,h₁,_,_⟩ htbig hqgeom hn
  let r := LEANI1.scale n
  let t := clock n
  let b := LEANI1.cutoff (5/12) n
  let L := Real.log (n:ℝ)
  let m := BLoc*h n
  let η := (t^24)⁻¹
  have hnp : (1:ℝ) < n := by exact_mod_cast hn
  have hL := Real.log_pos hnp
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hnp) hL) _)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hT,hb',hm,_⟩ := fitting_radii_on_clock hn B BLoc
  have hhCut : h n = LEANI1.cutoff (1/3) n := by
    dsimp [h, clock, LEANI1.cutoff]
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num
  have hTlarge : 8*(A+BLoc)+1 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans htbig)
  have ht₂ : 2 ≤ t := (le_max_left _ _).trans htbig
  have hTw : |z|+24 ≤ t := by
    have := (le_max_right (8*(A+BLoc)+1) (24+|z|)).trans ((le_max_right _ _).trans htbig)
    linarith only [this]
  have hnorm : (n:ℝ)*r^3*L = 1 :=
    LEANG4.cube_root_normalization (zero_lt_one.trans hnp) hL
  have hhn : 0 < h n := mul_pos hr (pow_pos ht₀ _)
  have hP₀ : 0 ≤ P n := by dsimp [P]; linarith only [htR,ha]
  have huEq : l n+r*P n = u n := by dsimp [l,P,u,h]; ring
  have hP' : (u n-l n)/r = P n := by
    apply (div_eq_iff hr.ne').mpr
    linarith only [huEq, show P n*r = r*P n by ring]
  have hlu : l n ≤ u n := by rw [← huEq]; exact le_add_of_nonneg_right (mul_nonneg hr.le hP₀)
  have hly : y ≤ l n := le_add_of_nonneg_right (mul_nonneg hr.le (zero_le_one.trans ha))
  have hloc (v : ℝ) (hv : v ∈ Icc (l n) (u n)) : |v-y| ≤ C*h n := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hly.trans hv.1))]
    linarith only [hv.2, show u n = y+C*h n from rfl]
  have hAx : |x n-y| ≤ A*h n := by
    change |y+r*z-y| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hr]
    have hh := mul_le_mul_of_nonneg_left htz hr.le
    dsimp [h]
    nlinarith only [hh]
  have hAB : A*h n ≤ b/2 := by
    change b = r*t^5 at hb'
    rw [hb']
    have hstep : 2*A ≤ t := by linarith only [hTlarge,hBloc.le,hA.le]
    have hh := mul_le_mul_of_nonneg_right hstep hhn.le
    change 2*A*(r*t^4) ≤ t*(r*t^4) at hh
    change A*(r*t^4) ≤ r*t^5/2
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    calc
      _ = 2*A*(r*t^4) := by ring
      _ ≤ t*(r*t^4) := hh
      _ = _ := by ring
  have hC_A : C ≤ A := by dsimp [A]; linarith [abs_nonneg z]
  have hWsmall (v : ℝ) (hv : v ∈ Icc (l n) (u n)) : |v-y| ≤ A*h n :=
    (hloc v hv).trans (mul_le_mul_of_nonneg_right hC_A hhn.le)
  have hboundW (v : ℝ) (hv : v ∈ Icc (l n) (u n)) : |v-y|+m ≤ A*h n := by
    have hc : C+BLoc ≤ A := by dsimp [A]; linarith [abs_nonneg z]
    have hh := mul_le_mul_of_nonneg_right hc hhn.le
    dsimp only [m]
    linarith only [hh,hloc v hv]
  have hbuf : 2*(A*h n+m) ≤ b := by
    change b = r*t^5 at hb'
    rw [hb']
    have hstep : 2*(A+BLoc) ≤ t := by linarith only [hTlarge,hBloc.le,hA.le]
    have hh := mul_le_mul_of_nonneg_right hstep hhn.le
    change 2*(A+BLoc)*(r*t^4) ≤ t*(r*t^4) at hh
    change 2*(A*(r*t^4)+BLoc*(r*t^4)) ≤ r*t^5
    nlinarith only [hh]
  have hhi : u n < y+b := by
    have h := (hWsmall _ ⟨hlu,le_rfl⟩).trans hAB
    have hbpos : 0 < b := hb
    have hhalf : u n-y ≤ b/2 := (abs_le.mp h).2
    calc
      u n ≤ b/2+y := sub_le_iff_le_add.mp hhalf
      _ < b+y := add_lt_add_right (half_lt_self hbpos) _
      _ = y+b := add_comm _ _
  have he : y+r*R ≤ u n := by
    change y+r*R ≤ y+C*(r*t^4)
    have hh := mul_le_mul_of_nonneg_left htR hr.le
    change r*(2*((R:ℝ)/2)) ≤ r*(C*t^4) at hh
    apply add_le_add_left
    calc
      _ = r*(2*((R:ℝ)/2)) := by ring
      _ ≤ r*(C*t^4) := hh
      _ = _ := by ring
  have hea : aR ≤ (y+r*R-l n)/r := by
    apply (le_div_iff₀ hr).mpr
    change (R:ℝ)/2*r ≤ y+r*R-(y+r*((R:ℝ)/2))
    exact le_of_eq (by ring)
  have hxlt : x n < l n := by
    change y+r*z < y+r*aR
    exact add_lt_add_left (mul_lt_mul_of_pos_left (by linarith only [ha,haz]) hr) _
  have hη : 0 < η := inv_pos.mpr (pow_pos ht₀ _)
  have hη' : η ≤ 1/2 := by
    simpa only [one_div] using
      (inv_anti₀ (by norm_num : (0:ℝ) < 2) (ht₂.trans (le_self_pow₀ ht (by norm_num : 24 ≠ 0))))
  have hstop : x n-r*Real.log η ≤ u n-m := by
    have hlog := Real.log_le_sub_one_of_pos ht₀
    have hsquare : t^2 ≤ t^4 := pow_le_pow_right₀ ht (by decide)
    have hp : |z| + 24*t ≤ (BLoc+2)*t^4 := by
      have hz' := mul_le_mul_of_nonneg_right hTw ht₀.le
      have hz₀ := (le_mul_of_one_le_right (abs_nonneg z) ht)
      nlinarith only [hz',hz₀,hsquare,mul_nonneg hBloc.le (pow_nonneg ht₀.le 4)]
    have h := mul_le_mul_of_nonneg_left (show z+24*Real.log t ≤ (BLoc+2)*t^4 by
      linarith only [hp,hlog,le_abs_self z]) hr.le
    change y+r*z-r*Real.log ((t^24)⁻¹) ≤ y+C*(r*t^4)-BLoc*(r*t^4)
    rw [Real.log_inv,Real.log_pow]
    dsimp [C]
    nlinarith only [h]
  have hu₁ : u n ≤ 1 := hhi.le.trans (by linarith only [h₁])
  have hone := hstop.trans ((sub_le_self _ (by dsimp [m]; positivity)).trans hu₁)
  have hL₁ : 1 ≤ L := by rw [← show t^12 = L from hT]; exact one_le_pow₀ ht
  have htlocal : r*|aR+P n| ≤ A*LEANI1.cutoff (1/3) n := by
    have hh : aR+P n = C*t^4 := by dsimp [P]; ring
    rw [hh,abs_of_nonneg (mul_nonneg hC.le (by positivity)), ← hhCut]
    calc
      r*(C*t^4) = C*h n := by change r*(C*t^4) = C*(r*t^4); ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC_A hhn.le
  obtain ⟨_, henergy, hmean⟩ := hor aR z (P n) ha haz hP₀
    (show r*|z| ≤ A*LEANI1.cutoff (1/3) n by
      rw [← hhCut]; exact mul_le_mul_of_nonneg_left htz hr.le |>.trans_eq (by dsimp [h]; ring))
    htlocal
  have hcost := terminal_budget_le_constant (n := (n:ℝ)) (r := r) (t := t) (L := L)
    (M := K) (D := D) (q := q) (N := (N:ℝ)) (N₀ := N₀) (p := P n)
    (l := l n) (x := x n) hL₁ ht hr (Nat.cast_nonneg n) hK.le hD hq hN₀
    hP₀ (show P n ≤ C*t^4 by dsimp [P]; linarith only [ha]) hxlt.le hN' hnorm hT
  have hgood := hext'.mono (add_le_add_right hprob _) (fun row hrow => hrow)
  have hgood' : LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (ε/5) + ENNReal.ofReal (ε/5))
      (fun row => (∀ i j, (row i).1.val j ≠ l n ∧ (row i).1.val j ≠ u n) ∧
        ∀ F ∈ fits row, inFittingBalls (LEANJ4A.twoVisitDesign μ) y D B BLoc n F →
          ∀ p : ℝ, aR ≤ p → p ≤ (u n-l n)/r →
            |r*exteriorCorrection row F (midpointLevel y b (x n)) (Ioc (l n) (l n+r*p)) y b| +
              (∑ i, shortRow (Ico (l n) (u n)) (Ioo (y-b) (y+b)) (l n+r*p) (row i)) ≤
                (κ/8)*(p+Real.sqrt p+1)) :=
    hgood.mono le_rfl (fun row hrow => by
    refine ⟨fun i j => ⟨(hrow.1 i j).1, huEq ▸ (hrow.1 i j).2⟩, ?_⟩
    intro F hF _ p hp hp'
    rw [hP'] at hp'
    have hp₀ : 0 ≤ p := (zero_le_one.trans ha).trans hp
    have hvu : l n+r*p ≤ u n := by rw [← huEq]; gcongr
    have he := hrow.2 F hF p hp₀ hp'
    rw [huEq, exterior_midpoint_clipping row F hvu hAB hAx hWsmall] at he
    refine he.trans ?_
    let S := p+Real.sqrt p+1
    have hS : 0 ≤ S := by dsimp [S]; positivity
    have hS' : p ≤ S := by dsimp [S]; linarith [Real.sqrt_nonneg p]
    have hS₀ : 1 ≤ S := by dsimp [S]; linarith [Real.sqrt_nonneg p]
    have hmax : max 1 (2*p) ≤ 2*S := max_le (by linarith) (by linarith)
    calc
      _ ≤ |δ n| * S + |τ n| * S + (Real.sqrt t)⁻¹*(2*S) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hS)
          (mul_le_mul (le_abs_self _) hS' hp₀ (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left hmax (by positivity))
      _ = (|δ n|+|τ n|+2*(Real.sqrt t)⁻¹)*S := by ring
      _ ≤ (κ/8)*S := mul_le_mul_of_nonneg_right hvan' hS)
  have hcross := compact_growing_crossing μ hJ hμ n ⌈P n⌉₊ N
    (r := r) (y := y) (b := b) (l := l n) (u := u n) (e := y+r*R)
    (x := x n) (a := aR) (κ := κ) (V := V₁) (ε := κ/8) (η := η)
    (D := D) (q := q) (M := K) (A := A*h n) (m := m)
    hr hb h₀ h₁ hlu (by linarith only [hly,hb]) hhi he hea ha hκ hV₁ hκ'.le
    (by linarith only [hκ]) hη hη'
    (hb'.trans_le hbD) hD₂ hq hK.le (fun p => (le_abs_self _).trans (hbound _))
    (by
      rw [← huEq, mul_comm (↑⌈P n⌉₊ : ℝ) r]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hr.le) _)
    hN hxlt hAx (mul_nonneg hBloc.le hhn.le) hbuf
    (by have hh : A*h n ≤ y-q := hqgeom.trans (min_le_left _ _); linarith only [hh])
    (by have hh : A*h n ≤ 1-q-y := hqgeom.trans (min_le_right _ _); linarith only [hh])
    hboundW hstop hone (fun _ F => inFittingBalls (LEANJ4A.twoVisitDesign μ) y D B BLoc n F)
    (fun _ F _ hF v hv => by
      change |F v-v| ≤ BLoc*(LEANI1.scale n*clock n^4)
      rw [← hm]
      exact hF.2 v (by have hh := abs_le.mp hv; exact ⟨by linarith, by linarith⟩))
    (by
      rw [hP']
      intro j
      refine (henergy j).trans ?_
      have hrb : 0 ≤ 2*r/b := by positivity
      have hle : 2*r/b ≤ 2 := by
        rw [div_le_iff₀ hb, hb']
        have hh := le_mul_of_one_le_right hr.le (one_le_pow₀ ht (n := 5))
        linarith
      have hpow := pow_le_pow_left₀ hrb hle 2
      dsimp [V₁]
      gcongr
      norm_num at hpow
      exact hpow)
    (by
      intro p hp hp'
      rw [hP'] at hp'
      simpa [κ, show 4*(2*J (y,y)/3/64) = (2*J (y,y)/3)/16 by ring] using
        hmean p ((zero_le_one.trans ha).trans hp) hp')
    hgood'
  refine (hcross.union hfit').mono ?_ (fun _ hrow F hF => (hrow.1 F hF (hrow.2 F hF).1).le)
  have hV' : (64/63)*V₁/(κ^4*aR^6) ≤ ε/5 := by
    have h := hVR
    change (64/63)*V₁/κ^4 * (aR⁻¹)^6 ≤ ε/5 at h
    convert h using 1
    rw [inv_pow]
    ring
  have hM' : M/(κ*aR^2) ≤ ε/5 := by
    have h := hMR
    change M/κ * (aR⁻¹)^2 ≤ ε/5 at h
    convert h using 1
    rw [inv_pow]
    ring
  rw [show r*P n = u n-l n by linarith only [huEq], ← hb'] at hcost
  have hMs := div_le_div_of_nonneg_right hcost (show 0 ≤ κ*aR^2 by positivity)
  refine (add_le_add_right (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hV') le_rfl)
    (ENNReal.ofReal_le_ofReal (hMs.trans hM'))) _).trans_eq ?_
  rw [← ENNReal.ofReal_add hsmallε.le hsmallε.le]
  rw [← ENNReal.ofReal_add hsmallε.le (by positivity), ← ENNReal.ofReal_add (by positivity) hsmallε.le,
    ← ENNReal.ofReal_add (by positivity) hsmallε.le]
  congr 1
  ring

#print axioms rightCrossings_of_fitting_and_tilt

end
end GW.LEANUNIF
