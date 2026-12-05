import GW.LEANANN2.Population
import GW.LEANANCH.Scales

open Filter Set
open scoped Topology

namespace GW.LEANANN3

/-- The upward-rounding depths for both segments fit inside the same `log n`
budget. The intermediate cut cancels from the product of the two ratios. -/
theorem annular_dyadic_depths {s b D L : ℝ}
    (hs : 0 < s) (hsb : 8*s ≤ b) (hbD : b ≤ D)
    (hlog : Real.log (D / (2*s)) ≤ L / 2) :
    ∃ k m : ℕ, b ≤ (8*s)*2^k ∧ D ≤ b*2^m ∧ (8*s)*2^k < 2*b ∧ b*2^m < 2*D ∧ (k : ℝ) + m ≤ L := by
  have h8 : 0 < 8*s := by positivity
  have hb := h8.trans_le hsb
  have hD := hb.trans_le hbD
  obtain ⟨k, hk, hk'⟩ := LeanHalv.dyadic_start h8 hsb
  obtain ⟨m, hm, hm'⟩ := LeanHalv.dyadic_start hb hbD
  have hp : (2 : ℝ)^k * 2^m ≤ D/(2*s) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*s)).2
    have hK : (2 : ℝ)^k * (8*s) ≤ 2*b := by linarith only [hk']
    have hM : (2 : ℝ)^m * b ≤ 2*D := by linarith only [hm']
    have h := (mul_le_mul_of_nonneg_right hK (show 0 ≤ (2 : ℝ)^m by positivity)).trans
      (show 2*b * (2 : ℝ)^m ≤ 4*D by linarith only [hM])
    linarith only [h]
  have h := (Real.log_le_log (by positivity) hp).trans hlog
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  have htwo : (1/2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
    norm_num at hh ⊢
    linarith
  have hklog := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) k)
  have hmlog := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) m)
  exact ⟨k,m,hk,hm,hk',hm',by linarith only [h,hklog,hmlog]⟩

/-- Finite scale checks shared by both frozen charts. The closed buffer
endpoint uses the coarse envelope `2*δ`, valid on both sides. -/
theorem chart_scale_checks {s b D L Δ δ : ℝ}
    (hs : 0 < s) (hsb : 8*s ≤ b) (hbD : b ≤ D) (hD : D ≤ 1)
    (hL : 1 ≤ L) (hΔ : 0 ≤ Δ) (hδ : 0 ≤ δ) (hΔδ : Δ ≤ 2*δ)
    (hscale : Δ*L^6 ≤ s) (hlog : Real.log (1/s) ≤ L)
    (hroot : 1 ≤ L^6 * Real.sqrt b) (houter : 16*δ^2/b ≤ Δ) :
    Δ/s ≤ 1 ∧ (Δ/s)*Real.log (b/(8*s)) ≤ 1 ∧
      (Δ/s)*Real.log (D/b) ≤ 1 ∧ (Δ/s)/Real.sqrt b ≤ 1 ∧
      (Δ+2*δ)^2/b ≤ Δ := by
  have h8 : 0 < 8*s := by positivity
  have hb := h8.trans_le hsb
  have hDp := hb.trans_le hbD
  have hLp : 0 < L := by linarith
  have hL6 : L ≤ L^6 := by simpa using (pow_le_pow_right₀ hL (by decide : 1 ≤ 6))
  have hmain : (Δ/s)*L^6 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hs]
    exact hscale
  have hR : 0 ≤ Δ/s := by positivity
  have ha : b/(8*s) ≤ 1/s := by
    apply (div_le_div_iff₀ h8 hs).2
    have hb1 := hbD.trans hD
    nlinarith only [mul_le_mul_of_nonneg_right hb1 hs.le, hs]
  have hc : D/b ≤ 1/s := by
    apply (div_le_div_iff₀ hb hs).2
    nlinarith only [mul_le_mul_of_nonneg_right hD hs.le, hsb, hs]
  have hLrun : (Δ/s)*L ≤ 1 := (mul_le_mul_of_nonneg_left hL6 hR).trans hmain
  refine ⟨by simpa using (mul_le_mul_of_nonneg_left hL hR).trans hLrun, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity) ha).trans hlog) hR).trans hLrun
  · exact (mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity) hc).trans hlog) hR).trans hLrun
  · rw [div_le_one (Real.sqrt_pos.2 hb)]
    apply (mul_le_mul_right (show 0 < L^6 by positivity)).1
    exact hmain.trans (by rwa [mul_comm])
  · refine (div_le_div_of_nonneg_right ?_ hb.le).trans houter
    calc
      (Δ+2*δ)^2 ≤ (4*δ)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 16*δ^2 := by ring

/-- When `s ≥ h = n^(-1/3)`, all radii in the compact window have a
logarithmic depth bound and the effective sample size is at least one. -/
theorem annular_finite_checks {n s b D Δ : ℝ}
    (hn : 0 < n) (hL : 1 ≤ Real.log n) (hΔ : LEANANCH.fitScale n ≤ Δ)
    (hs : Δ*(Real.log n)^6 ≤ s) (hsb : 8*s ≤ b) (hbD : b ≤ D) (hD : D ≤ 1) :
    0 < Δ ∧ 0 < s ∧ 1 ≤ n*Δ^3 ∧ Real.log (1/s) ≤ Real.log n ∧
      ∃ k m : ℕ, b ≤ (8*s)*2^k ∧ D ≤ b*2^m ∧ (8*s)*2^k < 2*b ∧ b*2^m < 2*D ∧ (k : ℝ) + m ≤ Real.log n := by
  have hh : 0 < LEANANCH.fitScale n := Real.rpow_pos_of_pos hn _
  have hΔpos := hh.trans_le hΔ
  have hmul : Δ ≤ s := by
    have hpow : 1 ≤ (Real.log n)^6 := one_le_pow₀ hL
    exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hΔpos.le :
      Δ ≤ Δ*(Real.log n)^6).trans hs
  have hsp := hΔpos.trans_le hmul
  have hlogh : Real.log (1 / LEANANCH.fitScale n) = Real.log n / 3 := by
    rw [one_div, Real.log_inv, LEANANCH.fitScale, Real.log_rpow hn]
    ring
  have hrs := Real.log_le_log (one_div_pos.mpr hsp) (one_div_le_one_div_of_le hh (hΔ.trans hmul))
  rw [hlogh] at hrs
  have hsmall : D/(2*s) ≤ 1/s := by
    apply (div_le_div_iff₀ (by positivity) hsp).2
    nlinarith only [mul_le_mul_of_nonneg_right hD hsp.le, hsp]
  have hDpos : 0 < D := (show 0 < 8*s by positivity).trans_le (hsb.trans hbD)
  have hdepth := (Real.log_le_log (by positivity) hsmall).trans hrs
  have heff := LeanHalv.effective_size_lower (K := 1) hn (by norm_num)
    (by simpa [LEANANCH.fitScale] using hΔ)
  exact ⟨hΔpos,hsp,by simpa using heff,hrs.trans (by linarith),
    annular_dyadic_depths hsp hsb hbD (hdepth.trans (by linarith))⟩

/-- Polynomial saving in the outer denominator replacement, after using
`Δ ≥ n^(-1/3)` and `b = c/log n`. -/
theorem coarse_sq_over_buffer_limit (c : ℝ) :
    Tendsto (fun n : ℝ =>
      16 * (n ^ (-1/5 : ℝ))^2 / (c / Real.log n) / LEANANCH.fitScale n) atTop (𝓝 0) := by
  have h := (LeanHalv.power_log_vanishes (p := -1/15) (by norm_num) 1).const_mul (16/c)
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
  have hn₀ := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  have heq : n ^ (-1/15 : ℝ) = (n ^ (-1/5 : ℝ))^2 / LEANANCH.fitScale n := by
    rw [LEANANCH.fitScale, ← Real.rpow_natCast, ← Real.rpow_mul hn₀.le, ← Real.rpow_sub hn₀]
    congr 1
    norm_num
  rw [Real.rpow_one, heq]
  field_simp
  ring

#print axioms annular_dyadic_depths
#print axioms chart_scale_checks
#print axioms annular_finite_checks
#print axioms coarse_sq_over_buffer_limit


/-- The actual manuscript radii eventually satisfy the geometric separation,
outer chart denominator and square-root conditions simultaneously. -/
theorem manuscript_scales_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℝ in atTop,
      let L := Real.log n
      let b := c/L
      let a := LEANANCH.anchorScale n
      let δ := n ^ (-1/5 : ℝ)
      0 < n ∧ 1 ≤ L ∧ 2*δ*L^6 ≤ a ∧ 8*a ≤ b ∧ 32*δ ≤ b ∧
      a ≤ b*Real.sqrt b ∧ 1 ≤ L^6*Real.sqrt b ∧
      16*δ^2/b ≤ LEANANCH.fitScale n := by
  obtain ⟨hstart,hsep,_⟩ := LEANANCH.anchor_buffer_limits c
  have hδ := LeanHalv.power_log_vanishes (p := -1/5) (by norm_num) 1
  have hw := LeanHalv.power_log_vanishes (p := -1/1200) (by norm_num) (3/2)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (1/c)),
    (tendsto_order.1 hstart).2 _ (show (0:ℝ) < 1 by norm_num),
    (tendsto_order.1 hsep).2 _ (show (0:ℝ) < 1/8 by norm_num),
    (tendsto_order.1 hδ).2 _ (show (0:ℝ) < c/32 by positivity),
    (tendsto_order.1 hw).2 _ (show (0:ℝ) < c*Real.sqrt c by positivity),
    (tendsto_order.1 (coarse_sq_over_buffer_limit c)).2 _ (show (0:ℝ) < 1 by norm_num)]
    with n hn hlarge hstart hsep hδ hw houter
  dsimp only at *
  let L := Real.log n
  let b := c/L
  let a := LEANANCH.anchorScale n
  let δ := n ^ (-1/5 : ℝ)
  have hn₀ := zero_lt_one.trans hn
  have hL : 1 ≤ L := (le_max_left _ _).trans hlarge
  have hL₀ : 0 < L := by linarith
  have hb : 0 < b := div_pos hc hL₀
  have ha : 0 < a := Real.rpow_pos_of_pos hn₀ _
  have hfit : 0 < LEANANCH.fitScale n := Real.rpow_pos_of_pos hn₀ _
  have hcL : 1 ≤ c*L := (div_le_iff₀ hc).1 ((le_max_right _ _).trans hlarge) |>.trans_eq (mul_comm _ _)
  have hstart' : 2*δ*L^6/a ≤ 1 := by
    refine le_of_lt ?_
    convert hstart using 1
    dsimp [a,δ,L,LEANANCH.anchorScale]
    rw [← Real.rpow_natCast (Real.log n) 6,
      show (-1/5 + 1/1200 : ℝ) = (-1/5)-(-(1/1200)) by ring, Real.rpow_sub hn₀]
    ring
  have hsep' : (8*a)*L ≤ c := by
    rw [Real.rpow_one] at hsep
    have hh := (mul_lt_mul_of_pos_right hsep hc).le
    have haeq : a = n ^ (-1/1200 : ℝ) := by norm_num [a, LEANANCH.anchorScale]
    rw [← haeq] at hh
    have heq : (c⁻¹*(a*L))*c = a*L := by field_simp
    change (c⁻¹*(a*L))*c ≤ (1/8)*c at hh
    rw [heq] at hh
    linarith only [hh]
  have hδ' : 32*δ ≤ b := by
    rw [Real.rpow_one] at hδ
    change δ*L < c/32 at hδ
    exact (le_div_iff₀ hL₀).2 (by linarith only [hδ])
  have hroot : 1 ≤ L^6*Real.sqrt b := by
    have hbsq : 1/L^2 ≤ b := by
      apply (div_le_div_iff₀ (by positivity) hL₀).2
      nlinarith only [mul_le_mul_of_nonneg_right hcL hL₀.le]
    have hr := Real.sqrt_le_sqrt hbsq
    rw [Real.sqrt_div (by norm_num : 0 ≤ (1 : ℝ)), Real.sqrt_one, Real.sqrt_sq hL₀.le] at hr
    have hL6 : L ≤ L^6 := by simpa using (pow_le_pow_right₀ hL (by decide : 1 ≤ 6))
    calc
      1 = L*(1/L) := by field_simp
      _ ≤ L*Real.sqrt b := mul_le_mul_of_nonneg_left hr hL₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hL6 (Real.sqrt_nonneg _)
  have hwide : a ≤ b*Real.sqrt b := by
    have hpow : L ^ (3/2 : ℝ) = L*Real.sqrt L := by
      rw [show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add hL₀,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have haeq : a = n ^ (-1/1200 : ℝ) := by norm_num [a, LEANANCH.anchorScale]
    rw [← haeq] at hw
    change a * L ^ (3/2 : ℝ) < c*Real.sqrt c at hw
    rw [hpow] at hw
    rw [show b = c/L from rfl, Real.sqrt_div hc.le, div_mul_div_comm]
    exact (le_div_iff₀ (mul_pos hL₀ (Real.sqrt_pos.2 hL₀))).2 hw.le
  exact ⟨hn₀,hL,(div_le_one ha).1 hstart',(le_div_iff₀ hL₀).2 hsep',hδ',hwide,hroot,
    (div_le_one hfit).1 houter.le⟩

#print axioms manuscript_scales_eventually


/-- The fitted gaps required by the two partner charts follow from the
same two balls as the empirical parents. At the shared buffer endpoint
the local ball may be used. -/
theorem partner_gaps_of_fitting_balls {F : ℝ → ℝ} {y s b D Δ δ t v : ℝ}
    (hs : 0 < s) (hsb : 8*s ≤ b) (hΔs : Δ ≤ s/2) (hδ : δ ≤ b/16)
    (hlocal : ∀ u, |u-y| ≤ b → |F u-u| ≤ Δ)
    (hcoarse : ∀ u, |u-y| ∈ Ioc b D → |F u-u| ≤ δ)
    (ht : |t-y| ≤ 3*s) (hv : |v-y| ∈ Icc (8*s) D) :
    |v-y|/2 ≤ |F v-F t| ∧ |v-y|/2 ≤ |v-t| ∧
      abs (|F v-F t|-|v-t|) ≤ |F t-t|+|F v-v| ∧
      abs (|v-t|-|v-y|) ≤ 3*s := by
  have ht' : |F t-t| ≤ Δ := hlocal t (ht.trans (by linarith))
  apply LEANANN2.partner_chart_gaps hs hv.1 ht rfl
  by_cases hb : |v-y| ≤ b
  · linarith only [ht',hlocal v hb,hΔs,hv.1]
  · linarith only [ht',hcoarse v ⟨lt_of_not_ge hb,hv.2⟩,hΔs,hδ,hsb,lt_of_not_ge hb]

#print axioms partner_gaps_of_fitting_balls


/-- Eventually every eligible `Δ` and `s` in the manuscript range has the
same geometric inputs. The sample-size threshold is independent of both. -/
theorem manuscript_annular_uniform_inputs {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    ∀ᶠ n : ℝ in atTop,
      let L := Real.log n
      let b := c/L
      let δ := n ^ (-1/5 : ℝ)
      0 < n ∧ 1 ≤ L ∧ b ≤ D ∧ 0 ≤ δ ∧ δ ≤ b/16 ∧
      ∀ Δ s : ℝ, LEANANCH.fitScale n ≤ Δ → Δ*L^6 ≤ s → s ≤ LEANANCH.anchorScale n →
        0 < s ∧ 8*s ≤ b ∧ Δ ≤ s/2 ∧ s ≤ b*Real.sqrt b ∧
          1 ≤ L^6*Real.sqrt b ∧ 16*δ^2/b ≤ Δ := by
  filter_upwards [manuscript_scales_eventually hc,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (c/D))] with n h hg
  dsimp only at h ⊢
  obtain ⟨hn,hL,_,hb,hδ,hw,hr,hq⟩ := h
  have hL₂ : 2 ≤ Real.log n := (le_max_left _ _).trans hg
  have hLp : 0 < Real.log n := by linarith
  have hbuf : c/Real.log n ≤ D := (div_le_iff₀ hLp).2 (by
    have hh := (div_le_iff₀ hD).1 ((le_max_right _ _).trans hg)
    rwa [mul_comm])
  have hδ₀ : 0 ≤ n ^ (-1/5 : ℝ) := Real.rpow_nonneg hn.le _
  refine ⟨hn,hL,hbuf,hδ₀,by linarith only [hδ,hδ₀],?_⟩
  intro Δ s hΔ hscale hs
  have hΔ₀ := (Real.rpow_pos_of_pos hn (-1/3 : ℝ)).trans_le hΔ
  have hsp : 0 < s := (show 0 < Δ*(Real.log n)^6 by positivity).trans_le hscale
  have hpow : (2:ℝ) ≤ (Real.log n)^6 := hL₂.trans (by
    simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 6))
  have hsmall : Δ ≤ s/2 := by
    have hh := (mul_le_mul_of_nonneg_left hpow hΔ₀.le).trans hscale
    linarith only [hh]
  exact ⟨hsp,(mul_le_mul_of_nonneg_left hs (by norm_num)).trans hb,hsmall,
    hs.trans hw,hr,hq.trans hΔ⟩

#print axioms manuscript_annular_uniform_inputs

end GW.LEANANN3
