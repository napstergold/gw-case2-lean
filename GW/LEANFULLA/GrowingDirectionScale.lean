import GW.LEANFULLA.ExteriorWindowEvent
import GW.LEANFULLA.GrowingTerminalEvent

/-! Terminal damping and its cutoff at the actual sample scales. -/

open Filter Set MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANJ4C LEANTERM
open LEANG1 (reduce)
open private short_growing_rate from GW.LEANFULLA.ExteriorWindowEvent
open private retained_tilt_scales from GW.LEANFULLA.RetainedTilt

/-- The clipping level is below the right endpoint even after subtracting
the fitting error. It is also below the upper endpoint of the CDF range. -/
theorem eventual_mixed_direction_stop {y z BLoc : ℝ} (hy : y < 1) (hBLoc : 1 ≤ BLoc) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log n
      let r := LEANI1.scale n
      let h := r * L^(1/3 : ℝ)
      let η := (L^2)⁻¹
      let x := y+r*z
      let u := y+(2*BLoc+2)*h
      0 < η ∧ η ≤ 1/2 ∧ x-r*Real.log η ≤ 1 ∧ x-r*Real.log η ≤ u-BLoc*h := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hL
  have hsmall := hL.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).def
    (by norm_num : (0:ℝ) < 1/2))
  have hcube : Tendsto LEANFULLB.cubeRate atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hrate := hcube.const_mul (2*BLoc+2)
  simp only [mul_zero] at hrate
  have hu := hrate.eventually_le_const (show 0 < 1-y by linarith)
  filter_upwards [hL.eventually_ge_atTop 2, hpow.eventually_ge_atTop z, hsmall, retained_tilt_scales hBLoc, hu]
    with n hL₂ hz hlog hgeo hu
  let L := Real.log n
  let r := LEANI1.scale n
  let h := r*L^(1/3 : ℝ)
  have hL₀ : 0 < L := (by norm_num : (0:ℝ) < 2).trans_le hL₂
  obtain ⟨_,hr,heq,_,_⟩ := hgeo
  have hnh : 0 ≤ h := by dsimp only [h]; positivity
  have hη₀ : 0 < (L^2)⁻¹ := by positivity
  have hη₁ : (L^2)⁻¹ ≤ 1/2 := by
    have hLsq : 2 ≤ L^2 :=
      (by norm_num : (2:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) hL₂ 2)
    exact (inv_anti₀ (by norm_num : (0:ℝ) < 2) hLsq).trans_eq (by norm_num)
  have hz' : z ≤ L^(1/3 : ℝ) := hz
  have hlo : 2*Real.log L ≤ L^(1/3 : ℝ) := by
    change ‖Real.log L‖ ≤ (1/2 : ℝ)*‖L^(1/3 : ℝ)‖ at hlog
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
      abs_of_nonneg (Real.rpow_nonneg hL₀.le _)] at hlog
    linarith
  have hh : y+r*z-r*Real.log (L^2)⁻¹ ≤ y+2*h := by
    rw [Real.log_inv, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_left (add_le_add hz' hlo) hr.le
    dsimp only [h]
    linarith only [hh]
  have hrh : h = LEANFULLB.cubeRate n := heq
  have hu' : (2*BLoc+2)*h ≤ 1-y := hrh.symm ▸ hu
  refine ⟨hη₀,hη₁,hh.trans ?_,hh.trans ?_⟩
  · nlinarith only [hu',mul_nonneg (show 0 ≤ 2*BLoc by linarith) hnh]
  · change y+2*h ≤ y+(2*BLoc+2)*h-BLoc*h
    nlinarith only [mul_nonneg (zero_le_one.trans hBLoc) hnh]

#print axioms eventual_mixed_direction_stop

set_option maxHeartbeats 1300000 in
/-- On the actual growing window the short part of the terminal penalty
has probability budget tending to zero. The retained part keeps its
exponential dependence on the window offset. -/
theorem eventual_mixed_growing_terminal {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y D q : ℝ} (hD : 0 < D) (hy₀ : 0 < y-D) (hy₁ : y+D < 1)
    (hq : 0 < q) (hq₀ : q ≤ y) (hq₁ : q < 1-y) :
    ∃ K ≥ 0, ∃ M ≥ 0, ∀ {a z BLoc d : ℝ}, 1 ≤ a → 1 ≤ BLoc → 0 < d →
      ∀ᶠ n : ℕ in atTop,
        let L := Real.log n
        let r := LEANI1.scale n
        let h := LEANFULLB.cubeRate n
        let b := LEANI1.cutoff (5/12) n
        let x := y+r*z
        let l := y+r*a
        let C := 2*BLoc+2
        let u := y+C*h
        let η := (L^2)⁻¹
        LEANG3.Except (cellSampleLaw μ n)
          (ENNReal.ofReal ((K*Real.exp (-(a-z)/2)+8*M*C/L)/d))
          (fun cells => (∀ j, cells j ∈ legalCells) →
            ∀ s : LEANG1.Sample n, reduce ∘ s = cells →
              (∀ i j, (s i).1.val j ≠ l ∧ (s i).1.val j ≠ u) →
              ∀ F : ℝ → ℝ, r*boundaryPenalty s F (fun t => (x+t)/2) (Ico l u)
                (Ioo (y-b) (y+b)) (fun i => rowEnvelope y b D q (s i)) x r η < d) := by
  obtain ⟨K,hK,M,hM,hT⟩ := mixed_growing_terminal_exception hμ hD hq hq₀ hq₁.le
  refine ⟨K,hK,M,hM,?_⟩
  intro a z BLoc d ha hBLoc hd
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hshort : Tendsto (fun n : ℕ => (n:ℝ)*LEANI1.scale n*(LEANI1.cutoff (5/12) n)^2) atTop (𝓝 0) := by
    convert short_growing_rate (M := 1) (τ := 32) (a := 1) using 1
    ext n
    ring
  have hq' : q < 1 := by linarith only [hq₀,hq₁,hD,hy₀]
  filter_upwards [eventual_mixed_exterior_window_geometry (z := z) hD hy₀ hy₁ ha hBLoc,
    hL.eventually_ge_atTop 1, hshort.eventually_le_const (show (0:ℝ) < 1 by norm_num),
    (LEANI1.tendsto_log_inv_cutoff (5/12)).eventually_le_const (by norm_num : (1:ℝ)/3 < 1),
    LEANI1.eventually_cutoff_geometry (α := 5/12) (z := 0) (R := 0) hq hq' (by norm_num)]
    with n hgeom hL₁ hshort hnlog hcut
  let L := Real.log n
  let r := LEANI1.scale n
  let h := r*L^(1/3 : ℝ)
  let b := LEANI1.cutoff (5/12) n
  let C := 2*BLoc+2
  let A := C+|z|+BLoc
  let x := y+r*z
  let l := y+r*a
  let u := y+C*h
  let η := (L^2)⁻¹
  let P := C*L^(1/3 : ℝ)-a
  obtain ⟨hn,hP,hu,_,_,hr,hh,hb,_,hAb,_,_,_,hl,_,hwindow⟩ := hgeom
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hh₀ : 0 ≤ h := by dsimp only [h]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCA : C ≤ A := by dsimp [A]; linarith [abs_nonneg z]
  have hlu : l ≤ u := by
    rw [← show l+r*P = u from hu]
    exact le_add_of_nonneg_right (mul_nonneg hr.le ((zero_le_one.trans ha).trans hP))
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hnorm : (n:ℝ)*r^3*L = 1 := LEANG4.cube_root_normalization (by exact_mod_cast (show 0 < n by omega)) hL₀
  have hlog : Real.log (1/b) ≤ L := by
    simpa only [one_div, one_mul] using (div_le_iff₀ hL₀).mp hnlog
  have hW t (ht : t ∈ Ico l u) : |t-y| ≤ b/2 ∧ |(x+t)/2-y| ≤ b/2 := by
    obtain ⟨ht₀,ht₁⟩ := hwindow t (Ico_subset_Icc_self ht)
    change |t-y| ≤ C*h at ht₀
    change |(x+t)/2-y|+BLoc*h ≤ A*h at ht₁
    have hAb' : 4*(A*h) ≤ b := hAb
    have hb' : 0 < b := hb
    have hch := mul_le_mul_of_nonneg_right hCA hh₀
    have hm : 0 ≤ BLoc*h := mul_nonneg (zero_le_one.trans hBLoc) hh₀
    have hcap : A*h ≤ b/2 := calc
      _ = (4*(A*h))/4 := by ring
      _ ≤ b/4 := div_le_div_of_nonneg_right hAb' (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_left hb'.le (by norm_num) (by norm_num)
    exact ⟨ht₀.trans (hch.trans hcap), ((le_add_of_nonneg_right hm).trans ht₁).trans hcap⟩
  have hbound := hT n hb hr hlu hcut.2.1 (hcut.2.1.trans_lt hq₁) hL₁ hlog hnorm hη hd
    (fun t ht => (hW t ht).1) (fun t ht => (hW t ht).2) hl.le
  have hdecay : η*(8*(n:ℝ)*M*(u-l)*b^2) ≤ 8*M*C/L := by
    have hpow : L^(1/3:ℝ) ≤ L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL₁
        (by norm_num : (1/3:ℝ) ≤ 1)
    have hwid : u-l ≤ C*r*L := by
      have h₁ : u-l ≤ C*h := by
        dsimp only [u,l]
        linarith only [mul_nonneg hr.le (zero_le_one.trans ha)]
      exact h₁.trans (by
        rw [show h = r*L^(1/3 : ℝ) from rfl, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hC hr.le))
    calc
      _ ≤ η*(8*(n:ℝ)*M*(C*r*L)*b^2) := by gcongr
      _ = (8*M*C/L)*((n:ℝ)*r*b^2) := by unfold η; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hshort
  have hexp : -(l-x)/(2*r) = -(a-z)/2 := by
    dsimp only [l,x]
    field_simp
    ring
  change LEANG3.Except (cellSampleLaw μ n)
    (ENNReal.ofReal ((K*Real.exp (-(a-z)/2)+8*M*C/L)/d)) _
  have hbudget : (K*Real.exp (-(l-x)/(2*r)) + η*(8*(n:ℝ)*M*(u-l)*b^2))/d ≤
      (K*Real.exp (-(a-z)/2)+8*M*C/L)/d := by
    rw [hexp]
    exact div_le_div_of_nonneg_right (add_le_add_left hdecay _) hd.le
  have hh' : h = LEANFULLB.cubeRate n := hh
  simpa only [u, hh'] using hbound.mono (ENNReal.ofReal_le_ofReal hbudget) (fun _ hg => hg)

#print axioms eventual_mixed_growing_terminal

end GW.LEANFULLA
