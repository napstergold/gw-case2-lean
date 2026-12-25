import GW.LEANFULLC.RoughHalving
import GW.LEANFULLC.WindowTiltRate

/-! The exterior tilt is negligible on the final window, on an event
that also provides the local and weighted fitting bounds. -/

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace GW.LEANFULLC

open LEANANCH LEANFBALL LEANG1 LEANG3 LEANI1 LEANJ4A LEANMIX LEANTILT

private abbrev I := Icc (0 : ℝ) 1

set_option maxHeartbeats 800000 in
/-- The consequence of (R4) at the final cutoff, simultaneously for every
maximizing fit. The final fitting ball supplies the shrinking trial buffer. -/
theorem eventual_rough_window_tilt
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (obs : Observation)
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hJ₀ : ∀ p ∈ I ×ˢ I, 0 ≤ J p) (hsym : ∀ x u, J (x,u) = J (u,x))
    {t width v K H M α : ℝ} {A γ : ℝ≥0}
    (ht : t ∈ Ioo 0 1) (hj : 0 < J (t,t)) (hwidth : 0 < width) (hv : 0 < v)
    (hK : 0 ≤ K) (hcap : ∀ p ∈ I ×ˢ I, J p ≤ K)
    (hreg : HolderOnWith A γ J (diagonalStrip width)) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hshift : ∀ s : ℝ, 0 < s → s < 1 →
      (∫ x in Icc 0 (1-s), visitRowIncrement J (x+s,x)) ≤ M*s^(γ : ℝ))
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (t-v) (t+v) → RowIntegralBound J x H)
    (hα₀ : 1/3 < α) (hα₁ : α < 1/2) :
    ∃ d > 0, ∃ D > 0, D ≤ d ∧ 0 ≤ t-4*D ∧ t+4*D ≤ 1 ∧ 4*D ≤ width ∧ 2*D ≤ v ∧
      (∀ x u, |x-t| ≤ 4*D → |u-t| ≤ 4*D →
        nonnegativeVisits J (t,t)/2 ≤ nonnegativeVisits J (x,u)) ∧
      ∃ Q > 0, ∀ ε > (0 : ℝ), ∀ θ > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop,
        Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
          ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) t d B Q n F ∧
          |radialTilt (foldedRow (fun x u => nonnegativeVisits J (x,u)) F t) D (cutoff α n)| ≤
            θ*(scale n*Real.log n)) := by
  obtain ⟨d,hd,Q,hQ,hfit⟩ := eventual_rough_local_fitting μ obs hJ hμ hJ₀ hsym
    ht hj hwidth hv hK hcap hreg hγ₀ hγ₁ hshift hR2
  let v' := min v d
  have hv' : 0 < v' := lt_min hv hd
  have hR2' := hR2.mono fun x hx (h : x ∈ Icc (t-v') (t+v')) =>
    hx ⟨by linarith [h.1,min_le_left v d],by linarith [h.2,min_le_left v d]⟩
  obtain ⟨D,hD,hlo,hhi,hDw,hDv,hsquare,htilt⟩ := eventual_rough_joint_tilt μ obs hJ hμ hJ₀ hsym
    ht hj hwidth hv' hK hcap hreg hγ₀ hγ₁ hshift hR2'
  have hDvd : D ≤ d := by linarith [hDv.trans (min_le_right v d)]
  obtain ⟨χ,ω,C,hC,htilt⟩ := htilt 1 one_pos
  let ξ : ℝ := 1/(12*(1+768/(((γ : ℝ)/(1+γ))*γ)))
  have hξ : 0 < ξ := by
    have hγ : 0 < (γ : ℝ) := NNReal.coe_pos.2 hγ₀
    dsimp [ξ]
    positivity
  let Q' := max 1 Q
  have hQ' : 1 ≤ Q' := le_max_left _ _
  refine ⟨d,hd,D,hD,hDvd,hlo,hhi,hDw,hDv.trans (min_le_left v d),hsquare,Q,hQ,fun ε hε θ hθ => ?_⟩
  obtain ⟨B,hB,hfit⟩ := hfit (ε/2) (half_pos hε)
  obtain ⟨B',hB',htilt⟩ := htilt (ε/2) (half_pos hε) 1 one_pos
  refine ⟨B,hB,?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hLmin := hlog.eventually_ge_atTop (max Q' (1/d))
  have hcoarse := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/15)).comp hnat).eventually_ge_atTop Q'
  have hgeom := eventually_cutoff_geometry (α := α) (z := 0) (R := 0) ht.1 ht.2 (by linarith)
  filter_upwards [hfit,htilt,hLmin,hcoarse,hgeom,hnat.eventually_gt_atTop 1,
    eventual_rough_window_tilt_budget hξ hB'.le hC hQ' hθ] with n hfit htilt hLmin hpow hgeom hn hrate
  let L := Real.log (n : ℝ)
  let h := fitScale (n : ℝ)
  let Δ := Q'*h
  let u := cutoff α n
  have hL : 0 < L := Real.log_pos hn
  have hL₁ : 1 ≤ L := hQ'.trans ((le_max_left Q' (1/d)).trans hLmin)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hh : 0 < h := Real.rpow_pos_of_pos hn₀ _
  have hd' : 1/L ≤ d := by
    apply (div_le_iff₀ hL).2
    exact (div_le_iff₀ hd).mp ((le_max_right Q' (1/d)).trans hLmin) |>.trans_eq (mul_comm L d)
  have hΔ₁ : h ≤ Δ := le_mul_of_one_le_left hh.le hQ'
  have hΔ₂ : Δ ≤ coarseRadius n := calc
    _ ≤ (n : ℝ)^(2/15:ℝ)*h := mul_le_mul_of_nonneg_right hpow hh.le
    _ = _ := by rw [show h = (n : ℝ)^(-1/3:ℝ) from rfl, ← Real.rpow_add hn₀, coarseRadius]; norm_num
  have hu : u = h*L^(α-1/3) := by
    change cutoff α n = h*L^(α-1/3)
    rw [show h = cutoff (1/3) n from (cutoff_one_third_eq_fitScale hn).symm]
    simp only [cutoff]
    change scale n * L^α = scale n * L^(1/3:ℝ) * L^(α-1/3)
    rw [mul_assoc,← Real.rpow_add hL,show (1/3:ℝ)+(α-1/3) = α by ring]
  have hul : Δ/L ≤ u := by
    calc
      _ ≤ h := (div_le_iff₀ hL).2 (by
        dsimp [Δ]
        rw [mul_comm Q' h]
        exact mul_le_mul_of_nonneg_left ((le_max_left Q' (1/d)).trans hLmin) hh.le)
      _ ≤ _ := hu ▸ le_mul_of_one_le_right hh.le (Real.one_le_rpow hL₁ (by linarith))
  have huu : u ≤ Δ*L^6 := by
    rw [hu,← Real.rpow_natCast]
    exact mul_le_mul hΔ₁ (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num; linarith))
      (Real.rpow_nonneg hL.le _) (hh.le.trans hΔ₁)
  have hhalf := half_pos hε
  have hsum : ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hhalf.le hhalf.le,add_halves]
  refine (hfit.union htilt).mono hsum.le ?_
  rintro row ⟨hfit,_,htilt⟩ F hF
  have hf := hfit F hF
  refine ⟨hf,?_⟩
  have hlocal (x : ℝ) (hx : |x-t| ≤ 1/L) : |F x-x| ≤ Δ := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hx.trans hd')
    have hbound := hf.2 x ⟨by linarith,by linarith⟩
    exact hbound.trans (by
      simpa only [fittingFloor,Δ,h,fitScale,neg_div] using
        (mul_le_mul_of_nonneg_right (le_max_right 1 Q) hh.le))
  have hcenter : t ∈ Icc (t-D) (t+D) := ⟨by linarith,by linarith⟩
  obtain ⟨hT,hannular⟩ := (htilt F hF).2.2 t hcenter
  have hR4 := (hannular Δ ⟨hΔ₁,hΔ₂.trans (le_mul_of_one_le_left (hh.le.trans (hΔ₁.trans hΔ₂))
    (by norm_num))⟩ hlocal u ⟨hul,huu⟩).1
  exact hrate _ _ u (by simpa only [one_mul] using hT) hul (hgeom.2.1.trans ht.2.le)
    (by simpa only [preliminaryRadius,fitScale,neg_div,ξ,u,Δ,h,L] using hR4)

#print axioms eventual_rough_window_tilt

end GW.LEANFULLC
