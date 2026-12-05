import GW.LEANINT9.Main
import GW.LEANHALV2.Population

/-! Equation (11) on the radius of the current halving step. -/

open Filter MeasureTheory Set
open scoped Topology

namespace GW.LEANPRE2

open LEANG1 LEANTILT LEANUNIF LEANJ4A LEANANCH LEANQR

/-- The annular and retained radii stay inside the current halving
buffer throughout the occupied range of dyadic scales. -/
theorem eventual_preliminary_volterra_scales {D K : ℝ} (hD : 0 < D) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ Δ ∈ Icc (fittingFloor K n) (coarseRadius n),
      let L := Real.log n
      let b := Δ*L^(2/5:ℝ)
      let s := anchorScale n
      let d := halvingBuffer (8*D) n
      0 < (n:ℝ) ∧ 1 ≤ L ∧ 0 < Δ ∧ fitScale n ≤ Δ ∧ Δ/L ≤ b ∧
        b ≤ Δ*L^6 ∧ Δ*L^6 ≤ s ∧ 8*s ≤ d ∧ d ≤ D ∧ -Real.log (Δ*L^6) ≤ L := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hs₀ := hnat.eventually (LEANANN3.manuscript_scales_eventually (c := D/4) (by positivity))
  filter_upwards [hs₀] with n h Δ hΔ
  obtain ⟨hN,hL,hsep,h8,_,_,_,_⟩ := h
  let L := Real.log (n:ℝ)
  let s := anchorScale n
  let d := halvingBuffer (8*D) n
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hd : d = (D/4)/L := by dsimp [d,halvingBuffer,L]; ring
  have hdD : d ≤ D := by
    rw [hd,div_le_iff₀ hL₀]
    nlinarith only [hD, show 1 ≤ L from hL]
  have hf : fitScale n ≤ Δ :=
    (le_mul_of_one_le_left (show 0 ≤ fitScale n by exact Real.rpow_nonneg hN.le _) hK).trans (by simpa only [fittingFloor,fitScale,neg_div] using hΔ.1)
  have hf₀ : 0 < fitScale n := Real.rpow_pos_of_pos hN _
  have hΔ₀ := hf₀.trans_le hf
  have hR : Δ*L^6 ≤ s := by
    apply le_trans _ hsep
    have hδ : Δ ≤ (n:ℝ)^(-1/5:ℝ) := by simpa [coarseRadius,neg_div] using hΔ.2
    exact mul_le_mul_of_nonneg_right (by linarith [hδ,hΔ₀]) (by positivity)
  have hpow : 1 ≤ L^(2/5:ℝ) := Real.one_le_rpow hL (by norm_num)
  have hb : Δ/L ≤ Δ*L^(2/5:ℝ) :=
    (div_le_self hΔ₀.le hL).trans (le_mul_of_one_le_right hΔ₀.le hpow)
  have hb' : Δ*L^(2/5:ℝ) ≤ Δ*L^6 := by
    apply mul_le_mul_of_nonneg_left _ hΔ₀.le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hl : Real.log (fitScale n) ≤ Real.log (Δ*L^6) :=
    Real.log_le_log hf₀ (hf.trans (le_mul_of_one_le_right hΔ₀.le (one_le_pow₀ hL)))
  rw [fitScale, Real.log_rpow hN] at hl
  exact ⟨hN,hL,hΔ₀,hf,hb,hb',hR,by change 8*s ≤ d; rw [hd]; exact h8,hdD,by change -(Real.log (Δ*L^6)) ≤ L; linarith only [hl,hL₀]⟩

/-- Apply the existing Volterra theorem to the current local fit
radius. The only signed estimates used are the polynomial anchor
and the score-box estimate over the radii reached from that anchor. -/
theorem preliminary_equation11 {F φ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    {n : ℕ} {y D Δ E M C : ℝ}
    (hF : Measurable F) (hJ : Measurable J) (hφ : LEANANN.RadialBump φ)
    (hN : 0 < (n:ℝ)) (hL : 1 ≤ Real.log n) (hΔ : 0 < Δ) (hE : 0 ≤ E)
    (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hsep : Δ*(Real.log n)^6 ≤ anchorScale n)
    (hd : 8*anchorScale n ≤ halvingBuffer (8*D) n) (hdD : halvingBuffer (8*D) n ≤ D)
    (hlog : -Real.log (Δ*(Real.log n)^6) ≤ Real.log n)
    (hb₀ : Δ/Real.log n ≤ Δ*Real.log n^(2/5:ℝ))
    (hb₁ : Δ*Real.log n^(2/5:ℝ) ≤ Δ*(Real.log n)^6)
    (hfit : ∀ v, |v-y| ≤ halvingBuffer (8*D) n → |F v-v| ≤ Δ)
    (hcoarse : ∀ v, |v-y| ≤ D → |F v-v| ≤ coarseRadius n)
    (hcap : ∀ v, |symmetricRow J y v| ≤ M)
    (hrow : ∀ v, |v-y| ≤ D → |symmetricRow J y v - J (y,y)| ≤ M*|v-y|)
    (hanchor : |radialTilt (foldedRow (symmetricRow J) F y) D (anchorScale n)| ≤ C*(Δ+E))
    (hEq10 : ∀ s ∈ Icc (Δ*(Real.log n)^6) (anchorScale n),
      |2*J (y,y)*Real.log (1/s)*((∫ v in Icc (y-3*s) (y+3*s), (F v-v)*φ (|v-y|/s))/s) -
        radialTilt (fun d => J (y,y+d)*(F (y+d)-(y+d)) + J (y-d,y)*(F (y-d)-(y-d))) D s| ≤
          C*(Δ+E)) :
    |radialTilt (foldedRow (symmetricRow J) F y) D (Δ*Real.log n^(2/5:ℝ))| ≤
      2400*(C*(Δ+E)+2*M*Δ*anchorScale n+4*M*Δ*Real.log 2) +
        14*M*Δ*Real.log (Real.log n) := by
  let θ : ℝ := 1/1200
  let L := Real.log (n:ℝ)
  have hs : anchorScale n = Real.exp (-(θ*L)) := by
    rw [anchorScale, Real.rpow_def_of_pos hN]
    congr 1
    dsimp [θ,L]
    ring
  have hs₀ : 0 < anchorScale n := hs ▸ Real.exp_pos _
  have hy : symmetricRow J y y = J (y,y) := by simp [symmetricRow]
  have hJm : Measurable (symmetricRow J y) :=
    hJ.comp ((measurable_const.min measurable_id).prodMk (measurable_const.max measurable_id))
  have hSD : 3*anchorScale n ≤ D := by linarith only [hs₀,hd,hdD]
  have hlocal : ∀ v, |v-y| ≤ 2*anchorScale n → |F v-v| ≤ Δ := fun v hv =>
    hfit v (hv.trans (by linarith only [hd,hs₀]))
  have hscore (u : ℝ) (hu : u ∈ Icc (Δ*L^6) (anchorScale n)) :
      |2*symmetricRow J y y*Real.log (1/u)*annularAverage φ (foldedError F y) D u -
        radialTilt (foldedRow (symmetricRow J) F y) D u| ≤ C*(Δ+E) := by
    have hu₀ : 0 < u := (show 0 < Δ*L^6 by positivity).trans_le hu.1
    have huD : 3*u ≤ D := by linarith only [hu.2,hSD]
    rw [hy, annularAverage_eq_score_box hφ hF hu₀ huD hcoarse,
      folded_tilt_eq_annular J F hu₀.le (by linarith only [hu₀,huD])]
    exact hEq10 u hu
  rw [hs] at hanchor hscore hlocal
  have hsep' := hsep.trans_eq hs
  have hSD' : 2*Real.exp (-(θ*L)) ≤ D := by rw [← hs]; linarith only [hSD,hs₀]
  have h := fitted_population_tilt hF hJm (show 0 < θ by norm_num [θ])
    hL hΔ hM hM (show 0 ≤ C*(Δ+E) by positivity) hb₀ hb₁ hsep' hSD' hlog
    hφ hcoarse (fun v _ => hcap v) hlocal
    (fun v hv => by rw [hy]; exact hrow v hv) hanchor hscore
  rw [← hs] at h
  have hlog2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hdiag := mul_le_mul_of_nonneg_right (hcap y) (show 0 ≤ 2*(2*Δ)*Real.log 2 by positivity)
  dsimp [θ,L] at h
  nlinarith only [h,hdiag]

#print axioms eventual_preliminary_volterra_scales
#print axioms preliminary_equation11

end GW.LEANPRE2
