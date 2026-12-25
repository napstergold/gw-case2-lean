import GW.LEANFULLA.AnnularBump
import GW.LEANFULLA.AnnularDesign
import GW.LEANFULLA.AnnularEnergy
import GW.LEANFULLA.AnnularEquation
import GW.LEANFULLA.ProfileWeakScore

/-! Equation (S.10) on the preliminary fitting ball, with the radius and
center allowed to vary on the common rectangle event. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX (cellBase reducedLikelihood)
open LEANK1B (weakScore)
open private annularScore_bound from GW.LEANFULLA.AnnularScore
open LEANQR (symmetricRow)
open LEANFBALL (weightedError)
open LEANJ4A (coarseRadius)
open LEANANCH (anchorScale fitScale)
open LEANTILT (annularAverage foldedError foldedRow radialTilt)

open private supportedPair_eq from GW.LEANFULLA.AnnularDesign
open private supportedPair symmetricRow_comm from GW.LEANFULLA.AnchorGeometry
open private ordered_subset_closed from GW.LEANFULLA.Marginals

private abbrev I := Icc (0 : ℝ) 1

private theorem supported_tilt_eq {J : ℝ × ℝ → ℝ} (F : ℝ → ℝ)
    {y s D : ℝ} (hs : 0 ≤ s) (hsD : s ≤ D) (hy₀ : 0 < y-D) (hy₁ : y+D < 1) :
    radialTilt (fun d => supportedPair J (y,y+d)*(F (y+d)-(y+d)) +
      supportedPair J (y-d,y)*(F (y-d)-(y-d))) D s =
        radialTilt (foldedRow (symmetricRow J) F y) D s := by
  unfold radialTilt
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hsD]
  intro d hd
  have hd₀ : 0 ≤ d := hs.trans hd.1
  have hy : y ∈ I := ⟨by linarith, by linarith⟩
  have hp : y+d ∈ I := ⟨by linarith, by linarith [hd.2]⟩
  have hm : y-d ∈ I := ⟨by linarith [hd.2], by linarith⟩
  have hyhp : y ≤ y+d := by linarith
  have hmhy : y-d ≤ y := by linarith
  simp only [supportedPair_eq J (show (y,y+d) ∈ closedTriangle 0 1 from ⟨hy, hp, hyhp⟩),
    supportedPair_eq J (show (y-d,y) ∈ closedTriangle 0 1 from ⟨hm, hy, hmhy⟩),
    foldedRow, symmetricRow, min_eq_left hyhp, max_eq_right hyhp, min_eq_right hmhy, max_eq_left hmhy]

set_option maxHeartbeats 900000 in
/-- The smooth mixed design supplies all deterministic inputs of (S.10).
The constant and the sample-size threshold work for every eligible center,
local error bound, radius and maximizing CDF. -/
theorem mixed_annular_equation_uniform_of_stationary {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    [IsFiniteMeasure (cellBase (transformDesign η hH hI))]
    [IsProbabilityMeasure (cellLaw (transformDesign η hH hI))]
    {y₀ D κ c : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hc : 0 < c)
    (hlo : 0 < y₀-4*D) (hhi : y₀+4*D < 1)
    (hpositive : ∀ x v, |x-y₀| ≤ 4*D → |v-y₀| ≤ 4*D → κ ≤ symmetricRow J x v) :
    let μ := transformDesign η hH hI
    ∃ φ : ℝ → ℝ, LEANANN.RadialBump φ ∧ ∃ C ≥ (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ y, |y-y₀| ≤ D → ∀ row : CellSample n,
      (∀ i, row i ∈ legalCells) → RectangleCounts μ row →
      ∀ F, IsCDF F →
      let L := Real.log n
      let b := c/L
      let δ := coarseRadius n
      ∀ Δ ∈ Icc (fitScale n) (2*δ),
        (∀ t, |t-y| ≤ b → |F t-t| ≤ Δ) →
        (∀ t, |t-y| ∈ Ioc b D → |F t-t| ≤ δ) →
        ∀ s ∈ Icc (Δ*L^6) (anchorScale n),
          (∀ ψ : ℝ → ℝ,
            (∀ u, HasDerivAt (fun v => φ (|v-y|/s)) (ψ u) u) → Continuous ψ →
            (∃ U : ℝ, ∀ u, |ψ u| ≤ U) → φ (|0-y|/s) = 0 → φ (|1-y|/s) = 0 →
            ∑ i, weakScore (LEANTILT2.score ψ) F (row i) = 0) →
          |2*J (y,y)*Real.log (1/s)*annularAverage φ (foldedError F y) D s -
            radialTilt (foldedRow (symmetricRow J) F y) D s| ≤ C*(Δ+weightedError μ F) := by
  let μ := transformDesign η hH hI
  let P := supportedPair J
  let m := mixedVisitWeight s₀ s₁ J
  obtain ⟨hbase, hlm, hrm, hP, C, hC, hcap₀, hcap₁, hcapP⟩ :=
    mixed_annular_supported_base hm hH hI hd
  obtain ⟨φ, hφ, K, hK, hbump⟩ := mixed_scaled_annular_bump
  obtain ⟨A, hA, hcharts⟩ := mixed_annular_row_comparisons hd.2.2.1
  obtain ⟨M, hM, _, _, hcap, hweight⟩ := mixed_anchor_row_weights hd.2.2.1 hd.2.2.2.1
    hd.2.2.2.2.1 hd.2.2.2.2.2.1
  let W := max 1 (1/Real.sqrt (κ*D))
  let H' := Real.sqrt (4*M)
  let U := 8+4/D
  let V := 972*K + 18*(3*K/(D/4)) + (1+U+U+U*U)*(3*K)/(D/4)
  let Bpop := (200*V*(Real.sqrt (4096*C)+1))*(7+6)
  let Bchart := 6*(C*(6*K+4*K*(1/2+1))+(5/4 : ℝ)*(6*A+12*C)*K)
  let B := K/(D/4)
  let Q := Bpop + 512*C*K + 48*B*C + 12*B*H' + 2*Bchart + A*D +
    2*M*|Real.log (D/8)| + 2*C*Real.log 8
  have hQ : 0 ≤ Q := by dsimp [Q, Bpop, Bchart, B, V, U, H']; positivity
  have hW : 1 ≤ W := le_max_left _ _
  refine ⟨φ, hφ, Q*W, mul_nonneg hQ (zero_le_one.trans hW), ?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hnat.eventually (LEANANN3.manuscript_annular_uniform_inputs hc hD),
    eventually_gt_atTop (1 : ℕ)] with n hinputs hn
  dsimp only at hinputs
  intro y hy row hlegal hrect F hF
  dsimp only
  intro Δ hΔ hlocal hcoarse s hs hstationary
  let L := Real.log n
  let b := c/L
  let δ := coarseRadius n
  let E₀ := weightedError μ F
  let E := W*E₀
  obtain ⟨hn₀, hL, hbD, hδ, hδb, hscale⟩ := hinputs
  have hδ' : 0 ≤ δ := by simpa only [δ, coarseRadius, neg_div] using hδ
  have hδb' : δ ≤ b/16 := by simpa only [δ, b, coarseRadius, neg_div] using hδb
  obtain ⟨hs₀, hsb, hΔs, hwide, hroot, houter⟩ := hscale Δ s hΔ.1 hs.1 hs.2
  have houter' : 16*δ^2/b ≤ Δ := by simpa only [δ, b, coarseRadius, neg_div] using houter
  have hΔ₀ : 0 ≤ Δ := (Real.rpow_nonneg hn₀.le _).trans hΔ.1
  have hyy₀ : 0 < y-D := by linarith [(abs_le.mp hy).1]
  have hyy₁ : y+2*D < 1 := by linarith [(abs_le.mp hy).2]
  have hyy' : y+D < 1 := by linarith
  have hyI : y ∈ I := ⟨by linarith, by linarith⟩
  have hclose (x : ℝ) (hx : x ∈ Icc (y-D) (y+2*D)) : |x-y₀| ≤ 4*D := by
    rw [show x-y₀ = (x-y)+(y-y₀) by ring]
    exact (abs_add_le _ _).trans (by
      have hx' : |x-y| ≤ 2*D := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      linarith)
  let w : LEANANN2.AnnularWindow y s D := ⟨hs₀, hsb.trans hbD, hyy₀.le, hyy'.le⟩
  obtain ⟨hLp, hE, hEp, hEm⟩ :=
    mixed_annular_energy hm hH hI hd (isCDF_valid hF) (show 0 ≤ b by positivity) hbD
      hD hκ hyy₀.le hyy₁.le (fun x hx v hv => hpositive x v (hclose x hx) (hclose v hv))
  obtain ⟨ψ, ψ₁, ψ₂, hφz, hψz, hder, hψ, hψ₁, hc₂, h₀, h₁, h₂, h₃, hφpos, hφnorm⟩ :=
    hbump y hs₀
  obtain ⟨hplus, hminus, hrow⟩ := hcharts hs₀ w.near_le_outer hyy₀ hyy'
  have hJL (p : ℝ × ℝ) (hp : p ∈ LEANG1.orderedTriangle 0 1) :
      |P p| ≤ H'*Real.sqrt (m p.1) := by
    have hp' := ordered_subset_closed hp
    change |supportedPair J p| ≤ _
    rw [supportedPair_eq J hp']
    simpa only [symmetricRow, min_eq_left hp'.2.2, max_eq_right hp'.2.2] using
      (hweight p.1 hp'.1 p.2 hp'.2.1).1
  have hJR (p : ℝ × ℝ) (hp : p ∈ LEANG1.orderedTriangle 0 1) :
      |P p| ≤ H'*Real.sqrt (m p.2) := by
    have hp' := ordered_subset_closed hp
    change |supportedPair J p| ≤ _
    rw [supportedPair_eq J hp']
    have hw := (hweight p.2 hp'.2.1 p.1 hp'.1).1
    rw [symmetricRow_comm J p.2 p.1] at hw
    simpa only [symmetricRow, min_eq_left hp'.2.2, max_eq_right hp'.2.2] using hw
  have hderc := continuous_iff_continuousAt.mpr fun u => (hψ u).continuousAt
  have htest₀ := hφz 0
    ((show 2*s < -(0-y) by linarith [w.near_le_outer]).trans_le (neg_le_abs _))
  have htest₁ := hφz 1
    ((show 2*s < 1-y by linarith [w.near_le_outer]).trans_le (le_abs_self _))
  have hzero := hstationary ψ hder hderc ⟨K/s, h₁⟩ htest₀ htest₁
  have heq := mixed_annular_equation_of_stationary_fitting_balls (m := m)
    row μ hbase hlm hrm hP w hyy₀ hyy' hsb hbD (by omega) hL hΔ.1 hs.1 hΔs hδ' hδb' hΔ.2
    hroot houter' hwide hC hK hA (Real.sqrt_nonneg (4*M)) hF hlegal hrect hlocal hcoarse
    hφz hψz hzero hder hψ hψ₁ hc₂ h₀ h₁ h₂ h₃ hφpos hφnorm hcap₀ hcap₁ hcapP
    hJL hJR hLp hE hEp hEm hplus hminus hrow
  have hfitD (t : ℝ) (ht : |t-y| ≤ D) : |F t-t| ≤ max Δ δ := by
    by_cases hb : |t-y| ≤ b
    · exact (hlocal t hb).trans (le_max_left _ _)
    · exact (hcoarse t ⟨lt_of_not_ge hb, ht⟩).trans (le_max_right _ _)
  have havg := LEANUNIF.annularAverage_eq_score_box hφ hF.1.measurable hs₀
    (show 3*s ≤ D by linarith [w.near_le_outer]) hfitD
  have hdiag : (y,y) ∈ closedTriangle 0 1 := ⟨hyI, hyI, le_rfl⟩
  dsimp only at heq
  rw [supportedPair_eq J hdiag, supported_tilt_eq F hs₀.le (by linarith [w.near_le_outer]) hyy₀ hyy',
    ← havg] at heq
  refine heq.trans ?_
  have hlog : |2*J (y,y)*Real.log (D/8)| ≤ 2*M*|Real.log (D/8)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcap _ hdiag) (by norm_num))
      (abs_nonneg _)
  have hE₀ : 0 ≤ E₀ := Real.sqrt_nonneg _
  have hsum : Δ+E ≤ W*(Δ+E₀) := by
    rw [mul_add]
    exact add_le_add_right (le_mul_of_one_le_left hΔ₀ hW) _
  calc
    _ ≤ Q*(Δ+E) := by
      apply mul_le_mul_of_nonneg_right _ (add_nonneg hΔ₀ (mul_nonneg (zero_le_one.trans hW) hE₀))
      dsimp only [Q, Bpop, Bchart, B, U, V]
      linarith only [hlog]
    _ ≤ Q*(W*(Δ+E₀)) := mul_le_mul_of_nonneg_left hsum hQ
    _ = _ := by rw [mul_assoc]

theorem mixed_annular_equation_uniform {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    [IsFiniteMeasure (cellBase (transformDesign η hH hI))]
    [IsProbabilityMeasure (cellLaw (transformDesign η hH hI))]
    {y₀ D κ c : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hc : 0 < c)
    (hlo : 0 < y₀-4*D) (hhi : y₀+4*D < 1)
    (hpositive : ∀ x v, |x-y₀| ≤ 4*D → |v-y₀| ≤ 4*D → κ ≤ symmetricRow J x v) :
    let μ := transformDesign η hH hI
    ∃ φ : ℝ → ℝ, LEANANN.RadialBump φ ∧ ∃ C ≥ (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ y, |y-y₀| ≤ D → ∀ row : CellSample n,
      (∀ i, row i ∈ legalCells) → RectangleCounts μ row →
      ∀ F ∈ maximizingFits reducedLikelihood row,
      let L := Real.log n
      let b := c/L
      let δ := coarseRadius n
      ∀ Δ ∈ Icc (fitScale n) (2*δ),
        (∀ t, |t-y| ≤ b → |F t-t| ≤ Δ) →
        (∀ t, |t-y| ∈ Ioc b D → |F t-t| ≤ δ) →
        ∀ s ∈ Icc (Δ*L^6) (anchorScale n),
          |2*J (y,y)*Real.log (1/s)*annularAverage φ (foldedError F y) D s -
            radialTilt (foldedRow (symmetricRow J) F y) D s| ≤ C*(Δ+weightedError μ F) := by
  obtain ⟨φ, hφ, C, hC, hevent⟩ :=
    mixed_annular_equation_uniform_of_stationary hm hH hI hd hD hκ hc hlo hhi hpositive
  refine ⟨φ, hφ, C, hC, hevent.mono fun n hevent y hy row hlegal hrect F hF => ?_⟩
  dsimp only
  intro Δ hΔ hlocal hcoarse s hs
  apply hevent y hy row hlegal hrect F hF.1 Δ hΔ hlocal hcoarse s hs
  intro ψ hder hψ hbound hzero₀ hzero₁
  obtain ⟨U, hU⟩ := hbound
  exact mixed_sample_weak_score_zero hF hlegal
    (continuous_iff_continuousAt.mpr fun u => (hder u).continuousAt) hzero₀ hzero₁
    (fun u _ v _ => (LEANTILT2.gap_mul_score hder hψ u v).symm)
    (fun u _ v _ => annularScore_bound hU u v)

/-- The annular equation holds at a true-pinned maximum whenever
the test's annulus misses the pin. -/
theorem pinned_annular_equation_uniform {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    [IsFiniteMeasure (cellBase (transformDesign η hH hI))]
    [IsProbabilityMeasure (cellLaw (transformDesign η hH hI))]
    {y₀ D κ c : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hc : 0 < c)
    (hlo : 0 < y₀-4*D) (hhi : y₀+4*D < 1)
    (hpositive : ∀ x v, |x-y₀| ≤ 4*D → |v-y₀| ≤ 4*D → κ ≤ symmetricRow J x v) :
    let μ := transformDesign η hH hI
    ∃ φ : ℝ → ℝ, LEANANN.RadialBump φ ∧ ∃ C ≥ (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ y, |y-y₀| ≤ D → ∀ row : CellSample n,
      (∀ i, row i ∈ legalCells) → RectangleCounts μ row →
      ∀ F, IsCDF F → F y₀ = y₀ →
        (∀ G, IsCDF G → G y₀ = y₀ → reducedLikelihood row G ≤ reducedLikelihood row F) →
        F ∈ superlevel row →
      let L := Real.log n
      let b := c/L
      let δ := coarseRadius n
      ∀ Δ ∈ Icc (fitScale n) (2*δ),
        (∀ t, |t-y| ≤ b → |F t-t| ≤ Δ) →
        (∀ t, |t-y| ∈ Ioc b D → |F t-t| ≤ δ) →
        ∀ s ∈ Icc (Δ*L^6) (anchorScale n), ¬(s ≤ |y₀-y| ∧ |y₀-y| ≤ 2*s) →
          |2*J (y,y)*Real.log (1/s)*annularAverage φ (foldedError F y) D s -
            radialTilt (foldedRow (symmetricRow J) F y) D s| ≤ C*(Δ+weightedError μ F) := by
  obtain ⟨φ, hφ, C, hC, hevent⟩ :=
    mixed_annular_equation_uniform_of_stationary hm hH hI hd hD hκ hc hlo hhi hpositive
  refine ⟨φ, hφ, C, hC, ?_⟩
  filter_upwards [hevent, eventually_gt_atTop (1 : ℕ)] with n hevent hn
  intro y hy row hlegal hrect F hF hpin hmax hsup
  dsimp only
  intro Δ hΔ hlocal hcoarse s hs hout
  apply hevent y hy row hlegal hrect F hF Δ hΔ hlocal hcoarse s hs
  intro ψ hder hψ hbound hzero₀ hzero₁
  obtain ⟨U, hU⟩ := hbound
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast hn
  have hΔpos : 0 < Δ := (Real.rpow_pos_of_pos (zero_lt_one.trans hn₁) _).trans_le hΔ.1
  have hs₀ : 0 < s := (mul_pos hΔpos (pow_pos (Real.log_pos hn₁) 6)).trans_le hs.1
  have hpin₀ : φ (|y₀-y|/s) = 0 := by
    apply hφ.zero_off_band
    by_cases hl : s ≤ |y₀-y|
    · exact Or.inr ((le_div_iff₀ hs₀).mpr (le_of_not_ge fun hr => hout ⟨hl, hr⟩))
    · exact Or.inl ((div_le_iff₀ hs₀).mpr (by linarith [lt_of_not_ge hl]))
  exact pinned_sample_weak_score_zero hF hpin hmax hsup hlegal
    (continuous_iff_continuousAt.mpr fun u => (hder u).continuousAt) hzero₀ hzero₁ hpin₀
    (fun u _ v _ => (LEANTILT2.gap_mul_score hder hψ u v).symm)
    (fun u _ v _ => annularScore_bound hU u v)

#print axioms mixed_annular_equation_uniform_of_stationary
#print axioms mixed_annular_equation_uniform
#print axioms pinned_annular_equation_uniform

end GW.LEANFULLA
