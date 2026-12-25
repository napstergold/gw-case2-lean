import GW.LEANFULLD.Strip
import GW.LEANFULLC.CombReturnInitialBall
import GW.LEANFULLC.RoughTiltEvent

/-! Equation (R4) for the comb, with the paper's fixed starting radius.
The cutoff is supplied by the caller so the score and the starting
estimate can use the same smooth test. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANG3 LEANMIX LEANFULLC LEANFBALL LEANJ4A LEANUNIF LEANTILT LEANINT9
open LEANQR (symmetricRow)


set_option maxHeartbeats 700000 in
theorem eventual_comb_signed_annular {D : CombDesign} (hD : D.allowed)
    {t d b₀ : ℝ} (hd : 0 < d) (hb₀ : 0 < b₀)
    (hflat : ∀ y, |y-t| ≤ d → Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore)
    {χ ω : ℝ → ℝ} (hmχ : Measurable χ) (hmω : Measurable ω)
    (hχ : ∀ r, χ r ∈ Icc 0 1) (hω : ∀ r, ω r ∈ Icc 0 1)
    (hχ₀ : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0) (hχ₁ : ∀ r, 2 ≤ r → χ r = 1)
    (hω₀ : ∀ r, 2*d ≤ r → ω r = 0) (hω₁ : ∀ r, r ≤ d → ω r = 1)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (obs : Observation) :
    ∃ C ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        RectangleCounts μ row ∧ ∀ F ∈ fits row,
          weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n ∧
          LeanHalv.fitsOn F t (2*d) (coarseRadius n) ∧
          ∀ y, |y-t| ≤ d →
            let L := Real.log n
            let S := (n : ℝ)^(-1/1000 : ℝ)
            let T := cutoffMoment (combRows D) χ ω F y S
            ∀ Δ ∈ Icc (LEANANCH.fitScale n) (2*coarseRadius n),
              (∀ x, |x-y| ≤ b₀/L → |F x-x| ≤ Δ) →
              ∀ u ∈ Icc (Δ/L) (Δ*L^6),
                |radialTilt (foldedRow (symmetricRow D.density) F y) d u -
                  Real.log (1/u)*(T/((1/1000:ℝ)*L))| ≤
                  C*(preliminaryRadius B n+Δ*(1+Real.log L)+|T| * Real.log L/L)) := by
  let J := combRows D
  let c := D.kappa / 20
  let ξ : ℝ := 1/1000
  have hξ : 0 < ξ := by norm_num [ξ]
  have hξmax : ξ < 1/5 := by norm_num [ξ]
  have hc : 0 < c := div_pos (comb_kappa_pos hD) (by norm_num)
  have hJ := comb_rows_measurable hD
  have hμJ : μ.map visitPair = originalDesign 0 1 J := hμ.trans (comb_rows_law D).symm
  obtain ⟨K,hK,hKbound⟩ := comb_density_bounds hD
  obtain ⟨H,_,hH⟩ := comb_rows_r2 hD
  have hcapp (p : ℝ × ℝ) : J p ∈ Icc 0 K := hKbound (min p.1 p.2,max p.1 p.2)
  have hcentre : |t-t| ≤ d := by rw [sub_self,abs_zero]; exact hd.le
  have hleft' {y : ℝ} (hy : |y-t| ≤ d) : 0 < y-2*d :=
    (by norm_num : (0 : ℝ) < 325/1000).trans_le (hflat y hy (left_mem_Icc.mpr (by linarith))).1
  have hright' {y : ℝ} (hy : |y-t| ≤ d) : y+2*d < 1 :=
    (hflat y hy (right_mem_Icc.mpr (by linarith))).2.trans_lt (by norm_num)
  have hreg (y : ℝ) (hy : y ∈ Icc (t-d) (t+d)) :
      HolderOnWith 0 1 J (Icc (y-d) (y+d) ×ˢ Icc (y-d) (y+d)) := by
    have hy' : |y-t| ≤ d := abs_le.2 ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have hsub : Icc (y-d) (y+d) ⊆ combAnchorFlatCore :=
      (Icc_subset_Icc (by linarith) (by linarith)).trans (hflat y hy')
    have hconst (p : ℝ × ℝ) (hp : p ∈ Icc (y-d) (y+d) ×ˢ Icc (y-d) (y+d)) : J p = D.kappa :=
      comb_anchor_flat_row hD (hsub hp.2) (hsub hp.1)
    intro p hp q hq
    rw [hconst p hp,hconst q hq,edist_self]
    exact zero_le _
  obtain ⟨φ,hφ,Q,hQ,hscore⟩ := holder_score_uniform_on_rough_event μ hJ hμJ
    (fun p => (hcapp p).1) (comb_rows_symmetric D)
    hd hc hb₀ (hleft' hcentre) (hright' hcentre) hK.le (fun p _ => (hcapp p).2)
    hreg (by norm_num) (by norm_num) hξ hξmax
    (Eventually.of_forall fun x _ => hH x)
    (fun x hx => comb_flat_visit_floor hD x (hflat t hcentre hx))
  let C := 2*(4*K+K/(d*Real.sqrt c)+Q+2*(0:ℝ)/1+4*K*Real.log 2)/ξ + 14*K + 7/ξ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,fun ε hε => ?_⟩
  obtain ⟨B,hB,hball⟩ := eventual_comb_return_initial_ball hD μ hμ obs hε
  refine ⟨B,hB,?_⟩
  have hscales := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (holder_manuscript_uniform_inputs hb₀ hd hξ hξmax)
  filter_upwards [hball,hscore,hscales] with n hball hscore hscales
  let L := Real.log n
  let S := (n : ℝ)^(-1/1000 : ℝ)
  let E := preliminaryRadius B n
  obtain ⟨hn,hL,hbuf,_,_,hSbuf,hstart,_,_⟩ := hscales
  have hpow : S = Real.exp (-(ξ*L)) := by
    simpa only [S,L,ξ,neg_div] using (power_cutoff_eq_log_radius (θ := ξ) hn)
  have hcoarse : (n : ℝ)^(-1/5 : ℝ) = coarseRadius n := by simp only [coarseRadius,neg_div]
  rw [hcoarse] at hstart
  refine hball.mono le_rfl ?_
  intro row ⟨hrect,hball⟩
  refine ⟨hrect,fun F hF => ?_⟩
  obtain ⟨hweight,hcoarseF⟩ := hball F hF
  have hfit : LeanHalv.fitsOn F t (2*d) (coarseRadius n) := by
    intro x hx
    have h := hflat t hcentre hx
    exact hcoarseF x ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨hweight,hfit,fun y hy Δ hΔ hlocal u hu => ?_⟩
  have hy' : y ∈ Icc (t-d) (t+d) := by
    have h := abs_le.mp hy
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hj : 0 < J (y,y) := by
    have hh := hflat y hy (show y ∈ Icc (y-2*d) (y+2*d) from ⟨by linarith,by linarith⟩)
    rw [show J (y,y) = D.kappa from comb_anchor_flat_row hD hh hh]
    exact comb_kappa_pos hD
  have hE : 0 ≤ E := (Real.sqrt_nonneg _).trans hweight
  have hΔ₀ : 0 < Δ := (Real.rpow_pos_of_pos hn _).trans_le hΔ.1
  have hstart' : Δ*L^6 ≤ Real.exp (-(ξ*L)) := by
    rw [← hpow]
    have hstart₀ : 2*coarseRadius n*L^6 ≤ S := by
      simpa only [L,S,ξ,neg_div] using hstart
    exact (mul_le_mul_of_nonneg_right hΔ.2 (by positivity)).trans hstart₀
  have hclock : -Real.log (Δ*L^6) ≤ L := by
    have hL6 : 1 ≤ L^6 := one_le_pow₀ hL
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hn (-1/3 : ℝ)) (hΔ.1.trans
      (le_mul_of_one_le_right hΔ₀.le hL6))
    change Real.log ((n : ℝ)^(-1/3 : ℝ)) ≤ _ at hh
    rw [Real.log_rpow hn] at hh
    linarith
  have hfloory : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc (y-2*d) (y+2*d)),
      c ≤ visitWeight J x :=
    (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun x hx =>
      comb_flat_visit_floor hD x (hflat y hy hx)
  have hb : 2*Real.exp (-(ξ*L)) ≤ b₀/L := by
    rw [← hpow]
    have hSbuf₀ : 8*S ≤ b₀/L := by simpa only [L,S,ξ,neg_div] using hSbuf
    have hSpos : 0 < S := Real.rpow_pos_of_pos hn _
    linarith only [hSbuf₀,hSpos]
  have hR4 := signed_estimate_from_uniform_score μ hJ hμJ hK.le
    (fun p _ => (abs_of_nonneg (hcapp p).1).trans_le (hcapp p).2)
    (hleft' hy) (hright' hy) (hreg y hy') hj (by norm_num) hξ hL hΔ₀ hc hfloory
    hF.1 hE hweight hQ hlocal hb hbuf hstart' hclock hu hφ hmχ hmω hχ hω hχ₀ hχ₁ hω₁
    (fun r hr => hω₀ r hr.le)
    (fun s hs => hscore y hy' row hrect F hF E hE hweight hfit Δ hΔ hlocal
      s ⟨hs.1,by rw [show (n : ℝ)^(-ξ) = Real.exp (-(ξ*L)) from power_cutoff_eq_log_radius hn]; exact hs.2⟩)
  simpa only [← hpow, E, C, NNReal.coe_zero, NNReal.coe_one, ξ, L, S] using hR4

#print axioms eventual_comb_signed_annular

end GW.LEANFULLD
