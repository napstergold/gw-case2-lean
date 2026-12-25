import GW.LEANFULLC.RoughTiltEvent
import GW.LEANFULLC.StartingEvent
import GW.LEANFULLC.TiltBudget
import GW.LEANFULLC.ProbabilityRepresentative

/-! The starting and annular estimates use the same test, on the same
measurable event, at the exponent chosen in S6.3. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLC

open LEANFBALL LEANG1 LEANINT9 LEANJ4A LEANMIX LEANTILT LEANUNIF

private abbrev I := LEANANC.unitInterval

set_option maxHeartbeats 700000 in
/-- The first consequence of (R4) before the signed prefix comparisons.
The bound is uniform over both the dyadic trial sizes and the fits. -/
theorem eventual_rough_joint_tilt
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (obs : Observation)
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hJ₀ : ∀ p ∈ I ×ˢ I, 0 ≤ J p) (hsym : ∀ x u, J (x,u) = J (u,x))
    {t width v K H M : ℝ} {A γ : ℝ≥0}
    (ht : t ∈ Ioo 0 1) (hj : 0 < J (t,t)) (hwidth : 0 < width) (hv : 0 < v)
    (hK : 0 ≤ K) (hcap : ∀ p ∈ I ×ˢ I, J p ≤ K)
    (hreg : HolderOnWith A γ J (diagonalStrip width)) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hshift : ∀ s : ℝ, 0 < s → s < 1 →
      (∫ x in Icc 0 (1-s), visitRowIncrement J (x+s,x)) ≤ M*s^(γ : ℝ))
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (t-v) (t+v) → RowIntegralBound J x H) :
    let Jpos := nonnegativeVisits J
    let α := (γ : ℝ)/(1+γ)
    let P := 1+768/(α*γ)
    let ξ := 1/(12*P)
    ∃ D > 0, 0 ≤ t-4*D ∧ t+4*D ≤ 1 ∧ 4*D ≤ width ∧ 2*D ≤ v ∧
      (∀ x v, |x-t| ≤ 4*D → |v-t| ≤ 4*D → Jpos (t,t)/2 ≤ Jpos (x,v)) ∧
      ∀ b₀ > (0 : ℝ), ∃ (χ ω : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      ∀ ε > (0 : ℝ), ∀ a > (0 : ℝ), ∃ B > 0, ∀ᶠ n : ℕ in atTop,
        LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
          RectangleCounts μ row ∧ ∀ F ∈ fits row,
          weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n ∧
          LeanHalv.fitsOn F t (2*D) (coarseRadius n) ∧
          ∀ y ∈ Icc (t-D) (t+D),
          let L := Real.log n
          let T := cutoffMoment Jpos χ ω F y (Real.exp (-(ξ*L)))
          |T| ≤ a*LEANANCH.fitScale n ∧
          ∀ Δ ∈ Icc (LEANANCH.fitScale n) (2*coarseRadius n),
            (∀ x, |x-y| ≤ b₀/L → |F x-x| ≤ Δ) →
            ∀ u ∈ Icc (Δ/L) (Δ*L^6),
              let Y := radialTilt (foldedRow (fun x w => Jpos (x,w)) F y) D u
              |Y-Real.log (1/u)*(T/(ξ*L))| ≤
                C*(preliminaryRadius B n+Δ*(1+Real.log L)+|T| * Real.log L/L) ∧
              |Y| ≤ a*(Δ*L)) := by
  intro Jpos α P ξ
  obtain ⟨hJpos,hJpos₀,hsympos,heq,hlaw⟩ := nonnegativeVisits_data hJ hsym hJ₀
  change EqOn Jpos J (I ×ˢ I) at heq
  have hμpos : μ.map visitPair = originalDesign 0 1 Jpos := hμ.trans hlaw.symm
  have hjpos : 0 < Jpos (t,t) := by
    rw [heq (show (t,t) ∈ I ×ˢ I from ⟨Ioo_subset_Icc_self ht,Ioo_subset_Icc_self ht⟩)]
    exact hj
  have hcappos (p) (hp : p ∈ I ×ˢ I) : Jpos p ≤ K := (heq hp).le.trans (hcap p hp)
  have hregpos : HolderOnWith A γ Jpos (diagonalStrip width) := by
    intro p hp q hq
    rw [heq hp.1, heq hq.1]
    exact hreg p hp q hq
  have hshiftpos (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
      (∫ x in Icc 0 (1-s), visitRowIncrement Jpos (x+s,x)) ≤ M*s^(γ : ℝ) := by
    refine (setIntegral_congr_fun measurableSet_Icc ?_).le.trans (hshift s hs hs')
    intro x hx
    exact visitRowIncrement_congr_square heq ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨hx.1, by linarith [hx.2]⟩
  have hR2pos : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (t-v) (t+v) → RowIntegralBound Jpos x H := by
    filter_upwards [hR2, ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with x hx hI
    exact fun hx' => (rowIntegralBound_congr_square hJ heq hI).2 (hx hx')
  have hγ : 0 < (γ : ℝ) := NNReal.coe_pos.2 hγ₀
  have hα : 0 < α := div_pos hγ (by positivity)
  have hP : 1 ≤ P := le_add_of_nonneg_right (div_nonneg (by norm_num) (mul_pos hα hγ).le)
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hξ : 0 < ξ := one_div_pos.2 (mul_pos (by norm_num) hP₀)
  have hξmax : ξ < 1/5 := by
    change 1/(12*P) < 1/5
    have hden : 12 ≤ 12*P := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hP (by norm_num)
    exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) hden).trans_lt (by norm_num)
  obtain ⟨D,hD,hlo,hhi,hDw,hDv,hsquare,htilt⟩ :=
    eventual_rough_signed_estimate μ obs hJpos hμpos hJpos₀ hsympos ht hjpos hwidth hv hK hcappos
      hregpos hγ₀ hγ₁ hξ hξmax hR2pos
  refine ⟨D,hD,hlo,hhi,hDw,hDv,hsquare,?_⟩
  intro b₀ hb₀
  obtain ⟨χ,ω,U,V,hLipχ,hLipω,hχ,hω,hχ₀,_,_,hω₀,C,hC,htilt⟩ := htilt b₀ hb₀
  have hrow (x : ℝ) (hx : x ∈ I) (z : ℝ) (hz : z ∈ I) (w : ℝ) (hw : w ∈ I)
      (hxw : |x-w| ≤ 2*(width/2)) (hzw : |z-w| ≤ 2*(width/2)) :
      |Jpos (x,w)-Jpos (z,w)| ≤ (A : ℝ)*|x-z|^(γ : ℝ) := by
    have hx' : (x,w) ∈ diagonalStrip width :=
      ⟨⟨hx,hw⟩, by change |w-x| ≤ width; rw [abs_sub_comm]; linarith⟩
    have hz' : (z,w) ∈ diagonalStrip width :=
      ⟨⟨hz,hw⟩, by change |w-z| ≤ width; rw [abs_sub_comm]; linarith⟩
    have hd : dist (x,w) (z,w) ≤ |x-z| := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
    simpa only [Real.dist_eq] using hregpos.dist_le_of_le hx' hz' hd
  have hstart := eventual_rough_starting_moment μ obs hJpos hμpos hsympos hK
    (fun p hp => ⟨hJpos₀ p,hcappos p hp⟩) ht (continuousAt_holder_diagonal ht hwidth hγ₀ hregpos) hjpos
    (le_max_right M 0) A.coe_nonneg hγ
    (NNReal.coe_le_coe.2 hγ₁) (half_pos hwidth) hD (by linarith)
    (half_pos hjpos) hlo hhi hsquare
    (fun s hs hs' => (hshiftpos s hs hs').trans
      (mul_le_mul_of_nonneg_right (le_max_left M 0) (Real.rpow_nonneg hs.le _)))
    hrow hLipχ hLipω hχ hω hχ₀ (fun x hx => hω₀ x hx.le)
  refine ⟨χ,ω,C,hC,fun ε hε a ha => ?_⟩
  have hamin : 0 < min a 1 := lt_min ha one_pos
  obtain ⟨B,hB,htilt⟩ := htilt (ε/2) (half_pos hε)
  refine ⟨B,hB,?_⟩
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsmall := ((signed_tilt_halving_budget_tendsto ξ B C 1).comp hcast).eventually_lt_const ha
  have hscale := hcast.eventually (holder_manuscript_uniform_inputs hb₀ hD hξ hξmax)
  filter_upwards [hstart (ε/2) (half_pos hε) (min a 1) hamin,htilt,hsmall,hscale,
    hcast.eventually_ge_atTop (Real.exp 1)] with n hstart htilt hsmall hscale hnexp
  obtain ⟨hn,hL,_,_,_,_,hcut,_,_⟩ := hscale
  have hL₀ : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hL
  have hS₁ : (n : ℝ)^(-ξ) ≤ 1 := by
    rw [power_cutoff_eq_log_radius hn]
    exact Real.exp_le_one_iff.2 (neg_nonpos.mpr (mul_nonneg hξ.le hL₀.le))
  have hbudget : ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  refine (hstart.union htilt).mono hbudget.le ?_
  intro row hrow
  refine ⟨hrow.2.1, fun F hF => ?_⟩
  obtain ⟨hweight,hcoarse,hannular⟩ := hrow.2.2 F hF
  refine ⟨hweight,hcoarse,fun y hy => ?_⟩
  dsimp only
  let L := Real.log (n : ℝ)
  let T := cutoffMoment Jpos χ ω F y (Real.exp (-(ξ*L)))
  have hh : 0 < LEANANCH.fitScale n := Real.rpow_pos_of_pos hn _
  have hT : |T| ≤ min a 1*LEANANCH.fitScale n := hrow.1 F hF y hy
  refine ⟨hT.trans (mul_le_mul_of_nonneg_right (min_le_left a 1) hh.le), ?_⟩
  intro Δ hΔ hlocal u hu
  let Y := radialTilt (foldedRow (fun x w => Jpos (x,w)) F y) D u
  have hR4 := hannular y hy Δ hΔ hlocal u hu
  refine ⟨hR4, ?_⟩
  have hcut' : 2*coarseRadius n*L^6 ≤ (n : ℝ)^(-ξ) := by
    simpa only [coarseRadius, neg_div] using hcut
  have hu₁ : u ≤ 1 := hu.2.trans (((mul_le_mul_of_nonneg_right hΔ.2 (by positivity)).trans
    hcut').trans hS₁)
  have hR4' : |Y-Real.log (1/u)*(T/(ξ*L))| ≤
      C*(B*(n : ℝ)^(-1/3 : ℝ)*L^(1/6 : ℝ)+Δ*(1+Real.log L)+|T| * Real.log L/L) := by
    simpa only [preliminaryRadius, neg_div] using hR4
  have hnorm := signed_tilt_halving_budget (n := (n : ℝ)) (T := T) (Y := Y) (u := u)
    hnexp hξ hB.le hC zero_le_one hΔ.1
    (hT.trans (mul_le_mul_of_nonneg_right (min_le_right a 1) hh.le)) hu.1 hu₁ hR4'
  exact (div_le_iff₀ (mul_pos (hh.trans_le hΔ.1) hL₀)).1 (hnorm.trans hsmall.le)

#print axioms eventual_rough_joint_tilt

end GW.LEANFULLC
