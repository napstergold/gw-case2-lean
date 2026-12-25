import GW.LEANFULLC.LocalFloor
import GW.LEANFULLC.RoughSampling
import GW.LEANFULLC.SignedEstimate
import GW.LEANFULLC.UniformScore

/-! The signed estimate holds simultaneously for the ordinary maximizing
interpolations on the rough-design sampling event. -/

open Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace GW.LEANFULLC

open LEANANC LEANFBALL LEANG1 LEANINT9 LEANJ4A LEANMIX LEANTILT LEANUNIF

set_option maxHeartbeats 700000 in
theorem eventual_rough_signed_estimate
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (d : Observation)
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hJ₀ : ∀ p, 0 ≤ J p) (hsym : ∀ x u, J (x,u) = J (u,x))
    {y₀ width v K H ξ : ℝ} {A γ : ℝ≥0}
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) 1) (hj₀ : 0 < J (y₀,y₀))
    (hwidth : 0 < width) (hv : 0 < v) (hK : 0 ≤ K)
    (hcap : ∀ p ∈ LEANANC.unitInterval ×ˢ LEANANC.unitInterval, J p ≤ K)
    (hreg : HolderOnWith A γ J (diagonalStrip width))
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hξ : 0 < ξ) (hξmax : ξ < 1/5)
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
      x ∈ Icc (y₀-v) (y₀+v) → RowIntegralBound J x H) :
    ∃ D > 0, 0 ≤ y₀-4*D ∧ y₀+4*D ≤ 1 ∧ 4*D ≤ width ∧ 2*D ≤ v ∧
      (∀ x v, |x-y₀| ≤ 4*D → |v-y₀| ≤ 4*D → J (y₀,y₀)/2 ≤ J (x,v)) ∧
      ∀ b₀ > (0 : ℝ), ∃ (χ ω : ℝ → ℝ) (U V : ℝ≥0),
      LipschitzWith U χ ∧ LipschitzWith V ω ∧
      (∀ x, χ x ∈ LEANANC.unitInterval) ∧ (∀ x, ω x ∈ LEANANC.unitInterval) ∧
      (∀ x ∈ LEANANC.unitInterval, χ x = 0) ∧ (∀ x, 2 ≤ x → χ x = 1) ∧
      (∀ x, x ≤ D → ω x = 1) ∧ (∀ x, 2*D ≤ x → ω x = 0) ∧
      ∃ C ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ B > 0, ∀ᶠ n : ℕ in atTop,
        LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
          RectangleCounts μ row ∧ ∀ F ∈ fits row,
          weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n ∧
          LeanHalv.fitsOn F y₀ (2*D) (coarseRadius n) ∧
          ∀ y ∈ Icc (y₀-D) (y₀+D),
          let L := Real.log n
          let S := Real.exp (-(ξ*L))
          let T := cutoffMoment J χ ω F y S
          ∀ Δ ∈ Icc (LEANANCH.fitScale n) (2*coarseRadius n),
            (∀ t, |t-y| ≤ b₀/L → |F t-t| ≤ Δ) →
            ∀ u ∈ Icc (Δ/L) (Δ*L^6),
              |radialTilt (foldedRow (fun t w => J (t,w)) F y) D u -
                Real.log (1/u)*(T/(ξ*L))| ≤
                C*(preliminaryRadius B n+Δ*(1+Real.log L)+ |T| *Real.log L/L)) := by
  have hcont := continuousAt_holder_diagonal hy₀ hwidth hγ₀ hreg
  have hcapT (p) (hp : p ∈ orderedTriangle 0 1) : J p ≤ K :=
    hcap p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1⟩
  obtain ⟨r,hr,hevent⟩ := eventual_rough_sampling_bounds μ d hJ hμ hsym hK hcapT
    (fun p _ => hJ₀ p) hy₀ hcont hj₀
  obtain ⟨R,hR,c,hc,hlo,hhi,hwidthR,hfloor,_⟩ :=
    positive_annular_neighborhood hy₀ hwidth hγ₀ hreg hj₀ hJ hsym
      (fun p hp => ⟨hJ₀ p,hcap p hp⟩)
  obtain ⟨ρ,hρ,hpos⟩ := Metric.continuousAt_iff.mp hcont (J (y₀,y₀)/2) (half_pos hj₀)
  let D := min (min R (ρ/8)) (min (r/2) (v/2))
  have hD : 0 < D := lt_min (lt_min hR (by positivity)) (lt_min (half_pos hr) (half_pos hv))
  have hDR : D ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hDρ : D ≤ ρ/8 := (min_le_left _ _).trans (min_le_right _ _)
  have hDr : 2*D ≤ r := by linarith [(min_le_right (min R (ρ/8)) _).trans (min_le_left (r/2) (v/2))]
  have hDv : 2*D ≤ v := by linarith [(min_le_right (min R (ρ/8)) _).trans (min_le_right (r/2) (v/2))]
  have hlo' : 0 < y₀-2*D := by linarith
  have hhi' : y₀+2*D < 1 := by linarith
  have hsquare (x v : ℝ) (hx : |x-y₀| ≤ 4*D) (hv : |v-y₀| ≤ 4*D) :
      J (y₀,y₀)/2 ≤ J (x,v) := by
    have hdist : dist (x,v) (y₀,y₀) ≤ 4*D := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
      exact ⟨hx,hv⟩
    have h := hpos (hdist.trans_lt (show 4*D < ρ by linarith))
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  have hreg' (y) (hy : y ∈ Icc (y₀-D) (y₀+D)) :
      HolderOnWith A γ J (Icc (y-D) (y+D) ×ˢ Icc (y-D) (y+D)) :=
    hreg.mono (annular_square_in_diagonal_strip (by linarith [hy.1]) (by linarith [hy.2]) (by linarith))
  have hfloor' (x) (hx : x ∈ Icc (y₀-2*D) (y₀+2*D)) : c ≤ visitWeight J x :=
    hfloor x ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hR2' : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
      x ∈ Icc (y₀-2*D) (y₀+2*D) → RowIntegralBound J x H :=
    hR2.mono fun x hx hx' => hx ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
  refine ⟨D,hD,by linarith,by linarith,by linarith,hDv,hsquare,?_⟩
  intro b₀ hb₀
  obtain ⟨φ,hφ,Q,hQ,hscore⟩ := holder_score_uniform_on_rough_event μ hJ hμ hJ₀ hsym
    hD hc hb₀ hlo' hhi' hK hcap hreg' hγ₀ hγ₁ hξ hξmax hR2' hfloor'
  obtain ⟨χ,ω,χ',ω',U,V,hU,hV,hχ,hω,hχ₀,hχ₁,hω₀,hω₁,hχ',hω',_,_,hbχ,hbω⟩ :=
    LEANANCH2.exists_anchor_cutoffs hD
  have hLipχ : LipschitzWith ⟨U,hU⟩ χ := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hχ' x).differentiableAt)
    intro x
    exact_mod_cast (by simpa only [(hχ' x).deriv,Real.norm_eq_abs] using hbχ x :
      ‖deriv χ x‖ ≤ U)
  have hLipω : LipschitzWith ⟨V,hV⟩ ω := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hω' x).differentiableAt)
    intro x
    exact_mod_cast (by simpa only [(hω' x).deriv,Real.norm_eq_abs] using hbω x :
      ‖deriv ω x‖ ≤ V)
  let C := 2*(4*K+K/(D*Real.sqrt c)+Q+2*(A : ℝ)/(γ : ℝ)+4*K*Real.log 2)/ξ + 14*K + 7/ξ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨χ,ω,⟨U,hU⟩,⟨V,hV⟩,hLipχ,hLipω,hχ,hω,hχ₀,hχ₁,hω₁,hω₀,C,hC,?_⟩
  intro ε hε
  obtain ⟨B,hB,hball⟩ := hevent ε hε
  refine ⟨B,hB,?_⟩
  filter_upwards [hball,hscore,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (holder_manuscript_uniform_inputs hb₀ hD hξ hξmax)] with n hball hscore hscale
  dsimp only at hscale
  obtain ⟨hn,hL,hbuf,_,_,hSbuf,hstart,_,_⟩ := hscale
  let L := Real.log n
  let S := Real.exp (-(ξ*L))
  let E := preliminaryRadius B n
  have hpow : (n : ℝ)^(-ξ) = S := power_cutoff_eq_log_radius hn
  have hcoarse : (n : ℝ)^(-1/5 : ℝ) = coarseRadius n := by simp only [coarseRadius,neg_div]
  rw [hpow] at hSbuf hstart
  rw [hcoarse] at hstart
  refine hball.mono le_rfl ?_
  intro row hrow
  refine ⟨hrow.1, fun F hF => ?_⟩
  have hf := (hrow.2 F hF).2.1
  have hfit : LeanHalv.fitsOn F y₀ (2*D) (coarseRadius n) := fun x hx =>
    (hrow.2 F hF).2.2.1 x ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨hf, hfit, fun y hy => ?_⟩
  dsimp only
  intro Δ hΔ hlocal u hu
  have hy' := (mem_Icc.mp hy)
  have hj : 0 < J (y,y) := by
    have hd : |y-y₀| ≤ 4*D := abs_le.2 ⟨by linarith [hy'.1],by linarith [hy'.2]⟩
    exact (half_pos hj₀).trans_le (hsquare y y hd hd)
  have hE : 0 ≤ E := (Real.sqrt_nonneg _).trans hf
  have hΔ₀ : 0 < Δ := (Real.rpow_pos_of_pos hn _).trans_le hΔ.1
  have hstart' : Δ*L^6 ≤ S :=
    (mul_le_mul_of_nonneg_right hΔ.2 (by positivity)).trans hstart
  have hclock : -Real.log (Δ*L^6) ≤ L := by
    have hL6 : 1 ≤ L^6 := one_le_pow₀ hL
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hn (-1/3 : ℝ))
      (hΔ.1.trans (le_mul_of_one_le_right hΔ₀.le hL6))
    change Real.log ((n : ℝ)^(-1/3 : ℝ)) ≤ _ at hh
    rw [Real.log_rpow hn] at hh
    linarith
  have hSbuf' : 2*S ≤ b₀/L := by linarith [Real.exp_pos (-(ξ*L))]
  have hfloory : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc (y-2*D) (y+2*D)),
      c ≤ visitWeight J x :=
    (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun x hx =>
      hfloor x ⟨by linarith [hx.1,hy'.1],by linarith [hx.2,hy'.2]⟩
  exact signed_estimate_from_uniform_score μ hJ hμ hK
    (fun p hp => by rw [abs_of_nonneg (hJ₀ p)]; exact hcap p hp)
    (by linarith [hy'.1]) (by linarith [hy'.2]) (hreg' y hy) hj hγ₀ hξ hL hΔ₀ hc hfloory
    hF.1 hE hf hQ hlocal hSbuf' hbuf hstart' hclock hu hφ hLipχ.continuous.measurable hLipω.continuous.measurable
    hχ hω hχ₀ hχ₁ hω₁ (fun z hz => hω₀ z hz.le)
    (fun s hs => hscore y hy row hrow.1 F hF E hE hf hfit Δ hΔ hlocal s
      ⟨hs.1,by rw [hpow]; exact hs.2⟩)

#print axioms eventual_rough_signed_estimate

end GW.LEANFULLC
