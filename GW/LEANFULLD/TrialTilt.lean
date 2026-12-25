import GW.LEANFULLD.AnchorBounds
import GW.LEANFULLD.Annular
import GW.LEANFULLD.SmoothAnchor
import GW.LEANFULLD.TiltBudget

/-! The small annular term used in the preliminary comparisons, for
the same fitted sample and all the trial radii. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANG3 LEANMIX LEANFULLC LEANFBALL LEANJ4A LEANUNIF LEANTILT LEANINT9
open LEANQR (symmetricRow)

set_option maxHeartbeats 650000 in
theorem eventual_comb_trial_tilt {D : CombDesign} (hD : D.allowed)
    {t d b₀ : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1/100) (hb₀ : 0 < b₀)
    (hflat : ∀ y, |y-t| ≤ d → Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (obs : Observation) :
    ∀ ε > (0 : ℝ), ∀ θ > (0 : ℝ), ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        RectangleCounts μ row ∧ ∀ F ∈ fits row,
          weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n ∧
          LeanHalv.fitsOn F t (2*d) (coarseRadius n) ∧
          ∀ y, |y-t| ≤ d →
            let L := Real.log n
            ∀ Δ ∈ Icc (LEANANCH.fitScale n) (2*coarseRadius n),
              (∀ x, |x-y| ≤ b₀/L → |F x-x| ≤ Δ) →
              ∀ u ∈ Icc (Δ/L) (Δ*L^6),
                |radialTilt (foldedRow (symmetricRow D.density) F y) d u| ≤ θ*(Δ*L)) := by
  obtain ⟨χ,ω,χ',ω',U,V,hU,hV,hχ,hω,hχ₀,hχ₁,hω₀,hω₁,hdχ,hdω,hcχ,hcω,hχB,hωB⟩ :=
    LEANANCH2.exists_anchor_cutoffs hd
  have hmχ : Measurable χ := (continuous_iff_continuousAt.mpr
    fun x => (hdχ x).continuousAt).measurable
  have hmω : Measurable ω := (continuous_iff_continuousAt.mpr
    fun x => (hdω x).continuousAt).measurable
  obtain ⟨C,hC,hann⟩ := eventual_comb_signed_annular hD hd hb₀ hflat hmχ hmω
    hχ hω hχ₀ hχ₁ hω₀ hω₁ μ hμ obs
  intro ε hε θ hθ
  obtain ⟨B,hB,hann⟩ := hann (ε/2) (half_pos hε)
  let ξ : ℝ := 1/1000
  have hξ : 0 < ξ := by norm_num [ξ]
  obtain ⟨δ,hδ,htrial⟩ := eventually_comb_halving_budget hξ hB.le hC hθ
  have hanchor := (comb_normalize_cutoff_bound hD hδ
    (eventual_comb_smooth_cutoff hD hd hd₁ hflat hU hV hχ hω hχ₀ hχ₁ hω₀ hω₁
      hdχ hdω hcχ hcω hχB hωB μ hμ obs (half_pos hε))).1
  refine ⟨B,hB,?_⟩
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hscale := hcast.eventually (holder_manuscript_uniform_inputs hb₀ hd hξ (by norm_num [ξ]))
  filter_upwards [hann,hanchor,htrial,hscale] with n hann hanchor htrial hscale
  have hhalf := (half_pos hε).le
  have hsum : ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hhalf hhalf,add_halves]
  obtain ⟨hn,hL,_,_,_,_,hcut,_,_⟩ := hscale
  let L := Real.log n
  let h := (n : ℝ)^(-(1/3 : ℝ))
  let S := (n : ℝ)^(-1/1000 : ℝ)
  have hcut' : 2*coarseRadius n*L^6 ≤ S := by
    simpa only [coarseRadius,L,S,ξ,neg_div] using hcut
  have hS₁ : S ≤ 1 := by
    have hnl : (1 : ℝ) ≤ n := Real.log_nonneg_iff hn |>.mp (zero_le_one.trans hL)
    exact Real.rpow_le_one_of_one_le_of_nonpos hnl (by norm_num)
  refine (hann.union hanchor).mono hsum.le ?_
  intro row ⟨⟨hrect,hann⟩, hanchor⟩
  refine ⟨hrect,fun F hF => ?_⟩
  obtain ⟨hweight,hcoarse,hann⟩ := hann F hF
  refine ⟨hweight,hcoarse,fun y hy Δ hΔ hlocal u hu => ?_⟩
  let T := cutoffMoment (combRows D) χ ω F y S
  let Y := radialTilt (foldedRow (symmetricRow D.density) F y) d u
  have hu₁ : u ≤ 1 := hu.2.trans (((mul_le_mul_of_nonneg_right hΔ.2 (by positivity)).trans
    hcut').trans hS₁)
  have hh : h ≤ Δ := by simpa only [h, LEANANCH.fitScale, neg_div] using hΔ.1
  have hT : |T| ≤ δ*(h*L) := by simpa only [T,S,h,L,neg_div] using hanchor F hF y hy
  have hR4 : |Y-Real.log (1/u)*(T/(ξ*L))| ≤ C*(B*h*L^(1/6 : ℝ)+
      Δ*(1+Real.log L)+|T| * Real.log L/L) := by
    simpa only [Y,T,ξ,L,S,h,preliminaryRadius,neg_div] using hann y hy Δ hΔ hlocal u hu
  exact htrial T Y Δ u hh hu.1 hu₁ hT hR4

#print axioms eventual_comb_trial_tilt

end GW.LEANFULLD
