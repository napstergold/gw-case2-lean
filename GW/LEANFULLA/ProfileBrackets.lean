import GW.LEANFULLA.GrowingLocalization
import GW.LEANFULLA.ProfileRightEvent
import GW.LEANFULLA.ProfileReflection

/-! The two strict boundaries on one mixed-design data event. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANJ4A LEANG3
open private law_le_cellBase from GW.LEANFULLA.Rectangles
open private eventually_small_boundary_budget from GW.LEANFULLA.GrowingLocalization
open private scale_pos from GW.LEANJ2.SecondMoment

/-- Extend the exact reflected fitted values at both the evaluation
point and the true pin to a CDF maximizing the reflected pinned likelihood. -/
theorem exists_mixed_reflected_pinned_at {n : ℕ} {cells : CellSample n}
    (hlegal : ∀ i, cells i ∈ legalCells) {F : ℝ → ℝ} (hF : IsCDF F)
    {y t : ℝ} (hy : y ∈ Ioo 0 1) (hpin : F y = y) (ht : 1-t ∈ Ioo 0 1)
    (hmax : ∀ G, IsCDF G → G y = y → reducedLikelihood cells G ≤ reducedLikelihood cells F) :
    ∃ G, IsCDF G ∧ G (1-y) = 1-y ∧
      (∀ V, IsCDF V → V (1-y) = 1-y →
        reducedLikelihood (reflectCell ∘ cells) V ≤ reducedLikelihood (reflectCell ∘ cells) G) ∧
      G (1-t) = 1-F t := by
  obtain ⟨row,hrow,-⟩ := LEANFULLB.exists_sample_reduce_eq cells hlegal
  have hfit : PinnedRowFit row y F :=
    pinnedRowFit_of_cdf hy hF hpin (by simpa only [hrow] using hmax)
  have hball : Icc (1-t-0) (1-t+0) ⊆ Ioo 0 1 := by simpa using ht
  have hfitOn : GW.LeanHalv.fitsOn F t 0 |F t-t| := by
    intro p hp
    have hpt : p = t := le_antisymm (by simpa using hp.2) (by simpa using hp.1)
    rw [hpt]
  have hy' : 1-y ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hy.2,by linarith [hy.1]⟩
  obtain ⟨G,hG,hGpin,hGmax,hGt,_,_⟩ :=
    exists_reflected_pinned_cdf hfit hy' ht (d := 0) (D := 0) le_rfl le_rfl
      (abs_nonneg _) (abs_nonneg _) hball hball hfitOn hfitOn
  rw [reduce_reflectSample, hrow] at hGmax
  exact ⟨G,hG,hGpin,hGmax,hGt⟩

/-- The right comparison in the reversed experiment gives the left
comparison on the original sample, with the reflected exception budget. -/
theorem eventual_mixed_pinned_growing_strict_left {t₀ t₁ : ℝ} {H : ℝ → ℝ}
    {ρ : Measure (ScheduleDraw t₀ t₁)} [IsProbabilityMeasure ρ]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo t₀ t₁)) (hI : MapsTo H (Ioo t₀ t₁) (Ioo 0 1))
    (hd : SmoothMixedDesign ρ H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hdiag : 0 < J (y,y)) :
    let μ := transformDesign ρ hH hI
    ∀ ε > 0, ∃ κ > 0, ∃ K ≥ 0, ∃ V ≥ 0, ∃ U ≥ 0, ∀ a z : ℝ, 1 ≤ a → -z ≤ a/2 →
      ∀ᶠ n : ℕ in atTop,
        let r := LEANI1.scale n
        Except (cellSampleLaw μ n)
          (ENNReal.ofReal ε + ENNReal.ofReal (K/a^6) +
            ENNReal.ofReal ((V*Real.exp (-(a+z)/2)+U/Real.log n)/(κ*a^2/4)))
          (fun cells => ∀ F, IsCDF F → F y = y →
            (∀ G, IsCDF G → G y = y → reducedLikelihood cells G ≤ reducedLikelihood cells F) →
            F (y-2*r*a) < y+r*z) := by
  let μ := transformDesign ρ hH hI
  have hμ := mixed_smooth_for_halving hm hH hI hd
  obtain ⟨_,hprob⟩ := mixed_cellLaw_instances hm hH hI hd
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  letI : IsProbabilityMeasure (reflectedScheduleLaw μ) := reflectedScheduleLaw_probability hμ.1
  have hy' : 1-y ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hy.2,by linarith [hy.1]⟩
  have hdiag' : 0 < (J ∘ reflectPair) (1-y,1-y) := by
    simpa [Function.comp_def, reflectPair, reflectVisit] using hdiag
  dsimp only
  intro ε hε
  obtain ⟨κ,hκ,K,hK,V,hV,U,hU,hrev⟩ :=
    eventual_mixed_pinned_growing_strict_right measurable_id (strictMono_id.strictMonoOn (Ioo 0 1))
      (fun _ hx => hx) (smoothMixedDesign_reflected hμ) hy' hdiag' ε hε
  rw [transform_reflectedScheduleLaw] at hrev
  refine ⟨κ,hκ,K,hK,V,hV,U,hU,?_⟩
  intro a z ha hz
  filter_upwards [hrev a (-z) ha hz,
    LEANI1.eventually_cutoff_geometry (α := 5/12) (z := 0) (R := 2*a) hy.1 hy.2 (by norm_num)]
    with n hrev hgeometry
  let r := LEANI1.scale n
  have ht : 1-(y-2*r*a) ∈ Ioo (0:ℝ) 1 := by
    have hh := hgeometry.2.2.2.2
    rw [abs_of_nonneg (by linarith)] at hh
    have hr : 0 ≤ r := inv_nonneg.mpr (Real.rpow_nonneg
      (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n)) _)
    exact ⟨by nlinarith [hy.2,mul_nonneg hr (by linarith : 0 ≤ a)],
      by linarith [hgeometry.2.1]⟩
  have hmap : Measurable (fun row : CellSample n => reflectCell ∘ row) :=
    measurable_pi_lambda _ fun i => measurable_reflectCell.comp (measurable_pi_apply i)
  rw [← cellSampleLaw_reflectMixedDesign μ n] at hrev
  have hlegal : Except (cellSampleLaw μ n) 0 (fun cells => ∀ i, cells i ∈ legalCells) := by
    apply Except.of_outer
    rw [le_zero_iff, ← ae_iff]
    apply eventually_all.mpr
    intro i
    have hi : Measurable (fun row : CellSample n => row i) := measurable_pi_apply i
    have hset : MeasurableSet {c : Cell | c ∈ legalCells} := measurableSet_legalCells
    apply (ae_map_iff hi.aemeasurable hset).mp
    rw [(cell_sample_iid μ n).2 i]
    exact ae_mono (law_le_cellBase μ) (ae_legalCells μ)
  refine ((LEANJ4B.except_map_pullback hmap hrev).union hlegal).mono ?_ ?_
  · rw [add_zero, sub_neg_eq_add]
  · rintro cells ⟨hrev,hlegal⟩ F hF hpin hmax
    obtain ⟨G,hG,hGpin,hGmax,hGt⟩ := exists_mixed_reflected_pinned_at hlegal hF hy hpin ht hmax
    have hright := hrev G hG hGpin hGmax
    change 1-y+r*(-z) < G (1-y+2*r*a) at hright
    rw [show 1-y+2*r*a = 1-(y-2*r*a) by ring, hGt] at hright
    change F (y-2*r*a) < y+r*z
    linarith

/-- For each test level, the two strict window boundaries hold for all
true-pinned maxima. First enlarge the window and then take a sufficiently
large sample for that fixed window. -/
theorem eventual_mixed_pinned_growing_two_sided {t₀ t₁ : ℝ} {H : ℝ → ℝ}
    {ρ : Measure (ScheduleDraw t₀ t₁)} [IsProbabilityMeasure ρ]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo t₀ t₁)) (hI : MapsTo H (Ioo t₀ t₁) (Ioo 0 1))
    (hd : SmoothMixedDesign ρ H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hdiag : 0 < J (y,y)) (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      Except (cellSampleLaw (transformDesign ρ hH hI) n) (ENNReal.ofReal ε)
        (fun cells => ∀ F, IsCDF F → F y = y →
          (∀ G, IsCDF G → G y = y → reducedLikelihood cells G ≤ reducedLikelihood cells F) →
          F (y-2*r*a) < y+r*z ∧ y+r*z < F (y+2*r*a)) := by
  have hε₄ : 0 < ε/4 := by positivity
  obtain ⟨κ,hκ,K,hK,V,hV,U,hU,hR⟩ :=
    eventual_mixed_pinned_growing_strict_right hm hH hI hd hy hdiag (ε/4) hε₄
  obtain ⟨κ',hκ',K',hK',V',hV',U',hU',hL⟩ :=
    eventual_mixed_pinned_growing_strict_left hm hH hI hd hy hdiag (ε/4) hε₄
  filter_upwards [eventually_small_boundary_budget (K := K) hκ hV hU hε₄,
    eventually_small_boundary_budget (K := K') hκ' hV' hU' hε₄,
    eventually_ge_atTop (max 1 (2*|z|))] with a hRδ hLδ ha
  have ha₁ : 1 ≤ a := (le_max_left _ _).trans ha
  have ha₂ : 2*|z| ≤ a := (le_max_right _ _).trans ha
  have hz : z ≤ a/2 := by linarith [le_abs_self z]
  have hz' : -z ≤ a/2 := by linarith [neg_abs_le z]
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hR a z ha₁ hz, hL a z ha₁ hz', hlog.eventually_ge_atTop 1] with n hr hl hlog
  refine (hl.union hr).mono ?_ (fun cells h F hF hpin hmax => ⟨h.1 F hF hpin hmax,h.2 F hF hpin hmax⟩)
  have hδ₁ := hLδ (-z) hz' n hlog
  rw [sub_neg_eq_add] at hδ₁
  have hδ₂ := hRδ z hz n hlog
  have heq := ENNReal.ofReal_add (show 0 ≤ ε/4 from hε₄.le) hε₄.le
  have hquarter : ENNReal.ofReal (ε/4) + ENNReal.ofReal (ε/4) = ENNReal.ofReal (ε/2) := by
    rw [← heq, show ε/4+ε/4 = ε/2 by ring]
  have hε₂ : 0 ≤ ε/2 := by positivity
  have hleft : ENNReal.ofReal (K'/a^6) +
      ENNReal.ofReal ((V'*Real.exp (-(a+z)/2)+U'/Real.log n)/(κ'*a^2/4)) ≤
      ENNReal.ofReal (ε/4) := by
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ K'/a^6) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hδ₁
  have hright : ENNReal.ofReal (K/a^6) +
      ENNReal.ofReal ((V*Real.exp (-(a-z)/2)+U/Real.log n)/(κ*a^2/4)) ≤
      ENNReal.ofReal (ε/4) := by
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ K/a^6) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hδ₂
  have hb := add_le_add (add_le_add_left hleft (ENNReal.ofReal (ε/4)))
    (add_le_add_left hright (ENNReal.ofReal (ε/4)))
  rw [hquarter, ← ENNReal.ofReal_add hε₂ hε₂, show ε/2+ε/2 = ε by ring] at hb
  convert hb using 1
  ac_rfl

/-- Both winning fits bracket the full trial-level interval on one
event, with the window enlarged before taking the sample-size limit. -/
theorem eventual_mixed_profile_bracket {t₀ t₁ : ℝ} {H : ℝ → ℝ}
    {ρ : Measure (ScheduleDraw t₀ t₁)} [IsProbabilityMeasure ρ]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo t₀ t₁)) (hI : MapsTo H (Ioo t₀ t₁) (Ioo 0 1))
    (hd : SmoothMixedDesign ρ H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hdiag : 0 < J (y,y)) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let Bracket (F : ℝ → ℝ) := F (y-r*R) < y-r*K ∧ y-r*K < y+r*K ∧ y+r*K < F (y+r*R)
      Except (cellSampleLaw (transformDesign ρ hH hI) n) (ENNReal.ofReal ε)
        (fun cells => (∀ F ∈ maximizingFits reducedLikelihood cells, Bracket F) ∧
          (∀ F, IsCDF F → F y = y →
            (∀ G, IsCDF G → G y = y → reducedLikelihood cells G ≤ reducedLikelihood cells F) →
            Bracket F)) := by
  have hq : 0 < ε/4 := by positivity
  have hclock : Tendsto (fun R : ℝ => R/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  filter_upwards [hclock.eventually (eventual_mixed_growing_two_sided hm hH hI hd hy hdiag (-K) hq),
    hclock.eventually (eventual_mixed_growing_two_sided hm hH hI hd hy hdiag K hq),
    hclock.eventually (eventual_mixed_pinned_growing_two_sided hm hH hI hd hy hdiag (-K) hq),
    hclock.eventually (eventual_mixed_pinned_growing_two_sided hm hH hI hd hy hdiag K hq)]
    with R hfl hfr hpl hpr
  filter_upwards [hfl,hfr,hpl,hpr,eventually_gt_atTop (1:ℕ)] with n hfl hfr hpl hpr hn
  have hr := scale_pos (by exact_mod_cast hn : (1:ℝ) < n)
  have hlevels : y-LEANI1.scale n*K < y+LEANI1.scale n*K := by linarith [mul_pos hr hK]
  have hb : ((ENNReal.ofReal (ε/4) + ENNReal.ofReal (ε/4)) +
      (ENNReal.ofReal (ε/4) + ENNReal.ofReal (ε/4))) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hq.le hq.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  refine ((hfl.union hfr).union (hpl.union hpr)).mono hb ?_
  rintro cells ⟨⟨hfl,hfr⟩,hpl,hpr⟩
  have hL : y-2*LEANI1.scale n*(R/2) = y-LEANI1.scale n*R := by ring
  have hR : y+2*LEANI1.scale n*(R/2) = y+LEANI1.scale n*R := by ring
  have hlev : y+LEANI1.scale n*(-K) = y-LEANI1.scale n*K := by ring
  constructor
  · intro F hF
    exact ⟨by simpa only [hL,hlev] using (hfl F hF).1,hlevels,by simpa only [hR] using (hfr F hF).2⟩
  · intro F hF hpin hmax
    exact ⟨by simpa only [hL,hlev] using (hpl F hF hpin hmax).1,hlevels,
      by simpa only [hR] using (hpr F hF hpin hmax).2⟩

#print axioms eventual_mixed_profile_bracket

#print axioms exists_mixed_reflected_pinned_at
#print axioms eventual_mixed_pinned_growing_strict_left
#print axioms eventual_mixed_pinned_growing_two_sided

end GW.LEANFULLA
