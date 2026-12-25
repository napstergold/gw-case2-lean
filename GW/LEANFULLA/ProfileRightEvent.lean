import GW.LEANFULLA.GrowingDirectionScale
import GW.LEANFULLA.ProfileGrowingRight
import GW.LEANFULLA.ProfileWindowEvent
import GW.LEANFULLA.GrowingCuts
import GW.LEANFULLA.RetainedBoundaryOracle

/-! The strict right boundary on one mixed-design data event. -/

open Filter Set MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANJ4A

set_option maxHeartbeats 2000000 in
/-- The probability bound for the right comparison in Proposition S10,
with the global-fitting exception and the vanishing discounted count
kept explicit. All true-pinned CDF maxima satisfy the strict comparison
on the same event. -/
theorem eventual_mixed_pinned_growing_strict_right {t₀ t₁ : ℝ} {H : ℝ → ℝ}
    {ρ : Measure (ScheduleDraw t₀ t₁)} [IsProbabilityMeasure ρ]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo t₀ t₁)) (hI : MapsTo H (Ioo t₀ t₁) (Ioo 0 1))
    (hd : SmoothMixedDesign ρ H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hdiag : 0 < J (y,y)) :
    let μ := transformDesign ρ hH hI
    ∀ ε > 0, ∃ κ > 0, ∃ K ≥ 0, ∃ V ≥ 0, ∃ U ≥ 0, ∀ a z : ℝ, 1 ≤ a → z ≤ a/2 →
      ∀ᶠ n : ℕ in atTop,
        let r := LEANI1.scale n
        LEANG3.Except (cellSampleLaw μ n)
          (ENNReal.ofReal ε + ENNReal.ofReal (K/a^6) +
            ENNReal.ofReal ((V*Real.exp (-(a-z)/2)+U/Real.log n)/(κ*a^2/4)))
          (fun cells => ∀ F, IsCDF F → F y = y →
            (∀ G, IsCDF G → G y = y → reducedLikelihood cells G ≤ reducedLikelihood cells F) →
            y+r*z < F (y+2*r*a)) := by
  let μ := transformDesign ρ hH hI
  obtain ⟨G,hdG,_,heq,_,_,_⟩ := mixed_smooth_extension hd
  have hyGmem : (y,y) ∈ closedTriangle 0 1 :=
    ⟨Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hy,le_rfl⟩
  have hyG : 0 < G (y,y) := (heq hyGmem).symm ▸ hdiag
  have hμ := mixed_smooth_for_halving hm hH hI hdG
  obtain ⟨_,hprob⟩ := mixed_cellLaw_instances hm hH hI hdG
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  obtain ⟨D,hD,hy₀,hy₁,hfit⟩ := eventual_mixed_pinned_exterior_and_short hm hH hI hd hy hdiag
  let q := D/2
  have hq : 0 < q := half_pos hD
  have hq₀ : q ≤ y := by dsimp only [q]; linarith
  have hq₁ : q < 1-y := by dsimp only [q]; linarith
  obtain ⟨V,hV,M,hM,hterminal⟩ := eventual_mixed_growing_terminal hμ hD hy₀ hy₁ hq hq₀ hq₁
  dsimp only
  intro ε hε
  obtain ⟨B,hB,BLoc,hBLoc,hfit⟩ := hfit ε hε
  let C := 2*BLoc+2
  -- The oracle estimate takes a single strip for the level and the parent.
  -- The window offset is fixed when the sample size tends to infinity.
  obtain ⟨κ,hκ,K,hK,horacle⟩ := eventual_mixed_retained_oracle_lower (C := C) hμ hy hyG
  refine ⟨κ,hκ,K,hK,V,hV,8*M*C,by dsimp [C]; positivity,?_⟩
  intro a z ha hz
  let A := C+|z|+BLoc
  let d := κ*a^2/4
  have hd₀ : 0 < d := by dsimp [d]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hclock := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hlog
  filter_upwards [hfit (a := a) (z := z) ha (half_pos hκ),
    eventual_mixed_exterior_window_geometry (z := z) hD hy₀ hy₁ ha hBLoc,
    eventual_mixed_direction_stop (z := z) hy.2 hBLoc,
    hterminal (z := z) ha hBLoc hd₀, horacle, hclock.eventually_ge_atTop (|z|/C)]
    with n hfit hg hstop hterminal horacle hzC
  let L := Real.log n
  let r := LEANI1.scale n
  let h := r*L^(1/3 : ℝ)
  let b := LEANI1.cutoff (5/12) n
  let l := y+r*a
  let u := y+C*h
  let P := C*L^(1/3 : ℝ)-a
  let e := y+2*r*a
  let x := y+r*z
  let η := (L^2)⁻¹
  let w (t : ℝ) := (x+t)/2
  let m := BLoc*h
  obtain ⟨hn,hP,hu,_,_,hr,hh,hb,hbD,hAb,_,_,_,hl,huB,hwindow⟩ := hg
  obtain ⟨hη,hη',hclip₁,hclip₂⟩ := hstop
  have hη₀ : 0 < η := hη
  have hh' : h = LEANFULLB.cubeRate n := hh
  have hAb' : 4*(A*h) ≤ b := hAb
  have hbD' : b ≤ D := hbD
  have hh₀ : 0 ≤ h := by dsimp only [h]; positivity
  have hm₀ : 0 ≤ m := by dsimp only [m]; positivity
  have hhe : l+r*a = e := by dsimp only [l,e]; ring
  have heu : e ≤ u := by rw [← hhe,← show l+r*P = u from hu]; gcongr
  have hx : x < l := by
    have hza : z < a := by linarith
    exact add_lt_add_left (mul_lt_mul_of_pos_left hza hr) _
  have hP' : (u-l)/r = P := by
    apply (div_eq_iff hr.ne').mpr
    linarith only [show l+r*P=u from hu, mul_comm r P]
  have hstrip₁ : r*|z| ≤ C*LEANI1.cutoff (1/3) n := by
    change r*|z| ≤ C*(r*L^(1/3 : ℝ))
    have hzC' : |z|/C ≤ L^(1/3 : ℝ) := hzC
    calc
      _ ≤ r*(L^(1/3 : ℝ)*C) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hC).mp hzC') hr.le
      _ = _ := by ring
  have hstrip₂ : r*|a+P| ≤ C*LEANI1.cutoff (1/3) n := by
    have h : a+P = C*L^(1/3 : ℝ) := by dsimp only [P]; ring
    change r*|a+P| ≤ C*(r*L^(1/3 : ℝ))
    rw [h,abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  have horacle := horacle a z P ha hz ((zero_le_one.trans ha).trans hP) hstrip₁ hstrip₂
  have hterminal' : LEANG3.Except (cellSampleLaw μ n)
      (ENNReal.ofReal ((V*Real.exp (-(a-z)/2)+8*M*C/L)/d))
      (fun cells => (∀ j, cells j ∈ legalCells) →
        ∀ s : LEANG1.Sample n, LEANG1.reduce ∘ s = cells →
          (∀ i j, (s i).1.val j ≠ l ∧ (s i).1.val j ≠ u) →
          ∀ F : ℝ → ℝ, r*LEANJ4C.boundaryPenalty s F w (Ico l u)
            (Ioo (y-b) (y+b)) (fun i => LEANTERM.rowEnvelope y b D q (s i)) x r η < d) := by
    simpa only [← hh'] using hterminal
  classical
  have hcuts := mixed_growing_cut_exception hμ n {l,u}
  refine (((hfit.union horacle).union hterminal').union hcuts).mono (by rw [add_zero]) ?_
  rintro cells ⟨⟨⟨⟨hlegal,hfit⟩,horacle⟩,hterminal⟩,hcuts⟩ F hF hpin hmax
  obtain ⟨s,hs,hend,-⟩ := hcuts hlegal
  have hend' i j : (s i).1.val j ≠ l ∧ (s i).1.val j ≠ u := by simpa using hend i j
  obtain ⟨_,hlocal,herr⟩ := hfit F hF hpin hmax
  have hball t (ht : |t-y| ≤ D) : |F t-t| ≤ m := by
    have hv := abs_le.mp ht
    exact (hlocal t ⟨by linarith [hv.1],by linarith [hv.2]⟩).trans_eq (congrArg (BLoc * ·) hh'.symm)
  have hbuf : 2*(A*h+m) ≤ b := by
    have hBA : BLoc ≤ A := by dsimp only [A]; linarith [abs_nonneg z]
    have hp : m ≤ A*h := mul_le_mul_of_nonneg_right hBA hh₀
    calc
      _ ≤ 2*(A*h+A*h) := mul_le_mul_of_nonneg_left (add_le_add_left hp _) (by norm_num)
      _ = 4*(A*h) := by ring
      _ ≤ b := hAb'
  have hquarter : A*h ≤ b/4 := calc
    _ = (4*(A*h))/4 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hAb' (by norm_num)
  have hroom : q+A*h ≤ D := calc
    _ ≤ D/2+D/4 := add_le_add le_rfl
      (hquarter.trans (div_le_div_of_nonneg_right hbD' (by norm_num)))
    _ ≤ _ := by linarith
  have hF' : PinnedRowFit s y F := pinnedRowFit_of_cdf hy hF hpin (by simpa only [hs] using hmax)
  have hstart : y < l := lt_add_of_pos_right _ (mul_pos hr (zero_lt_one.trans_le ha))
  refine mixed_pinned_growing_strict_right hs F hF' hstart (Ioo_subset_Icc_self hy) hb hbD
    (by linarith only [hy₀,hy₁,hD]) hq hr hη₀ hη' ha hκ hm₀ hbuf (by linarith only [hroom,hy₀])
    (by linarith only [hroom,hy₁]) hl huB hhe.le heu hx hclip₁ hclip₂ hball ?_ ?_ hend' ?_ ?_ ?_
  · intro t ht
    have hCA : C+BLoc ≤ A := by dsimp only [A]; linarith [abs_nonneg z]
    have ht' : |t-y| ≤ C*h := (hwindow t ht).1
    calc
      _ ≤ C*h + BLoc*h := add_le_add_right ht' _
      _ = (C+BLoc)*h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCA hh₀
  · intro t ht
    have ht' : |(x+t)/2-y|+m ≤ A*h := (hwindow t ht).2
    exact (le_add_of_nonneg_right hm₀).trans ht'
  · intro p hp
    rw [hP'] at hp
    exact horacle p hp
  · intro p hp
    simpa only [← hh'] using herr p (by simpa only [← hh'] using hp)
  · exact hterminal hlegal s hs hend' F

#print axioms eventual_mixed_pinned_growing_strict_right

end GW.LEANFULLA
