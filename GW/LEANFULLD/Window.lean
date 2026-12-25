import GW.LEANFULLD.Halving
import GW.LEANFULLC.RoughSlab

/-! The final tilt is negligible under (S10.2) on the same event as
the ordinary fitting bounds from halving. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANG3 LEANMIX LEANFULLC LEANANCH LEANFBALL LEANJ4A
  LEANUNIF LEANTILT LEANI1
open LEANQR (symmetricRow)

set_option maxHeartbeats 800000 in
theorem eventual_comb_window_fitting {D : CombDesign} (hD : D.allowed)
    {t : ℝ} (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000))
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (obs : Observation) (hthreshold : Tendsto D.threshold atTop (𝓝 0)) :
    ∃ d > (0 : ℝ), d < 7/100 ∧ 0 < t-d ∧ t+d < 1 ∧
      WindowFittingAndTilt μ (combRows D) t d := by
  obtain ⟨r,hr,hr₁,hflatr⟩ := comb_anchor_neighborhood ht
  obtain ⟨Q,hQ,hfit⟩ := eventual_comb_local_fitting hD ht hr hr₁ hflatr μ hμ obs
  let d := r/8
  have hd : 0 < d := by dsimp [d]; positivity
  have hd₁ : d ≤ 1/100 := by dsimp [d]; linarith
  have hflat (y : ℝ) (hy : |y-t| ≤ d) : Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore :=
    (Icc_subset_Icc (by dsimp [d]; linarith) (by dsimp [d]; linarith)).trans
      (hflatr y (hy.trans (by dsimp [d]; linarith)))
  obtain ⟨χ,ω,χ',ω',U,V,hU,hV,hχ,hω,hχ₀,hχ₁,hω₀,hω₁,hdχ,hdω,hcχ,hcω,hχB,hωB⟩ :=
    LEANANCH2.exists_anchor_cutoffs hd
  have hmχ : Measurable χ := (continuous_iff_continuousAt.mpr
    fun x => (hdχ x).continuousAt).measurable
  have hmω : Measurable ω := (continuous_iff_continuousAt.mpr
    fun x => (hdω x).continuousAt).measurable
  obtain ⟨C,hC,hann⟩ := eventual_comb_signed_annular hD hd (b₀ := 1) one_pos hflat hmχ hmω
    hχ hω hχ₀ hχ₁ hω₀ hω₁ μ hμ obs
  refine ⟨d,hd,by linarith,by linarith [ht.1],by linarith [ht.2],?_⟩
  intro ε hε θ hθ
  have hε₃ : 0 < ε/3 := by positivity
  obtain ⟨B₁,hB₁,hfit⟩ := hfit (ε/3) hε₃
  obtain ⟨B₂,hB₂,hann⟩ := hann (ε/3) hε₃
  let Q' := max 1 Q
  have hQ' : 1 ≤ Q' := le_max_left _ _
  obtain ⟨δ,hδ,hwin⟩ := eventually_comb_window_budget (ξ := 1/1000)
    (by norm_num) hB₂.le hC hQ' hθ
  have hanchor := (comb_normalize_cutoff_bound hD hδ
    (eventual_comb_smooth_cutoff hD hd hd₁ hflat hU hV hχ hω hχ₀ hχ₁ hω₀ hω₁
      hdχ hdω hcχ hcω hχB hωB μ hμ obs hε₃)).2 hthreshold
  refine ⟨B₁,hB₁,Q,hQ,?_⟩
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hcast
  have hgeom := eventually_cutoff_geometry (α := 5/12) (y := d) (z := 0) (R := 0)
    hd (by linarith) (by norm_num)
  have hcoarse := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/15)).comp
    hcast).eventually_ge_atTop Q'
  filter_upwards [hfit,hann,hanchor,hwin,hgeom,hcoarse,
    hlog.eventually_ge_atTop (max Q' (1/d)),hcast.eventually_gt_atTop 1]
    with n hfit hann hanchor hwin hgeom hcoarse hLmin hn
  let L := Real.log n
  let h := (n : ℝ)^(-(1/3 : ℝ))
  let Δ := Q'*h
  let u := cutoff (5/12) n
  have hL : 0 < L := Real.log_pos hn
  have hL₁ : 1 ≤ L := hQ'.trans ((le_max_left Q' (1/d)).trans hLmin)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hh : 0 < h := Real.rpow_pos_of_pos hn₀ _
  have hd' : 1/L ≤ d := by
    apply (div_le_iff₀ hL).2
    exact (div_le_iff₀ hd).mp ((le_max_right Q' (1/d)).trans hLmin) |>.trans_eq (mul_comm L d)
  have hΔ₁ : h ≤ Δ := le_mul_of_one_le_left hh.le hQ'
  have hΔ₂ : Δ ≤ coarseRadius n := calc
    _ ≤ (n : ℝ)^(2/15:ℝ)*h := mul_le_mul_of_nonneg_right hcoarse hh.le
    _ = _ := by rw [show h = (n : ℝ)^(-(1/3):ℝ) from rfl, ← Real.rpow_add hn₀, coarseRadius]; norm_num
  have hu : u = h*L^(5/12-1/3 : ℝ) := by
    change cutoff (5/12) n = h*L^(5/12-1/3 : ℝ)
    rw [show h = cutoff (1/3) n by simpa only [LEANANCH.fitScale,h,neg_div] using
      (cutoff_one_third_eq_fitScale hn).symm]
    change scale n * L^(5/12 : ℝ) = scale n * L^(1/3:ℝ) * L^(5/12-1/3 : ℝ)
    rw [mul_assoc,← Real.rpow_add hL,show (1/3:ℝ)+(5/12-1/3) = 5/12 by ring]
  have hul : Δ/L ≤ u := by
    calc
      _ ≤ h := (div_le_iff₀ hL).2 (by
        dsimp [Δ]
        rw [mul_comm Q' h]
        exact mul_le_mul_of_nonneg_left ((le_max_left Q' (1/d)).trans hLmin) hh.le)
      _ ≤ _ := hu ▸ le_mul_of_one_le_right hh.le (Real.one_le_rpow hL₁ (by norm_num))
  have huu : u ≤ Δ*L^6 := by
    rw [hu,← Real.rpow_natCast]
    exact mul_le_mul hΔ₁ (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num))
      (Real.rpow_nonneg hL.le _) (hh.le.trans hΔ₁)
  have hsum : ENNReal.ofReal (ε/3)+ENNReal.ofReal (ε/3)+ENNReal.ofReal (ε/3) =
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hε₃.le hε₃.le,
      ← ENNReal.ofReal_add (add_nonneg hε₃.le hε₃.le) hε₃.le]
    congr 1
    ring
  refine ((hfit.union hann).union hanchor).mono hsum.le ?_
  rintro row ⟨⟨hfit,_,hann⟩,hanchor⟩ F hF
  have hball := hfit F hF
  refine ⟨hball,?_⟩
  let T := cutoffMoment (combRows D) χ ω F t ((n : ℝ)^(-1/1000 : ℝ))
  let Y := radialTilt (foldedRow (symmetricRow D.density) F t) d u
  have hcenter : |t-t| ≤ d := by rw [sub_self,abs_zero]; exact hd.le
  have hlocal (x : ℝ) (hx : |x-t| ≤ 1/L) : |F x-x| ≤ Δ := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hx.trans hd')
    have hx' : x ∈ Icc (t-d) (t+d) := ⟨by linarith,by linarith⟩
    have hbound := hball.2 x hx'
    exact hbound.trans (by
      simpa only [fittingFloor,Δ,h,fitScale,neg_div] using
        (mul_le_mul_of_nonneg_right (le_max_right 1 Q) hh.le))
  have hR4 := (hann F hF).2.2 t hcenter Δ
    ⟨by simpa only [h,fitScale,neg_div] using hΔ₁,
      hΔ₂.trans (le_mul_of_one_le_left (hh.le.trans (hΔ₁.trans hΔ₂)) (by norm_num))⟩
    hlocal u ⟨hul,huu⟩
  have hY := hwin T Y u hul (hgeom.2.1.trans (hd₁.trans (by norm_num))) (hanchor F hF t hcenter)
    (by simpa only [T,Y,preliminaryRadius,h,L,Δ,neg_div] using hR4)
  have hr₀ : 0 < scale n := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hn₀ hL) _)
  change |Y / (scale n*L)| ≤ θ
  rw [abs_div,abs_of_pos (mul_pos hr₀ hL)]
  exact (div_le_iff₀ (mul_pos hr₀ hL)).2 hY

#print axioms eventual_comb_window_fitting

end GW.LEANFULLD
