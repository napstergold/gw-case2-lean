import GW.LEANFULLD.ConstructionTilt
import GW.LEANFULLD.Halving
import GW.LEANFULLD.Statement

/-! On a construction-size subsequence, the sign estimate and the
ordinary fitting bounds hold on the same sample event. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANG3 LEANMIX LEANFULLC LEANANCH LEANFBALL LEANJ4A
  LEANUNIF LEANTILT LEANI1
open LEANQR (symmetricRow)

set_option maxHeartbeats 950000 in
/-- The coefficient of the negative tilt is common to all separated
subsequences and all failure budgets. The local fitting ball is on
the smaller interval returned by halving. -/
theorem eventual_comb_negative_window_event {D : CombDesign} (hD : D.allowed)
    {t d : ℝ} (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000)) (hd : 0 < d) (hd₁ : d ≤ 1/100)
    (hflat : ∀ y, |y-t| ≤ d → Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore)
    {χ ω : ℝ → ℝ} (hmχ : Measurable χ) (hmω : Measurable ω)
    (hχ : ∀ r, χ r ∈ Icc 0 1) (hω : ∀ r, ω r ∈ Icc 0 1)
    (hχ₀ : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0) (hχ₁ : ∀ r, 2 ≤ r → χ r = 1)
    (hω₀ : ∀ r, 2*d ≤ r → ω r = 0) (hω₁ : ∀ r, r ≤ d → ω r = 1)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (obs : Observation) (hsign : S10_16 D t d χ ω μ) :
    ∃ c > (0 : ℝ), ∃ Q > (0 : ℝ),
      ∀ (idx : ℕ → ℕ), StrictMono idx → ∀ a > (0 : ℝ),
        (∀ j, a ≤ D.threshold (idx j)) → ∀ ε > (0 : ℝ),
        ∃ B > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
          let n := D.n (idx j)
          Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
            ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) t (d/8) B Q n F ∧
              radialTilt (foldedRow (symmetricRow D.density) F t) d (cutoff (5/12) n) /
                (scale n * Real.log n) ≤ -(c * D.threshold (idx j))) := by
  obtain ⟨c₅,hc₅,hsign⟩ := hsign
  obtain ⟨c,hc,hneg⟩ := eventually_comb_negative_window (ξ := 1/1000) (by norm_num) hc₅
  obtain ⟨Q,hQ,hfit⟩ := eventual_comb_local_fitting hD ht hd hd₁ hflat μ hμ obs
  obtain ⟨C,hC,hann⟩ := eventual_comb_signed_annular hD hd (b₀ := 1) one_pos hflat hmχ hmω
    hχ hω hχ₀ hχ₁ hω₀ hω₁ μ hμ obs
  refine ⟨c,hc,Q,hQ,?_⟩
  intro idx hidx a ha hsep ε hε
  have hε₃ : 0 < ε/3 := by positivity
  obtain ⟨B,hB,hfit⟩ := hfit (ε/3) hε₃
  obtain ⟨B₂,hB₂,hann⟩ := hann (ε/3) hε₃
  let Q' := max 1 Q
  have hQ' : 1 ≤ Q' := le_max_left _ _
  have hneg := hneg hB₂.le hC hQ' ha
  have hidxTop := hidx.tendsto_atTop
  have hnTop := (comb_sizes_strictMono hD).tendsto_atTop.comp hidxTop
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hcast
  have hcoarse := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/15)).comp
    hcast).eventually_ge_atTop Q'
  refine ⟨B,hB,?_⟩
  filter_upwards [hnTop.eventually hfit,hnTop.eventually hann,hidxTop.eventually (hsign (ε/3) hε₃),
    hnTop.eventually hneg,hnTop.eventually hcoarse,
    hnTop.eventually (hlog.eventually_ge_atTop (max Q' (8/d))),
    hnTop.eventually (hcast.eventually_gt_atTop 1)]
    with j hfit hann hsign hneg hcoarse hLmin hn
  let n := D.n (idx j)
  let L := Real.log n
  let h := (n : ℝ)^(-(1/3 : ℝ))
  let Δ := Q'*h
  let u := cutoff (5/12) n
  change 1 < (n : ℝ) at hn
  have hL : 0 < L := Real.log_pos hn
  have hL₁ : 1 ≤ L := hQ'.trans ((le_max_left Q' (8/d)).trans hLmin)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hh : 0 < h := Real.rpow_pos_of_pos hn₀ _
  have hd' : 1/L ≤ d/8 := by
    apply (div_le_iff₀ hL).2
    have hp := (div_le_iff₀ hd).1 ((le_max_right Q' (8/d)).trans hLmin)
    change 8 ≤ L*d at hp
    linarith only [hp,show d/8*L = L*d/8 by ring]
  have hΔ₁ : h ≤ Δ := le_mul_of_one_le_left hh.le hQ'
  have hΔ₂ : Δ ≤ coarseRadius n := calc
    _ ≤ (n : ℝ)^(2/15:ℝ)*h := mul_le_mul_of_nonneg_right hcoarse hh.le
    _ = _ := by rw [show h = (n : ℝ)^(-(1/3):ℝ) from rfl, ← Real.rpow_add hn₀, coarseRadius]; norm_num
  have hu : u = h*L^(1/12 : ℝ) := by
    rw [show u = scale n * L^(5/12 : ℝ) from rfl, show h = scale n * L^(1/3 : ℝ) from comb_fit_scale_eq n hn,
      mul_assoc,← Real.rpow_add hL]
    norm_num
  have hul : Δ/L ≤ u := calc
    _ ≤ h := (div_le_iff₀ hL).2 (by
      dsimp [Δ]
      rw [mul_comm Q' h]
      exact mul_le_mul_of_nonneg_left ((le_max_left Q' (8/d)).trans hLmin) hh.le)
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
  refine ((hfit.union hann).union hsign).mono hsum.le ?_
  rintro row ⟨⟨hfit,_,hann⟩,hsign⟩ F hF
  have hball := hfit F hF
  refine ⟨hball,?_⟩
  let T := cutoffMoment (combRows D) χ ω F t ((n : ℝ)^(-1/1000 : ℝ))
  let Y := radialTilt (foldedRow (symmetricRow D.density) F t) d u
  have hcenter : |t-t| ≤ d := by rw [sub_self,abs_zero]; exact hd.le
  have hlocal (x : ℝ) (hx : |x-t| ≤ 1/L) : |F x-x| ≤ Δ := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hx.trans hd')
    have hbound := hball.2 x ⟨by linarith,by linarith⟩
    exact hbound.trans (by
      simpa only [fittingFloor,Δ,h,fitScale,neg_div] using
        (mul_le_mul_of_nonneg_right (le_max_right 1 Q) hh.le))
  have hR4 := (hann F hF).2.2 t hcenter Δ
    ⟨by simpa only [h,fitScale,neg_div] using hΔ₁,
      hΔ₂.trans (le_mul_of_one_le_left (hh.le.trans (hΔ₁.trans hΔ₂)) (by norm_num))⟩
    hlocal u ⟨hul,huu⟩
  exact hneg T Y (D.a (idx j)) (hsep j)
    (by simpa only [T,combRows,neg_div] using hsign F hF t hcenter)
    (by simpa only [T,Y,preliminaryRadius,h,L,Δ,neg_div] using hR4)

#print axioms eventual_comb_negative_window_event

end GW.LEANFULLD
