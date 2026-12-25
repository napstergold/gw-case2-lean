import GW.LEANFULLB.FixedTruthShortGap
import GW.LEANFULLB.MixedPreliminary
import GW.LEANFULLA.Rectangles

/-! Common fitting, rectangle and short-gap events at a zero diagonal. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)
open LEANG3 (Except)
open LEANJ4A (preliminaryRadius)
open LEANFULLA (RectangleCounts)
open private mixed_ae_maximizers_superlevel from GW.LEANFULLB.MixedPreliminary
open private bounded_design from GW.LEANFULLA.Coarse

/-- The weighted fitting ball and rectangle event require smoothness
and schedule domination, with no positive-diagonal premise. -/
theorem eventual_fixed_truth_weighted_rectangles {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ ε > (0 : ℝ), ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      Except (mixedSamples μ n)
        (ENNReal.ofReal ε + ENNReal.ofReal (12/((n : ℝ)+1)^4))
        (fun row => RectangleCounts μ row ∧ ∀ F ∈ maximizingCDFs row,
          (∫⁻ x, sqError F id x ∂rowMeasure μ) ≤
            K * 16 * ENNReal.ofReal (preliminaryRadius B n ^ 2)) := by
  obtain ⟨K, hK, hweighted⟩ := mixed_weighted_error_of_hellinger hμ
  obtain ⟨hmass, h₀, h₁, _, _, hJ, _, hfirst, hlast, hmiddle, _⟩ := hμ
  have hbase : cellBase μ = (LEANFULLA.tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (LEANFULLA.tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)) := by
    rw [cellBase_split, hfirst, hmiddle, hlast]
    rfl
  obtain ⟨M, hM, hm₀, hm₁, hmJ⟩ :=
    bounded_design h₀.continuousOn h₁.continuousOn hJ.continuousOn
  have hsub : orderedTriangle (0 : ℝ) 1 ⊆ closedTriangle 0 1 :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  have hs₀ := h₀.continuousOn.mono Ioo_subset_Icc_self
  have hs₁ := h₁.continuousOn.mono Ioo_subset_Icc_self
  have hj := hJ.continuousOn.mono hsub
  letI : IsFiniteMeasure (cellBase μ) :=
    ⟨(LEANFULLA.cellBase_mass_le μ hbase hs₀ hs₁ hj hm₀ hm₁ hmJ).trans_lt
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)⟩
  letI : IsProbabilityMeasure (LEANFULLA.cellLaw μ) := by
    constructor
    rw [LEANFULLA.cellLaw, LEANFULLA.withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hmass]
  have hlaw (n : ℕ) : LEANFULLA.cellSampleLaw μ n = mixedSamples μ n := by
    unfold LEANFULLA.cellSampleLaw LEANFULLA.cellLaw mixedSamples
    rw [LEANFULLA.withDensity_eq_occupied]
  obtain ⟨C, A, hC, hA, hcover⟩ :=
    LEANFULLA.mixed_midpoint_root_cover μ hbase hs₀ hs₁ hj hM hm₀ hm₁ hmJ
  refine ⟨K, lt_top_iff_ne_top.mpr hK, fun ε hε => ?_⟩
  obtain ⟨B, hB, hfit⟩ := LEANFULLA.eventual_preliminary_ball μ hC hA hcover hε
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsize := ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hn).eventually_ge_atTop
    (8 * (3*M))
  refine ⟨B, hB, ?_⟩
  filter_upwards [hfit, hsize, eventually_gt_atTop (0 : ℕ)] with n hfit hsize hn
  have hrect := LEANFULLA.mixed_rectangle_exception μ hbase hM hm₀ hm₁ hmJ hn hsize
  rw [hlaw] at hfit hrect
  have hmax := mixed_ae_maximizers_superlevel μ n hmass
  have hlegal : Except (mixedSamples μ n) 0
      (fun row => ∀ F ∈ maximizingCDFs row, F ∈ LEANFULLA.superlevel row) :=
    Except.of_outer (ae_iff.mp hmax).le
  refine ((hfit.union hrect).union hlegal).mono (by rw [add_zero]) ?_
  rintro row ⟨⟨hfit, hrect⟩, hlegal⟩
  refine ⟨hrect, fun F hF => ?_⟩
  have hvalid := (hlegal F hF).1
  have hmid : reducedHellingerSq μ (fun x => (F x + x)/2) id ≤
      ENNReal.ofReal (preliminaryRadius B n ^ 2) := by
    rw [LEANFULLA.midpoint_distance_sq hvalid]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (Real.sqrt_nonneg _) (hfit F (hlegal F hF)) 2)
  rw [mul_assoc]
  exact (hweighted F id hvalid validCDF_id).trans (mul_le_mul_left'
    ((hellinger_le_midpoint μ hvalid validCDF_id).trans (mul_le_mul_left' hmid 16)) K)

/-- At each fixed cutoff multiple, the two vanishing exceptional budgets
can be joined with the fitting ball for every ordinary CDF maximizer. -/
theorem eventual_fixed_truth_short_gap_and_fitting {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y B₀ : ℝ}
    (hy : y ∈ Icc 0 1) (hzero : J (y,y) = 0) (hB₀ : 0 ≤ B₀) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ ε > (0 : ℝ), ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      Except (mixedSamples μ n) (ENNReal.ofReal ε)
        (fun row => RectangleCounts μ row ∧
          (∀ i : Fin n, row i ∉ fixedTruthShortCells y ((n : ℝ) ^ (-(1/5) : ℝ))
            (4*B₀*slowerRate n)) ∧
          ∀ F ∈ maximizingCDFs row,
            (∫⁻ x, sqError F id x ∂rowMeasure μ) ≤
              K * 16 * ENNReal.ofReal (preliminaryRadius B n ^ 2)) := by
  obtain ⟨K, hK, hfit⟩ := eventual_fixed_truth_weighted_rectangles hμ
  have hshort := fixed_truth_short_gap_event hμ hy hzero hB₀
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hden : Tendsto (fun n : ℕ => ((n : ℝ)+1)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp (tendsto_atTop_add_const_right atTop 1 hn)
  have hrect := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_const_nhds.div_atTop hden (a := (12 : ℝ)))
  simp only [Function.comp_apply, ENNReal.ofReal_zero] at hrect
  refine ⟨K, hK, fun ε hε => ?_⟩
  let e := ENNReal.ofReal (ε/3)
  have he : 0 < e := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨B, hB, hfit⟩ := hfit (ε/3) (by positivity)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hfit, hshort.eventually_le_const he, hrect.eventually_le_const he]
    with n hfit hshort hrect
  have hshort' : Except (mixedSamples μ n) e
      (fun row => ∀ i : Fin n, row i ∉ fixedTruthShortCells y ((n : ℝ) ^ (-(1/5) : ℝ))
        (4*B₀*slowerRate n)) := Except.of_outer (by simpa only [not_forall, not_not] using hshort)
  have hbudget : (e+e)+e = ENNReal.ofReal ε := by
    dsimp only [e]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine (hfit.union hshort').mono ?_ fun _ h => ⟨h.1.1, h.2, h.1.2⟩
  rw [← hbudget]
  exact add_le_add_right (add_le_add_left hrect _) _

#print axioms eventual_fixed_truth_weighted_rectangles
#print axioms eventual_fixed_truth_short_gap_and_fitting

end GW.LEANFULLB
