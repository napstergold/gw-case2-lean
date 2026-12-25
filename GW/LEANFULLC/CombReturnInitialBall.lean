import GW.LEANFULLC.CombFittingIntegrals
import GW.LEANINT9.Sampling
import GW.LEANFBALL.PeelHandoff

/-! The bounded comb design supplies a common weighted and coarse
fitting event at the checkpoints, peaks and retained visits. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANJ4A LEANMIX LEANFBALL LEANINT9 LEANUNIF
open private comb_weight_eq_marginals from GW.LEANFULLC.CombFittingIntegrals

private theorem comb_return_row_floor {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) (hμ : μ.map visitPair = D.visitLaw) :
    ∃ c > (0 : ℝ), ENNReal.ofReal c • (volume : Measure ℝ).restrict (Ioo 0 1) ≤
      rowMeasure (twoVisitDesign μ) := by
  obtain ⟨c,hc,hfloor⟩ := comb_pooled_floor hD
  obtain ⟨K,hK,hKb⟩ := comb_density_bounds hD
  let V := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hf : ∀ᵐ v ∂V, c ≤ visitWeight D.density v := by
    filter_upwards [hfloor, ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv ht
    simpa only [comb_weight_eq_marginals hD ht] using hv
  refine ⟨c,hc,Measure.le_iff.mpr fun s hs => ?_⟩
  let g : ℝ → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_one.indicator hs
  have he := weighted_error_lintegral μ (comb_density_measurable hD) hμ hK.le
    (fun p _ => (hKb p).2) hg
  change (∫⁻ v, g v ∂rowMeasure (twoVisitDesign μ)) =
    2 * ∫⁻ v, ENNReal.ofReal (visitWeight D.density v)*g v ∂V at he
  rw [lintegral_indicator_one hs] at he
  rw [Measure.smul_apply, smul_eq_mul, he, ← lintegral_indicator_one hs,
    ← lintegral_const_mul _ hg]
  calc
    _ ≤ ∫⁻ v, ENNReal.ofReal (visitWeight D.density v) * g v ∂V := by
      exact lintegral_mono_ae (hf.mono fun v hv =>
        mul_le_mul_right' (ENNReal.ofReal_le_ofReal hv) (g v))
    _ ≤ _ := le_mul_of_one_le_left' (by norm_num)

set_option maxHeartbeats 600000 in
/-- The same exception supplies (R2)'s preliminary accuracy everywhere
in the fixed interval containing the tests' checkpoints and first visits. -/
theorem eventual_comb_return_initial_ball {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (d : Observation) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        RectangleCounts μ row ∧ ∀ F ∈ fits row,
          weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n ∧
          ∀ t ∈ Icc (1/10 : ℝ) (9/10), |F t-t| ≤ coarseRadius n) := by
  obtain ⟨c,hc,hfloor⟩ := comb_return_row_floor hD μ hμ
  obtain ⟨K,hK,hKb⟩ := comb_density_bounds hD
  have hcap p (_ : p ∈ orderedTriangle 0 1) := (hKb p).2
  have hJ := comb_density_measurable hD
  obtain ⟨A,hA,hball⟩ := eventual_compact_preliminary_ball d μ inferInstance hJ hμ hK.le
    hcap (half_pos hε)
  let B := Real.sqrt 128 * A
  let design := twoVisitDesign μ
  have hprob : IsProbabilityMeasure (design 1) := by simpa only [design, twoVisitDesign_at_one]
    using ‹IsProbabilityMeasure μ›
  have htwo : ∀ k ≠ 1, design k = 0 := fun _ hk => twoVisitDesign_at_other μ hk
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hDzero := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/5)).comp hcast
  have hrate : Tendsto (fun n : ℕ => 128*A^2*((n:ℝ)^(-(1/15):ℝ)*Real.log n^(1/3:ℝ)))
      atTop (𝓝 0) := by
    have ht := (LeanHalv.power_log_vanishes (by norm_num : (-(1/15):ℝ) < 0) (1/3)).comp hcast
    simpa only [Function.comp_apply,mul_zero] using ht.const_mul (128*A^2)
  filter_upwards [hball, compact_annular_rectangle_event μ hJ hμ hK.le hcap (half_pos hε),
    eventually_ge_atTop (2:ℕ), hDzero.eventually_le_const (by norm_num : (0:ℝ) < 1/12),
    hrate.eventually_lt_const (show 0 < c/8 by positivity)] with n hb hr hn hsmall hrate
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn₁
  have hlog := Real.log_nonneg hn₁
  have hb₀ : 0 ≤ preliminaryRadius A n := by unfold preliminaryRadius; positivity
  have hcoarse₀ : 0 < coarseRadius n := Real.rpow_pos_of_pos hn₀ _
  have hcoarse₁ : coarseRadius n / 2 ≤ 1/24 := by
    have H : coarseRadius n ≤ 1/12 := hsmall
    linarith only [H]
  have hscale : 128*preliminaryRadius A n^2 =
      (128*A^2*((n:ℝ)^(-(1/15):ℝ)*Real.log n^(1/3:ℝ)))*coarseRadius n^3 := by
    rw [preliminaryRadius, coarseRadius, mul_pow, mul_pow, ← Real.rpow_mul_natCast hn₀.le,
      ← Real.rpow_mul_natCast hlog, ← Real.rpow_mul_natCast hn₀.le]
    simp only [Nat.cast_ofNat]
    rw [show (1/6:ℝ)*2 = 1/3 by norm_num,
      show (-(1/3):ℝ)*2 = -(1/15)+(-(1/5))*3 by norm_num, Real.rpow_add hn₀]
    ring
  have hrate' : (128 : ℝ≥0∞)*ENNReal.ofReal (preliminaryRadius A n^2) <
      ENNReal.ofReal ((coarseRadius n/2)^2) *
        (ENNReal.ofReal c * ENNReal.ofReal (coarseRadius n/2)) := by
    rw [show (128 : ℝ≥0∞) = ENNReal.ofReal 128 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 128), ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    rw [hscale]
    convert mul_lt_mul_of_pos_right hrate (pow_pos hcoarse₀ 3) using 1
    ring
  have hw := weighted_ball_of_preliminary d design hprob htwo
    (by simpa only [design, twoVisitDesign_at_one] using hb)
  have hs := sample_exception_of_padded (n := n)
    (good := fun row => ∀ F ∈ fits row,
      weightedErrorSq design F ≤ 128*ENNReal.ofReal (preliminaryRadius A n^2))
    d μ inferInstance (by simpa only [design, twoVisitDesign_at_one, weightedErrorSq] using hw)
  have hbudget : ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  refine (hr.union hs).mono hbudget.le fun row hrow => ⟨hrow.1, fun F hF => ?_⟩
  have hweight : weightedErrorSq design F ≤ 128*ENNReal.ofReal (preliminaryRadius A n^2) :=
    hrow.2 F hF
  refine ⟨by simpa only [B, preliminaryRadius, mul_assoc] using weightedError_le hb₀ hweight, ?_⟩
  intro t ht
  have hsub : Icc (t-2*(1/24)) (t+2*(1/24)) ⊆ Ioo (0:ℝ) 1 :=
    fun _ hx => ⟨by linarith only [ht.1,hx.1], by linarith only [ht.2,hx.2]⟩
  have hlocal : ENNReal.ofReal c •
      (volume : Measure ℝ).restrict (Icc (t-2*(1/24)) (t+2*(1/24))) ≤ rowMeasure design :=
    le_trans (show _ ≤ ENNReal.ofReal c • (volume : Measure ℝ).restrict (Ioo 0 1) from by
      rw [Measure.le_iff]
      intro s _
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_left' (Measure.restrict_mono_set volume hsub s) _) hfloor
  exact LEANG3.coarse_of_weighted_ball hF.1.1 hcoarse₀ hcoarse₁ hlocal (hweight.trans_lt hrate')
    t ⟨by linarith, by linarith⟩

#print axioms eventual_comb_return_initial_ball

end GW.LEANFULLC
