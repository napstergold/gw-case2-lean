import GW.LEANJ4A.Coarse

/-! The deterministic passage from the sample single-scale comparison to
the two simultaneous fitting balls. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANJ4A

open LEANG1 LEANINT2 LEANMIX

noncomputable def halvingMesh (n : ℕ) : ℝ := (n : ℝ) ^ (-4 : ℝ)

noncomputable def halvingBuffer (r : ℝ) (n : ℕ) : ℝ := r / (32 * Real.log n)

noncomputable def fittingFloor (K : ℝ) (n : ℕ) : ℝ :=
  K * (n : ℝ) ^ (-(1 / 3) : ℝ)

def halvingGrid (n : ℕ) : Set ℝ := Set.range (fun k : ℤ => k * halvingMesh n)

private theorem lattice_bracket {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    ∃ l ∈ Set.range (fun k : ℤ => k * μ), ∃ u ∈ Set.range (fun k : ℤ => k * μ),
      l ≤ t ∧ t ≤ u ∧ t - l ≤ μ ∧ u - t ≤ μ := by
  let x := t / μ
  let l := ((⌊x⌋ : ℤ) : ℝ) * μ
  let u := ((⌈x⌉ : ℤ) : ℝ) * μ
  have hx : x * μ = t := div_mul_cancel₀ t hμ.ne'
  refine ⟨l, ⟨⌊x⌋, rfl⟩, u, ⟨⌈x⌉, rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Int.floor_le x) hμ.le).trans_eq hx
  · exact hx.symm.trans_le (mul_le_mul_of_nonneg_right (Int.le_ceil x) hμ.le)
  · have h := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one x).le hμ.le
    rw [hx, add_mul, one_mul] at h
    change t ≤ l + μ at h
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one x).le hμ.le
    rw [add_mul, hx, one_mul] at h
    change u ≤ t + μ at h
    linarith only [h]

private theorem eventual_halving_parameters {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop,
      0 < fittingFloor K n ∧ fittingFloor K n ≤ coarseRadius n ∧
      0 < halvingMesh n ∧ 0 ≤ halvingBuffer r n ∧ halvingMesh n ≤ halvingBuffer r n ∧
      halvingMesh n ≤ fittingFloor K n / 4 ∧ 4 * Real.log n * halvingBuffer r n ≤ r / 4 ∧
      ∀ k : ℕ, fittingFloor K n ≤ coarseRadius n / 2 ^ k → (k : ℝ) ≤ Real.log n := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hn
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 15)).comp hn
  have hmesh := (GW.LeanHalv.power_log_vanishes (by norm_num : (-4 : ℝ) < 0) 1).comp hn
  have hsmall := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 3)).comp hn
  filter_upwards [eventually_gt_atTop (1 : ℕ), hlarge.eventually_ge_atTop K,
    hlog.eventually_gt_atTop (3 * |Real.log (1 / K)|),
    hmesh.eventually_lt_const (show 0 < r / 32 by positivity),
    hsmall.eventually_lt_const (show 0 < K / 4 by positivity)] with n hn' hnK hnlog hm hs
  have hnl : (1 : ℝ) < n := by exact_mod_cast hn'
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hnl
  have hL : 0 < Real.log n := Real.log_pos hnl
  have hH : 0 < fittingFloor K n := mul_pos hK (Real.rpow_pos_of_pos hn₀ _)
  have hμ : 0 < halvingMesh n := Real.rpow_pos_of_pos hn₀ _
  have hbuf : 0 < halvingBuffer r n := div_pos hr (by positivity)
  have hidentity : (n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (2 / 15 : ℝ) = coarseRadius n := by
    rw [← Real.rpow_add hn₀, coarseRadius]
    congr 1
    norm_num
  have hfloor : fittingFloor K n ≤ coarseRadius n := by
    rw [fittingFloor, ← hidentity, mul_comm K]
    exact mul_le_mul_of_nonneg_left hnK (Real.rpow_nonneg hn₀.le _)
  have hmb : halvingMesh n ≤ halvingBuffer r n := by
    rw [halvingBuffer, le_div_iff₀ (by positivity : 0 < 32 * Real.log n)]
    change halvingMesh n * Real.log n ^ (1 : ℝ) < r / 32 at hm
    rw [Real.rpow_one] at hm
    linarith only [hm]
  have hmf : halvingMesh n ≤ fittingFloor K n / 4 := by
    have eq : (n : ℝ) ^ (-(11 / 3) : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) = halvingMesh n := by
      rw [← Real.rpow_add hn₀, halvingMesh]
      congr 1
      norm_num
    calc
      halvingMesh n = _ := eq.symm
      _ ≤ (K / 4) * (n : ℝ) ^ (-(1 / 3) : ℝ) :=
        mul_le_mul_of_nonneg_right hs.le (Real.rpow_nonneg hn₀.le _)
      _ = fittingFloor K n / 4 := by unfold fittingFloor; ring
  have hbudget : 4 * Real.log n * halvingBuffer r n ≤ r / 4 := by
    calc
      _ = r / 8 := by rw [halvingBuffer]; field_simp; ring
      _ ≤ r / 4 := by linarith
  refine ⟨hH, hfloor, hμ, hbuf.le, hmb, hmf, hbudget, ?_⟩
  intro k hk
  apply (GW.LeanHalv.dyadic_step_count (A := 1 / K) (one_div_pos.mpr hK) hH hk ?_ ?_).le
  · rw [Real.rpow_def_of_pos hn₀ (2 / 15)] at hidentity
    rw [fittingFloor, show (2 / 15 : ℝ) * Real.log n = Real.log n * (2 / 15) by ring, ← hidentity]
    field_simp
  · have hlog₁ := le_abs_self (Real.log (1 / K))
    change 3 * |Real.log (1 / K)| < Real.log n at hnlog
    linarith only [hnlog, hlog₁, hL]

/-- Once the single-scale sample comparison is available, the actual
coarse fitting event yields the two balls at the manuscript's rates.
The comparison premise includes both signs of the error in one bound. -/
theorem eventual_local_fitting_balls_of_single_scale
    (d : Observation) (design : Design) (hprob : IsProbabilityMeasure (design 1))
    (htwo : ∀ n ≠ 1, design n = 0)
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : (design 1).map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {y r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hlower : ENNReal.ofReal c • (volume : Measure ℝ).restrict (Icc (y - 2*r) (y + 2*r))
      ≤ rowMeasure design)
    (single : ∀ B > 0, ∃ K > 0, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (rowProbability d (design 1) hprob n : Measure Outcomes) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ fits (samplePrefix n ω),
          (∫⁻ x, sqError F id x ∂rowMeasure design) ≤ 128 * ENNReal.ofReal (preliminaryRadius B n ^ 2) →
          GW.LeanHalv.fitsOn F y r (coarseRadius n) →
          ∀ k : ℕ, fittingFloor K n ≤ coarseRadius n / 2 ^ k →
            ∀ s ∈ halvingGrid n, s ∈ Icc (y - r/4) (y + r/4) →
              (∀ t ∈ Icc (s - halvingBuffer r n) (s + halvingBuffer r n),
                |F t - t| ≤ coarseRadius n / 2 ^ k) →
              |F s - s| ≤ (coarseRadius n / 2 ^ k) / 4))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (rowProbability d (design 1) hprob n : Measure Outcomes) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ fits (samplePrefix n ω),
          (∫⁻ x, sqError F id x ∂rowMeasure design) ≤ 128 * ENNReal.ofReal (preliminaryRadius B n ^ 2) ∧
          GW.LeanHalv.fitsOn F y ((r / 4) / 2) (2 * fittingFloor K n)) := by
  obtain ⟨B, hB, hballs⟩ := eventual_coarse_fitting_balls d design hprob htwo hj hμ hM₀ hM
    hr hc hlower (half_pos hε)
  obtain ⟨K, hK, hs⟩ := single B hB
  refine ⟨B, hB, K, hK, ?_⟩
  filter_upwards [hballs, hs (ε / 2) (half_pos hε), eventual_halving_parameters hr hK]
    with n hb hs' hp
  obtain ⟨hH, hD, hμ, hbuf, hmb, hmf, hbud, hsteps⟩ := hp
  have hε' : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
    congr 1
    ring
  refine (hb.union hs').mono hε'.le ?_
  intro ω hω F hF
  have hglobal := (hω.1 F hF).1
  have hcoarse := (hω.1 F hF).2
  exact ⟨hglobal, GW.LeanHalv.cube_root_halving hF.1.1 hH hD hbuf hmb hmf hbud hsteps
    (fun t _ => lattice_bracket hμ t) (hω.2 F hF hglobal hcoarse)
    (fun t ht => hcoarse t ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩

#print axioms eventual_local_fitting_balls_of_single_scale

end GW.LEANJ4A
