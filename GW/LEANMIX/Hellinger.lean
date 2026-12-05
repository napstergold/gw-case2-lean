import GW.LEANMIX.Reduction
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ENNReal BigOperators

namespace GW.LEANMIX

noncomputable def hellingerTerm (F G : ℝ → ℝ) (c : Cell) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (cellMass F c) - Real.sqrt (cellMass G c)) ^ 2)

theorem measurable_hellingerTerm {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G) :
    Measurable (hellingerTerm F G) :=
  (((Real.continuous_sqrt.measurable.comp (measurable_cellMass hF)).sub
    (Real.continuous_sqrt.measurable.comp (measurable_cellMass hG))).pow_const 2).ennreal_ofReal

noncomputable def scheduleHellingerSq (F G : ℝ → ℝ) {n : ℕ} (v : Schedule n) : ℝ≥0∞ :=
  ∑ i : Fin (n + 2), hellingerTerm F G (occupied v i)

noncomputable def reducedHellingerSq (μ : Design) (F G : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ c, hellingerTerm F G c ∂cellBase μ

theorem schedule_hellinger_transfer (μ : Design) {F G : ℝ → ℝ}
    (hF : Measurable F) (hG : Measurable G) :
    reducedHellingerSq μ F G = ∑' n, ∫⁻ v, scheduleHellingerSq F G v ∂μ n :=
  lintegral_cellBase μ (measurable_hellingerTerm hF hG)

theorem full_hellinger_transfer (μ : Design) {F G : ℝ → ℝ}
    (hF : Measurable F) (hG : Measurable G) :
    (∑' n, ∫⁻ p, hellingerTerm F G (occupied p.1 p.2) ∂cellBaseAt μ n) =
      reducedHellingerSq μ F G := by
  rw [schedule_hellinger_transfer μ hF hG]
  congr 1
  funext n
  simp only [cellBaseAt, lintegral_finset_sum_measure, scheduleHellingerSq]
  rw [lintegral_finset_sum _ fun i _ =>
    show Measurable (fun v : Schedule n => hellingerTerm F G (occupied v i)) from
      (measurable_hellingerTerm hF hG).comp (measurable_occupied i)]
  apply Finset.sum_congr rfl
  intro i _
  have hpair : Measurable (fun v : Schedule n => (v, i)) :=
    measurable_id.prodMk measurable_const
  exact lintegral_map ((measurable_hellingerTerm hF hG).comp (measurable_occupied_prod n)) hpair

private theorem sqrt_gap_sum_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (Real.sqrt (∑ i ∈ s, a i) - Real.sqrt (∑ i ∈ s, b i)) ^ 2 ≤
      ∑ i ∈ s, (Real.sqrt (a i) - Real.sqrt (b i)) ^ 2 := by
  rw [sub_sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => ha i),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => hb i)]
  simp_rw [sub_sq, Real.sq_sqrt (ha _), Real.sq_sqrt (hb _), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have h := Real.sum_sqrt_mul_sqrt_le s ha hb
  linarith

private theorem sq_gap_le_four {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (a - b) ^ 2 ≤ 4 * (Real.sqrt a - Real.sqrt b) ^ 2 := by
  have ha1 : Real.sqrt a ≤ 1 := by simpa using Real.sqrt_le_sqrt ha.2
  have hb1 : Real.sqrt b ≤ 1 := by simpa using Real.sqrt_le_sqrt hb.2
  have hroot : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ (2 : ℝ) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by norm_num)).2 (by linarith)
  have hab : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
    nlinarith [Real.sq_sqrt ha.1, Real.sq_sqrt hb.1]
  rw [hab, mul_pow]
  calc
    _ ≤ (Real.sqrt a - Real.sqrt b) ^ 2 * 2 ^ 2 :=
      mul_le_mul_of_nonneg_left hroot (sq_nonneg _)
    _ = _ := by ring

noncomputable def sqError (F G : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((F x - G x) ^ 2)

private theorem measurable_sqError {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G) :
    Measurable (sqError F G) :=
  ((hF.sub hG).pow_const 2).ennreal_ofReal

/-- A visit value is a prefix sum of cell masses. Coarsening to that
prefix cannot increase the squared Hellinger distance. -/
theorem visit_error_le (F G : ℝ → ℝ) (hF : ValidCDF F) (hG : ValidCDF G)
    {n : ℕ} (v : Schedule n) (j : Fin (n + 1)) :
    sqError F G (v.val j) ≤ 4 * scheduleHellingerSq F G v := by
  have hj : j.val + 1 ≤ n + 2 := by omega
  let emb : Fin (j.val + 1) ↪ Fin (n + 2) := Fin.castLEEmb hj
  have hp := sqrt_gap_sum_le Finset.univ
    (fun i => cellMass F (occupied v (emb i)))
    (fun i => cellMass G (occupied v (emb i)))
    (fun i => cellMass_nonneg hF v (emb i)) (fun i => cellMass_nonneg hG v (emb i))
  change (Real.sqrt (∑ i : Fin (j.val + 1), cellMass F (occupied v (i.castLE hj))) -
      Real.sqrt (∑ i : Fin (j.val + 1), cellMass G (occupied v (i.castLE hj)))) ^ 2 ≤ _ at hp
  rw [sum_prefix_cellMass F v j, sum_prefix_cellMass G v j] at hp
  have hsubset : Finset.univ.map emb ⊆ Finset.univ := Finset.subset_univ _
  calc
    _ ≤ ENNReal.ofReal (4 * ∑ i : Fin (j.val + 1),
        (Real.sqrt (cellMass F (occupied v (emb i))) -
          Real.sqrt (cellMass G (occupied v (emb i)))) ^ 2) :=
      ENNReal.ofReal_le_ofReal ((sq_gap_le_four (hF.2 _ (v.property.2 j))
        (hG.2 _ (v.property.2 j))).trans (mul_le_mul_of_nonneg_left hp (by norm_num)))
    _ = 4 * ∑ i : Fin (j.val + 1), hellingerTerm F G (occupied v (emb i)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_sum_of_nonneg]
      · simp [hellingerTerm]
      · exact fun _ _ => sq_nonneg _
    _ ≤ _ := by
      apply mul_le_mul_left'
      unfold scheduleHellingerSq
      rw [← Finset.sum_map Finset.univ emb (fun i => hellingerTerm F G (occupied v i))]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => zero_le _)

noncomputable def truncVisitMeasure (μ : Design) (N : ℕ) : Measure ℝ :=
  visitMeasure (fun n => if n + 1 ≤ N then μ n else 0)

theorem truncated_error_le (μ : Design) (N : ℕ) {F G : ℝ → ℝ}
    (hF : ValidCDF F) (hG : ValidCDF G) :
    (∫⁻ x, sqError F G x ∂truncVisitMeasure μ N) ≤
      (4 * N : ℝ≥0∞) * reducedHellingerSq μ F G := by
  rw [truncVisitMeasure, lintegral_visitMeasure _ (measurable_sqError hF.1.measurable hG.1.measurable),
    schedule_hellinger_transfer μ hF.1.measurable hG.1.measurable, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn : n + 1 ≤ N
  · rw [if_pos hn, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) (by simp))]
    apply lintegral_mono_fn
    intro v
    calc
      _ ≤ ∑ _i : Fin (n + 1), 4 * scheduleHellingerSq F G v :=
        Finset.sum_le_sum fun i _ => visit_error_le F G hF hG v i
      _ = (4 * (n + 1) : ℝ≥0∞) * scheduleHellingerSq F G v := by
        simp [nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ _ := by
        gcongr
        exact_mod_cast hn
  · simp [hn]

theorem tail_error_le (μ : Design) {F G : ℝ → ℝ} (hF : ValidCDF F) (hG : ValidCDF G) :
    (∫⁻ x, sqError F G x ∂(firstMeasure μ + lastMeasure μ)) ≤
      4 * reducedHellingerSq μ F G := by
  have hg := measurable_sqError hF.1.measurable hG.1.measurable
  rw [lintegral_add_measure, firstMeasure, lastMeasure, lintegral_sum_measure, lintegral_sum_measure,
    schedule_hellinger_transfer μ hF.1.measurable hG.1.measurable, ← ENNReal.tsum_add,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  have hg0 : Measurable (fun v : Schedule n => sqError F G (v.val 0)) :=
    hg.comp (measurable_visit 0)
  rw [lintegral_map hg (measurable_visit 0), lintegral_map hg (measurable_visit (Fin.last n)),
    ← lintegral_add_left hg0, ← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_mono_fn
  intro v
  have hleft := sq_gap_le_four (hF.2 _ (v.property.2 0)) (hG.2 _ (v.property.2 0))
  have hright := sq_gap_le_four
    (a := 1 - F (v.val (Fin.last n))) (b := 1 - G (v.val (Fin.last n)))
    (by rcases hF.2 _ (v.property.2 (Fin.last n)) with ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩)
    (by rcases hG.2 _ (v.property.2 (Fin.last n)) with ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩)
  have hsign : (1 - F (v.val (Fin.last n)) - (1 - G (v.val (Fin.last n)))) ^ 2 =
      (F (v.val (Fin.last n)) - G (v.val (Fin.last n))) ^ 2 := by ring
  rw [hsign] at hright
  have h1 : sqError F G (v.val 0) ≤ 4 * hellingerTerm F G (occupied v 0) := by
    simpa [sqError, hellingerTerm, cellMass,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)] using ENNReal.ofReal_le_ofReal hleft
  have h2 : sqError F G (v.val (Fin.last n)) ≤
      4 * hellingerTerm F G (occupied v (Fin.last (n + 1))) := by
    rw [show Fin.last (n + 1) = (Fin.last n).succ from (Fin.succ_last n).symm, occupied_last]
    simpa [sqError, hellingerTerm, cellMass,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)] using ENNReal.ofReal_le_ofReal hright
  refine (add_le_add h1 h2).trans ?_
  rw [← mul_add]
  apply mul_le_mul_left'
  rw [scheduleHellingerSq, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  exact add_le_add_left (le_add_self) _

/-- The manuscript's weighted error bound for the bounded-count domination,
before substituting the stochastic Hellinger rate. -/
theorem weighted_error_le_truncated (μ : Design) (N : ℕ) (C : ℝ≥0∞)
    {F G : ℝ → ℝ} (hF : ValidCDF F) (hG : ValidCDF G)
    (hdom : visitMeasure μ ≤ C • truncVisitMeasure μ N) :
    (∫⁻ x, sqError F G x ∂rowMeasure μ) ≤
      (2 * C * (4 * N)) * reducedHellingerSq μ F G := by
  rw [rowMeasure_eq, lintegral_smul_measure, smul_eq_mul]
  have h := lintegral_mono' hdom (le_refl (sqError F G))
  rw [lintegral_smul_measure, smul_eq_mul] at h
  simpa only [mul_assoc] using mul_le_mul_left'
    (h.trans (mul_le_mul_left' (truncated_error_le μ N hF hG) C)) 2

theorem weighted_error_le_tails (μ : Design) (C : ℝ≥0∞)
    {F G : ℝ → ℝ} (hF : ValidCDF F) (hG : ValidCDF G)
    (hdom : visitMeasure μ ≤ C • (firstMeasure μ + lastMeasure μ)) :
    (∫⁻ x, sqError F G x ∂rowMeasure μ) ≤
      (2 * C * 4) * reducedHellingerSq μ F G := by
  rw [rowMeasure_eq, lintegral_smul_measure, smul_eq_mul]
  have h := lintegral_mono' hdom (le_refl (sqError F G))
  rw [lintegral_smul_measure, smul_eq_mul] at h
  simpa only [mul_assoc] using mul_le_mul_left'
    (h.trans (mul_le_mul_left' (tail_error_le μ hF hG) C)) 2

private theorem cellMass_midpoint (F G : ℝ → ℝ) (c : Cell) :
    cellMass (fun x => (F x + G x) / 2) c = (cellMass F c + cellMass G c) / 2 := by
  rcases c with x | (⟨x, y⟩ | y) <;> simp only [cellMass] <;> ring

private theorem sq_sqrt_gap_le_midpoint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤
      16 * (Real.sqrt ((a + b) / 2) - Real.sqrt b) ^ 2 := by
  let x := Real.sqrt a
  let y := Real.sqrt b
  let z := Real.sqrt ((a + b) / 2)
  change (x - y) ^ 2 ≤ 16 * (z - y) ^ 2
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hxs : x ^ 2 = a := Real.sq_sqrt ha
  have hys : y ^ 2 = b := Real.sq_sqrt hb
  have hzs : z ^ 2 = (a + b) / 2 := Real.sq_sqrt (by linarith)
  by_cases h0 : x + y = 0
  · have : x - y = 0 := by linarith
    simpa only [this, zero_pow (by decide : 2 ≠ 0)] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg (z - y))
  have hpos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm h0)
  have hzsum : z ≤ x + y := by
    apply (sq_le_sq₀ hz (add_nonneg hx hy)).mp
    nlinarith [mul_nonneg hx hy]
  have hfact : (x - y) * (x + y) = 2 * ((z - y) * (z + y)) := by nlinarith
  have habs : |x - y| * (x + y) = 2 * (|z - y| * (z + y)) := by
    simpa [abs_mul, abs_of_nonneg (add_nonneg hx hy), abs_of_nonneg (add_nonneg hz hy)] using
      congrArg abs hfact
  have hle : |x - y| ≤ 4 * |z - y| := by
    apply (mul_le_mul_right hpos).mp
    calc
      _ = 2 * (|z - y| * (z + y)) := habs
      _ ≤ 2 * (|z - y| * (2 * (x + y))) := by
        gcongr
        linarith
      _ = _ := by ring
  have hsq := (sq_le_sq₀ (abs_nonneg (x - y)) (by positivity : 0 ≤ 4 * |z - y|)).mpr hle
  simpa only [mul_pow, sq_abs, show (4 : ℝ) ^ 2 = 16 by norm_num] using hsq

/-- The ordinary squared Hellinger loss is bounded by sixteen times the
unscaled loss to the midpoint, including cells with zero mass. -/
theorem hellinger_le_midpoint (μ : Design) {F G : ℝ → ℝ}
    (hF : ValidCDF F) (hG : ValidCDF G) :
    reducedHellingerSq μ F G ≤
      16 * reducedHellingerSq μ (fun x => (F x + G x) / 2) G := by
  have hm : Measurable (fun x => (F x + G x) / 2) :=
    (hF.1.measurable.add hG.1.measurable).div_const 2
  rw [schedule_hellinger_transfer μ hF.1.measurable hG.1.measurable,
    schedule_hellinger_transfer μ hm hG.1.measurable, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_mono_fn
  intro v
  rw [scheduleHellingerSq, scheduleHellingerSq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold hellingerTerm
  rw [cellMass_midpoint]
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), ENNReal.ofReal_ofNat] using
    ENNReal.ofReal_le_ofReal
      (sq_sqrt_gap_le_midpoint (cellMass_nonneg hF v i) (cellMass_nonneg hG v i))

end GW.LEANMIX
