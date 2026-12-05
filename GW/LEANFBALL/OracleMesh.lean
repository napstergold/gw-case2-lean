import GW.LEANH1.Sampling
import GW.LEANG4.Score
import GW.LEANH2.Oracle
import GW.LEANEMP.Bernstein
import GW.LEANG3.JointException

/-! Simultaneous Bernstein control of deterministic oracle scores on the
actual compact row. The score can depend on centre, scale, cut and orientation. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFBALL

open LEANG1 LEANH1 LEANMIX

/-- Finite deterministic families of signed scores under the occupied-cell
experiment. The response envelopes and uncentred second moments may vary
with the grid index. -/
theorem compact_oracle_mesh (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] (n : ℕ) (g : κ → Observation → ℝ)
    (hg : ∀ k, Measurable (g k)) (A V : κ → ℝ)
    (hA : ∀ k, 0 < A k) (hV : ∀ k, 0 ≤ V k)
    (hbound : ∀ k, ∀ᵐ o ∂observationLaw μ id, |g k o| ≤ A k)
    (hmoment : ∀ k, (∫ o, g k o ^ 2 ∂observationLaw μ id) ≤ V k)
    {u : ℝ} (hu : 0 < u) :
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal (Fintype.card κ * (2 * Real.exp (-u)))) (fun row =>
        ∀ k, |(∑ i, g k (row i)) - (n : ℝ) * (∫ o, g k o ∂observationLaw μ id)| ≤
          2 * Real.sqrt ((n : ℝ) * V k * u) + 4 * A k * u) := by
  classical
  let P := observationLaw μ id
  let Q := sampleLaw μ id n
  letI := observationLaw_probability μ validCDF_id
  letI := sampleLaw_probability μ validCDF_id n
  haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (observationLaw μ id))
  haveI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (sampleLaw μ id n))
  let mean (k : κ) := ∫ o, g k o ∂P
  let X (k : κ) (i : Fin n) (row : Sample n) := g k (row i) - mean k
  let threshold (k : κ) := 2 * Real.sqrt ((n : ℝ) * V k * u) + 4 * A k * u
  let bad (k : κ) := {row | threshold k ≤ |∑ i : Fin n, X k i row|}
  have hiid := sample_iid μ n
  have htransfer (f : Observation → ℝ) (hf : Measurable f) (i : Fin n) :
      (∫ row : Sample n, f (row i) ∂Q) = ∫ o, f o ∂P := by
    change _ = ∫ o, f o ∂observationLaw μ id
    rw [← hiid.2 i, integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]
  have htail (k : κ) : Q.real (bad k) ≤ 2 * Real.exp (-u) := by
    have hgI : Integrable (g k) P :=
      (integrable_const (A k)).mono' (hg k).aestronglyMeasurable (by
        simpa only [Real.norm_eq_abs] using hbound k)
    have hg₂ : Integrable (fun o => g k o ^ 2) P :=
      (integrable_const (A k ^ 2)).mono' ((hg k).pow_const 2).aestronglyMeasurable (by
        filter_upwards [hbound k] with o ho
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ho 2)
    have hmean : |mean k| ≤ A k := by
      refine abs_integral_le_integral_abs.trans ?_
      simpa using integral_mono_ae hgI.abs (integrable_const (A k)) (hbound k)
    have hXi (i : Fin n) : Measurable (X k i) :=
      ((hg k).comp (measurable_pi_apply i)).sub measurable_const
    have hX : iIndepFun (X k) Q :=
      hiid.1.comp (fun _ o => g k o - mean k) (fun _ => (hg k).sub measurable_const)
    have hbounded (i : Fin n) : ∀ᵐ row ∂Q, |X k i row| ≤ 2 * A k := by
      have ho : ∀ᵐ o ∂(Q.map (fun row : Sample n => row i)), |g k o| ≤ A k := by
        rw [hiid.2 i]
        exact hbound k
      have h := ae_of_ae_map (measurable_pi_apply i).aemeasurable ho
      filter_upwards [h] with row hrow
      exact (abs_sub _ _).trans (by linarith only [hrow, hmean])
    have hvar : (∫ o, (g k o - mean k) ^ 2 ∂P) ≤ V k := by
      calc
        _ = (∫ o, g k o ^ 2 ∂P) - (mean k) ^ 2 := by
          have hfun : (fun o => (g k o - mean k) ^ 2) =
              fun o => (g k o ^ 2 - (2 * mean k) * g k o) + mean k ^ 2 := by
            funext o
            ring
          have hmul : Integrable (fun o => (2 * mean k) * g k o) P :=
            hgI.const_mul (2 * mean k)
          rw [hfun]
          have hsum := integral_add (hg₂.sub hmul) (integrable_const (mean k ^ 2))
          simp only [Pi.sub_apply] at hsum
          rw [hsum, integral_sub hg₂ hmul, integral_const_mul, integral_const]
          have hP : P.real univ = 1 := by simp [Measure.real]
          rw [smul_eq_mul, hP, one_mul]
          change _ - 2 * mean k * mean k + mean k ^ 2 = _
          ring
        _ ≤ V k := sub_le_self _ (sq_nonneg _) |>.trans (hmoment k)
    have hc : (∫ o, g k o - mean k ∂P) = 0 := by
      rw [integral_sub hgI (integrable_const _), integral_const]
      simp [mean]
    have H := LEANEMP.bernstein_sqrt (Finset.univ : Finset (Fin n)) hXi hX
      (b := 2 * A k) (mul_pos (by norm_num) (hA k)) hu (fun _ => V k) (fun _ _ => hV k)
      (fun i _ => hbounded i) (fun i _ => (htransfer _ ((hg k).sub measurable_const) i).trans hc)
      (fun i _ => (htransfer _ (((hg k).sub measurable_const).pow_const 2) i).trans_le hvar)
    simpa [bad, threshold, nsmul_eq_mul, mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num,
      ← mul_assoc (2 : ℝ) 2 (A k)] using H
  have hbad : Q.real (⋃ k, bad k) ≤ Fintype.card κ * (2 * Real.exp (-u)) := by
    exact (measureReal_iUnion_fintype_le bad).trans (by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => htail k))
  have hmeasure : Q (⋃ k, bad k) ≤ ENNReal.ofReal (Fintype.card κ * (2 * Real.exp (-u))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q _)]
    exact ENNReal.ofReal_le_ofReal hbad
  apply LEANG3.Except.of_outer
  refine (measure_mono (t := ⋃ k, bad k) ?_).trans hmeasure
  intro row hrow
  push_neg at hrow
  obtain ⟨k, hk⟩ := hrow
  apply mem_iUnion.mpr
  refine ⟨k, ?_⟩
  change threshold k ≤ |∑ i : Fin n, X k i row|
  simpa [X, mean, threshold, Finset.sum_sub_distrib, nsmul_eq_mul] using hk.le

/-- The retained oracle score uses the deterministic test level at the
informative visit. The middle mark is counted once. -/
noncomputable def movingOracle (y b : ℝ) (S : Set ℝ) (w : ℝ → ℝ)
    (p : ℝ × ℝ) (i : Fin 3) : ℝ := by
  classical
  exact if i = 0 then
    if p.1 ∈ S then 1 / w p.1 else 0
  else if i = 1 then
    if p.1 ∈ S ∧ y + b ≤ p.2 then 1 / (w p.1 - p.2)
    else if p.2 ∈ S ∧ p.1 ≤ y - b then 1 / (w p.2 - p.1) else 0
  else
    if p.2 ∈ S then 1 / (w p.2 - 1) else 0

theorem measurable_movingOracle {S : Set ℝ} (hS : MeasurableSet S)
    {w : ℝ → ℝ} (hw : Measurable w) (y b : ℝ) :
    Measurable (fun o : Observation => movingOracle y b S w (visitPair o.1) o.2) := by
  have hp := visitPair_embedding.measurable.comp
    (measurable_fst : Measurable (Prod.fst : Observation → Schedule 1))
  have ht := measurable_fst.comp hp
  have hv := measurable_snd.comp hp
  have hmark (i : Fin 3) : MeasurableSet {o : Observation | o.2 = i} :=
    measurableSet_eq_fun measurable_snd measurable_const
  exact (Measurable.ite (hmark 0)
    ((measurable_const.div (hw.comp ht)).ite (ht hS) measurable_const)
    (Measurable.ite (hmark 1)
      ((measurable_const.div ((hw.comp ht).sub hv)).ite
        ((ht hS).inter (measurableSet_le measurable_const hv))
        ((measurable_const.div ((hw.comp hv).sub ht)).ite
          ((hv hS).inter (measurableSet_le ht measurable_const)) measurable_const))
      ((measurable_const.div ((hw.comp hv).sub measurable_const)).ite (hv hS) measurable_const)))

theorem abs_movingOracle_le {y b : ℝ} (hb : 0 < b) (h0 : b ≤ y) (h1 : b ≤ 1-y)
    {S : Set ℝ} {w : ℝ → ℝ} (hw : ∀ t ∈ S, |w t-y| ≤ b/2) (p : ℝ × ℝ) (i : Fin 3) :
    |movingOracle y b S w p i| ≤ 2 / b := by
  classical
  have hzero : |(0 : ℝ)| ≤ 2 / b := by rw [abs_zero]; positivity
  have hscore (t v : ℝ) (ht : t ∈ S) (hv : b ≤ |v-y|) : |1 / (w t-v)| ≤ 2/b := by
    simpa only [mul_one] using
      LEANG4.scaled_score_le (r := 1) (by norm_num) hb hv (hw t ht)
  unfold movingOracle
  split_ifs with hmark ht hmid hup hlo hv
  · simpa using hscore _ 0 ht (le_abs.mpr (Or.inr (by linarith)))
  · exact hzero
  · exact hscore _ _ hup.1 (le_abs.mpr (Or.inl (by linarith [hup.2])))
  · exact hscore _ _ hlo.1 (le_abs.mpr (Or.inr (by linarith [hlo.2])))
  · exact hzero
  · exact hscore _ 1 hv (le_abs.mpr (Or.inl h1))
  · exact hzero

/-- Varying the level inside half the cutoff costs at most a factor
two compared with the score at the centre, for each retained mark. -/
theorem abs_movingOracle_le_fixed {y b l u : ℝ} (hb : 0 < b) (h0 : b ≤ y)
    (h1 : b ≤ 1-y) {w : ℝ → ℝ} (hw : ∀ t ∈ Ioc l u, |w t-y| ≤ b/2)
    (p : ℝ × ℝ) (i : Fin 3) :
    |movingOracle y b (Ioc l u) w p i| ≤ 2 * |LEANH2.retained y b 1 y l u p i| := by
  classical
  have hscore (t v : ℝ) (ht : t ∈ Ioc l u) (hv : b ≤ |v-y|) :
      |1 / (w t-v)| ≤ 2 * |1 / (y-v)| := by
    have htri := abs_sub_le v (w t) y
    rw [abs_sub_comm v (w t)] at htri
    have hd : |v-y| / 2 ≤ |w t-v| := by linarith only [htri, hw t ht, hv]
    have hv₀ : 0 < |v-y| := hb.trans_le hv
    rw [abs_div, abs_div, abs_one, abs_sub_comm y v]
    exact (div_le_div_of_nonneg_left zero_le_one (half_pos hv₀) hd).trans_eq (by ring)
  unfold movingOracle LEANH2.retained
  split_ifs with hmark ht hmid hup hlo hv
  · simpa using hscore _ 0 ht (le_abs.mpr (Or.inr (by linarith)))
  · norm_num
  · exact hscore _ _ hup.1 (le_abs.mpr (Or.inl (by linarith [hup.2])))
  · exact hscore _ _ hlo.1 (le_abs.mpr (Or.inr (by linarith [hlo.2])))
  · norm_num
  · exact hscore _ 1 hv (le_abs.mpr (Or.inl h1))
  · norm_num

/-- Transfer a second-moment estimate for a fixed-level retained oracle
to the moving-level comparison, under the same marked law and cutoff. -/
theorem movingOracle_second_moment_le_fixed (P : Measure Observation) [IsFiniteMeasure P]
    {y b l u : ℝ} (hb : 0 < b) (h0 : b ≤ y) (h1 : b ≤ 1-y)
    {w : ℝ → ℝ} (hm : Measurable w) (hw : ∀ t ∈ Ioc l u, |w t-y| ≤ b/2) :
    (∫ o : Observation, movingOracle y b (Ioc l u) w (visitPair o.1) o.2 ^ 2 ∂P) ≤
      4 * ∫ o : Observation, LEANH2.retained y b 1 y l u (visitPair o.1) o.2 ^ 2 ∂P := by
  let g (o : Observation) := movingOracle y b (Ioc l u) w (visitPair o.1) o.2
  let f (o : Observation) := LEANH2.retained y b 1 y l u (visitPair o.1) o.2
  have hg : Measurable g := measurable_movingOracle measurableSet_Ioc hm y b
  have hf : Measurable f := (LEANH2.measurable_retained ..).comp
    ((visitPair_embedding.measurable.comp measurable_fst).prodMk measurable_snd)
  have hi {q : Observation → ℝ} (hq : Measurable q) (hbound : ∀ o, |q o| ≤ 2/b) :
      Integrable (fun o => q o ^ 2) P := by
    apply (integrable_const ((2 / b) ^ 2)).mono' (hq.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun o => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound o) 2
  have hgi := hi hg (fun o => abs_movingOracle_le hb h0 h1 hw (visitPair o.1) o.2)
  have hfi := hi hf (fun o => by
    simpa using LEANH2.retained_bound (r := 1) (by norm_num) hb
      (show |y-y| ≤ b/2 by simpa using (half_pos hb).le) h0 h1 (a := l) (b := u) (visitPair o.1) o.2)
  change (∫ o, g o ^ 2 ∂P) ≤ 4 * ∫ o, f o ^ 2 ∂P
  rw [← integral_const_mul]
  apply integral_mono hgi (hfi.const_mul 4)
  intro o
  have h := abs_movingOracle_le_fixed hb h0 h1 hw (visitPair o.1) o.2
  change |g o| ≤ 2 * |f o| at h
  calc
    g o ^ 2 = |g o| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * |f o|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by rw [mul_pow, sq_abs]; norm_num

/-- Uniform oracle deviations for deterministic mesh tests. The statistic
uses a fit-free response and the compact row's exact law. -/
theorem moving_oracle_mesh (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] (n : ℕ) (y b : κ → ℝ) (S : κ → Set ℝ)
    (w : κ → ℝ → ℝ) (V : κ → ℝ)
    (hb : ∀ k, 0 < b k) (hy₀ : ∀ k, b k ≤ y k) (hy₁ : ∀ k, b k ≤ 1-y k)
    (hS : ∀ k, MeasurableSet (S k)) (hw : ∀ k, Measurable (w k))
    (hlevel : ∀ k, ∀ t ∈ S k, |w k t - y k| ≤ b k/2)
    (hV : ∀ k, 0 ≤ V k)
    (hmoment : ∀ k, (∫ o : Observation,
      (movingOracle (y k) (b k) (S k) (w k) (visitPair o.1) o.2) ^ 2
        ∂observationLaw μ id) ≤ V k)
    {u : ℝ} (hu : 0 < u) :
    let g k (o : Observation) := movingOracle (y k) (b k) (S k) (w k) (visitPair o.1) o.2
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal (Fintype.card κ * (2 * Real.exp (-u)))) (fun row =>
        ∀ k, |(∑ i, g k (row i)) - (n : ℝ) * (∫ o, g k o ∂observationLaw μ id)| ≤
          2 * Real.sqrt ((n : ℝ) * V k * u) + 8 / b k * u) := by
  intro g
  simpa only [show ∀ x : ℝ, 4 * (2 / x) = 8 / x by intro; ring] using
    compact_oracle_mesh μ n g (fun k => measurable_movingOracle (hS k) (hw k) ..)
      (fun k => 2/b k) V (fun k => div_pos (by norm_num) (hb k)) hV
      (fun k => ae_of_all _ fun o =>
        abs_movingOracle_le (hb k) (hy₀ k) (hy₁ k) (hlevel k) (visitPair o.1) o.2)
      hmoment hu

/-- One unit lattice index for each centre and cut, one index per
possible halving step, and the two sample orientations. -/
abbrev HalvingMeshIndex (n : ℕ) :=
  Bool × Fin (n ^ 4 + 1) × Fin (n + 1) × Fin (n ^ 4 + 1)

theorem halvingMesh_card_le (n : ℕ) :
    (Fintype.card (HalvingMeshIndex n) : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ 9 := by
  have h₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h : (n : ℝ) ^ 4 + 1 ≤ ((n : ℝ) + 1) ^ 4 := by
    nlinarith only [h₀, sq_nonneg (n : ℝ), pow_nonneg h₀ 3]
  simp only [HalvingMeshIndex, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  calc
    _ ≤ 2 * (((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 4)) := by gcongr
    _ = _ := by ring

/-- The polynomial number of deterministic tests permits the manuscript's
logarithmic Bernstein parameter with a vanishing simultaneous budget. -/
theorem halvingMesh_bernstein_budget (n : ℕ) :
    (Fintype.card (HalvingMeshIndex n) : ℝ) *
        (2 * Real.exp (-(20 * Real.log ((n : ℝ) + 1)))) ≤
      4 / ((n : ℝ) + 1) ^ 11 := by
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have hExp : Real.exp (20 * Real.log N) = N ^ 20 := by
    rw [mul_comm, ← Real.rpow_def_of_pos hN, ← Real.rpow_natCast N 20]
    norm_num
  change _ * (2 * Real.exp (-(20 * Real.log N))) ≤ 4 / N ^ 11
  rw [Real.exp_neg, hExp]
  calc
    _ ≤ 2 * N ^ 9 * (2 * (N ^ 20)⁻¹) :=
      mul_le_mul_of_nonneg_right (halvingMesh_card_le n) (by positivity)
    _ = _ := by field_simp; ring

#print axioms compact_oracle_mesh
#print axioms measurable_movingOracle
#print axioms abs_movingOracle_le
#print axioms abs_movingOracle_le_fixed
#print axioms movingOracle_second_moment_le_fixed
#print axioms moving_oracle_mesh
#print axioms halvingMesh_card_le
#print axioms halvingMesh_bernstein_budget

end GW.LEANFBALL
