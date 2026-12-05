import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite rank chaining for the signed counts in equation (4). -/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal

namespace GW.LEANEMP

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- The maximum of the absolute values of a nonempty finite family. -/
def absMax (s : Finset ι) (hs : s.Nonempty) (X : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  s.sup' hs fun i => |X i ω|

private lemma exp_absMax_le_sum (s : Finset ι) (hs : s.Nonempty)
    (X : ι → Ω → ℝ) (t : ℝ) (ω : Ω) :
    Real.exp (t * absMax s hs X ω) ≤
      ∑ i ∈ s, (Real.exp (t * X i ω) + Real.exp (-t * X i ω)) := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' hs (fun i => |X i ω|)
  rw [absMax, he]
  calc
    _ ≤ Real.exp (t * X i ω) + Real.exp (-t * X i ω) := by
      rcases abs_choice (X i ω) with h | h
      · rw [h]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [h, mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    _ ≤ _ := single_le_sum (f := fun j => Real.exp (t * X j ω) + Real.exp (-t * X j ω))
      (fun j _ => add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hi

/-- The log-cardinality finite maximum estimate for sub-Gaussian increments. -/
theorem integral_absMax_le (s : Finset ι) (hs : s.Nonempty) (X : ι → Ω → ℝ)
    (hm : ∀ i ∈ s, Measurable (X i)) (c : ℝ≥0)
    (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) c μ) {t : ℝ} (ht : 0 < t) :
    Integrable (absMax s hs X) μ ∧
      (∫ ω, absMax s hs X ω ∂μ) ≤ Real.log (2 * (s.card : ℝ)) / t + c * t / 2 := by
  have hM : Measurable (absMax s hs X) := by
    convert Finset.measurable_sup' hs (fun i hi => (hm i hi).abs) using 1
    ext ω
    simp [absMax]
  have hcard : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hsum (u : ℝ) : Integrable
      (fun ω => ∑ i ∈ s, (Real.exp (u * X i ω) + Real.exp (-u * X i ω))) μ :=
    integrable_finset_sum s (fun i hi =>
      ((hX i hi).integrable_exp_mul u).add ((hX i hi).integrable_exp_mul (-u)))
  have hE (u : ℝ) : Integrable (fun ω => Real.exp (u * absMax s hs X ω)) μ :=
    (hsum u).mono' ((measurable_const.mul hM).exp.aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact exp_absMax_le_sum s hs X u ω)
  have hI : Integrable (absMax s hs X) μ :=
    (hE 1).mono' hM.aestronglyMeasurable (ae_of_all _ fun ω => by
      obtain ⟨i, _, he⟩ := exists_mem_eq_sup' hs (fun i => |X i ω|)
      have hn : 0 ≤ absMax s hs X ω := by simpa only [absMax, he] using abs_nonneg (X i ω)
      rw [Real.norm_of_nonneg hn, one_mul]
      linarith [Real.add_one_le_exp (absMax s hs X ω)])
  have hlog : t * (∫ ω, absMax s hs X ω ∂μ) ≤
      Real.log (2 * (s.card : ℝ)) + c * t ^ 2 / 2 := by
    apply Real.exp_le_exp.mp
    rw [← integral_const_mul, Real.exp_add, Real.exp_log (by positivity : 0 < 2 * (s.card : ℝ))]
    calc
      _ ≤ ∫ ω, Real.exp (t * absMax s hs X ω) ∂μ :=
        convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
          (ae_of_all _ fun _ => Set.mem_univ _) (hI.const_mul t) (hE t)
      _ ≤ ∫ ω, ∑ i ∈ s, (Real.exp (t * X i ω) + Real.exp (-t * X i ω)) ∂μ :=
        integral_mono (hE t) (hsum t) (exp_absMax_le_sum s hs X t)
      _ ≤ _ := by
        change (∫ ω, ∑ i ∈ s, ((fun ω => Real.exp (t * X i ω)) +
          fun ω => Real.exp (-t * X i ω)) ω ∂μ) ≤ _
        rw [integral_finset_sum s (fun i hi =>
          ((hX i hi).integrable_exp_mul t).add ((hX i hi).integrable_exp_mul (-t)))]
        calc
          _ ≤ ∑ i ∈ s, (Real.exp (c * t ^ 2 / 2) + Real.exp (c * t ^ 2 / 2)) := by
            apply sum_le_sum
            intro i hi
            rw [integral_add' ((hX i hi).integrable_exp_mul t) ((hX i hi).integrable_exp_mul (-t))]
            apply add_le_add ((hX i hi).mgf_le t)
            simpa only [neg_sq] using (hX i hi).mgf_le (-t)
          _ = _ := by simp; ring
  refine ⟨hI, (mul_le_mul_left ht).mp ?_⟩
  convert hlog using 1
  field_simp <;> ring

/-- Lower-left prefix in the two rank orders of a fixed sample. -/
def rankPrefix {n : ℕ} (rx ry : Fin n ≃ Fin n) (a b : ℕ) : Finset (Fin n) :=
  univ.filter fun i => (rx i).val < a ∧ (ry i).val < b

theorem rankPrefix_mono {n : ℕ} (rx ry : Fin n ≃ Fin n)
    {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) :
    rankPrefix rx ry a b ⊆ rankPrefix rx ry c d := by
  intro i hi
  simp only [rankPrefix, mem_filter, mem_univ, true_and] at hi ⊢
  exact ⟨hi.1.trans_le ha, hi.2.trans_le hb⟩

private lemma card_rank_strip {n : ℕ} (r : Fin n ≃ Fin n) (a c : ℕ) :
    (univ.filter fun i => a ≤ (r i).val ∧ (r i).val < c).card ≤ c - a := by
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn (fun i : Fin n => (r i).val)
  · intro i hi
    simpa using hi
  · exact (Fin.val_injective.comp r.injective).injOn

/-- Rounding both lower-left cuts outwards changes at most the two marginal strips. -/
theorem card_rankPrefix_sdiff {n : ℕ} (rx ry : Fin n ≃ Fin n) (a b c d : ℕ) :
    (rankPrefix rx ry c d \ rankPrefix rx ry a b).card ≤ (c-a) + (d-b) := by
  let sx := univ.filter fun i => a ≤ (rx i).val ∧ (rx i).val < c
  let sy := univ.filter fun i => b ≤ (ry i).val ∧ (ry i).val < d
  have hs : rankPrefix rx ry c d \ rankPrefix rx ry a b ⊆ sx ∪ sy := by
    intro i hi
    simp only [rankPrefix, mem_sdiff, mem_filter, mem_univ, true_and] at hi
    simp only [sx, sy, mem_union, mem_filter, mem_univ, true_and]
    omega
  exact (card_le_card hs).trans
    ((card_union_le sx sy).trans (add_le_add (card_rank_strip rx a c) (card_rank_strip ry b d)))

private lemma level_spacing (K j : ℕ) (hj : j < K) :
    4 ^ (K - j) = 4 * 4 ^ (K - (j+1)) := by
  rw [show K - j = 1 + (K - (j+1)) by omega, pow_add]
  norm_num

private lemma level_cut_delta (K j u : ℕ) (hj : j < K) :
    (u/4) * 4^(K-j) ≤ u * 4^(K-(j+1)) ∧
      u * 4^(K-(j+1)) - (u/4) * 4^(K-j) ≤ 3 * 4^(K-(j+1)) := by
  have he : (u/4) * 4^(K-j) + (u%4) * 4^(K-(j+1)) = u * 4^(K-(j+1)) := by
    rw [level_spacing K j hj, ← mul_assoc, ← add_mul, mul_comm (u/4) 4, Nat.div_add_mod]
  have hu : u % 4 ≤ 3 := by omega
  have hm := Nat.mul_le_mul_right (4^(K-(j+1))) hu
  omega

/-- Adjacent rounded prefixes have at most six fine-rank cells' worth of points. -/
theorem card_rankPrefix_level_sdiff {n : ℕ} (rx ry : Fin n ≃ Fin n)
    (K j u v : ℕ) (hj : j < K) :
    (rankPrefix rx ry (u * 4^(K-(j+1))) (v * 4^(K-(j+1))) \
      rankPrefix rx ry ((u/4) * 4^(K-j)) ((v/4) * 4^(K-j))).card ≤
        6 * 4^(K-(j+1)) := by
  have hx := (level_cut_delta K j u hj).2
  have hy := (level_cut_delta K j v hj).2
  exact (card_rankPrefix_sdiff _ _ _ _ _ _).trans (by omega)

/-- A signed increment indexed by the pair of fine cut indices. -/
def rankIncrement {n : ℕ} (rx ry : Fin n ≃ Fin n) (K j : ℕ)
    (X : Fin n → Ω → ℝ) (uv : Fin (4^(j+1)) × Fin (4^(j+1))) (ω : Ω) : ℝ :=
  ∑ i ∈ (rankPrefix rx ry (uv.1.val * 4^(K-(j+1))) (uv.2.val * 4^(K-(j+1))) \
    rankPrefix rx ry ((uv.1.val/4) * 4^(K-j)) ((uv.2.val/4) * 4^(K-j))),
      X i ω

theorem rankIncrement_subGaussian {n : ℕ} (rx ry : Fin n ≃ Fin n)
    (K j : ℕ) (hj : j < K) (X : Fin n → Ω → ℝ)
    (hIndep : iIndepFun X μ) (hSub : ∀ i, HasSubgaussianMGF (X i) 1 μ)
    (uv : Fin (4^(j+1)) × Fin (4^(j+1))) :
    HasSubgaussianMGF (rankIncrement rx ry K j X uv)
      (6 * ((4 : ℕ)^(K-(j+1)) : ℕ)) μ := by
  let s := rankPrefix rx ry (uv.1.val * 4^(K-(j+1))) (uv.2.val * 4^(K-(j+1))) \
    rankPrefix rx ry ((uv.1.val/4) * 4^(K-j)) ((uv.2.val/4) * 4^(K-j))
  have h := HasSubgaussianMGF.sum_of_iIndepFun hIndep (s := s) (fun i _ => hSub i)
  change HasSubgaussianMGF (fun ω => ∑ i ∈ s, X i ω) _ μ
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans ?_⟩
  have hc := card_rankPrefix_level_sdiff rx ry K j uv.1.val uv.2.val hj
  apply Real.exp_le_exp.mpr
  gcongr
  exact_mod_cast hc


private abbrev LevelIndex (j : ℕ) := Fin (4^(j+1)) × Fin (4^(j+1))

private lemma level_nonempty (j : ℕ) : (univ : Finset (LevelIndex j)).Nonempty :=
  ⟨(⟨0, by positivity⟩, ⟨0, by positivity⟩), mem_univ _⟩

/-- Maximal adjacent increment between levels `j` and `j+1`. -/
def rankLevelMax {n : ℕ} (rx ry : Fin n ≃ Fin n) (K j : ℕ)
    (X : Fin n → Ω → ℝ) : Ω → ℝ :=
  absMax univ (level_nonempty j) (rankIncrement rx ry K j X)

theorem integral_rankLevelMax_le {n : ℕ} (rx ry : Fin n ≃ Fin n)
    (K j : ℕ) (hj : j < K) (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hSub : ∀ i, HasSubgaussianMGF (X i) 1 μ) :
    Integrable (rankLevelMax rx ry K j X) μ ∧
      (∫ ω, rankLevelMax rx ry K j X ω ∂μ) ≤
        8 * (j+1) * (2:ℝ)^K / (2:ℝ)^(j+1) := by
  let r : ℝ := (2:ℝ)^(K-(j+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hmeas : ∀ uv ∈ (univ : Finset (LevelIndex j)),
      Measurable (rankIncrement rx ry K j X uv) := by
    intro uv _
    exact Finset.measurable_sum _ (fun i _ => hX i)
  have hfin := integral_absMax_le _ (level_nonempty j) _ hmeas _
    (fun uv _ => rankIncrement_subGaussian rx ry K j hj X hIndep hSub uv)
    (t := r⁻¹) (inv_pos.mpr hr)
  refine ⟨hfin.1, hfin.2.trans ?_⟩
  have hsize : (2 * ((univ : Finset (LevelIndex j)).card : ℝ)) =
      2 * ((4:ℝ)^(j+1))^2 := by simp [LevelIndex, pow_two]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith
  have hlog : Real.log (2 * ((univ : Finset (LevelIndex j)).card : ℝ)) ≤
      5 * (j+1) := by
    rw [hsize, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    have hpos : (0:ℝ) ≤ (j:ℝ)+1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlog4 hpos]
  have hvar : (((6 * ((4:ℕ)^(K-(j+1)) : ℕ)) : ℝ≥0) : ℝ) = 6 * r^2 := by
    push_cast
    dsimp [r]
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm 2]
  have hs : (2:ℝ)^K = (2:ℝ)^(j+1) * r := by
    calc
      _ = (2:ℝ)^(j+1 + (K-(j+1))) := by congr 1; omega
      _ = _ := by rw [pow_add]
  rw [hvar, hs, div_inv_eq_mul]
  calc
    _ ≤ (5 * (j+1))*r + 6*r^2*r⁻¹/2 :=
      add_le_add_right (mul_le_mul_of_nonneg_right hlog hr.le) _
    _ ≤ _ := by
      have hq : (0:ℝ) < (2:ℝ)^(j+1) := by positivity
      have hcancel : 6 * r^2 * r⁻¹ / 2 = 3 * r := by
        field_simp
        <;> ring
      rw [hcancel, show 8 * ((j:ℝ)+1) * ((2:ℝ)^(j+1) * r) / (2:ℝ)^(j+1) =
          8 * ((j:ℝ)+1) * r by field_simp <;> ring]
      have hj' : (0:ℝ) ≤ j := by positivity
      nlinarith [mul_nonneg hj' hr.le]

private def roundCut (K j a : ℕ) : ℕ := a / 4^(K-j) * 4^(K-j)

private lemma cutIndex_lt (K j a : ℕ) (hj : j ≤ K) (ha : a < 4^K) :
    a / 4^(K-j) < 4^j := by
  refine (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_
  rwa [← pow_add, Nat.add_sub_of_le hj]

private lemma roundCut_coarse (K j a : ℕ) (hj : j < K) :
    roundCut K j a = (a / 4^(K-(j+1)) / 4) * 4^(K-j) := by
  unfold roundCut
  rw [Nat.div_div_eq_div_mul, mul_comm (4^(K-(j+1))) 4, ← level_spacing K j hj]

/-- Every rounded prefix is controlled by the sum of the adjacent level maxima. -/
theorem rankPrefix_chaining {n : ℕ} (rx ry : Fin n ≃ Fin n) (K : ℕ)
    (X : Fin n → Ω → ℝ) (a b : ℕ) (ha : a < 4^K) (hb : b < 4^K) (ω : Ω) :
    |∑ i ∈ rankPrefix rx ry a b, X i ω| ≤ ∑ j ∈ range K, rankLevelMax rx ry K j X ω := by
  have hstep (j : ℕ) (hj : j ≤ K) :
      |∑ i ∈ rankPrefix rx ry (roundCut K j a) (roundCut K j b), X i ω| ≤
        ∑ k ∈ range j, rankLevelMax rx ry K k X ω := by
    induction j with
    | zero =>
      have hcut (u : ℕ) (hu : u < 4^K) : roundCut K 0 u = 0 := by
        have h := cutIndex_lt K 0 u (Nat.zero_le _) hu
        simp only [Nat.sub_zero, pow_zero, Nat.lt_one_iff] at h
        simp [roundCut, h]
      simp [hcut a ha, hcut b hb, rankPrefix]
    | succ j ih =>
      have hj' : j < K := hj
      let u : Fin (4^(j+1)) := ⟨a / 4^(K-(j+1)), cutIndex_lt K (j+1) a hj ha⟩
      let v : Fin (4^(j+1)) := ⟨b / 4^(K-(j+1)), cutIndex_lt K (j+1) b hj hb⟩
      let s := rankPrefix rx ry (roundCut K j a) (roundCut K j b)
      let t := rankPrefix rx ry (roundCut K (j+1) a) (roundCut K (j+1) b)
      have hsub : s ⊆ t := by
        dsimp [s, t]
        rw [roundCut_coarse K j a hj', roundCut_coarse K j b hj']
        exact rankPrefix_mono _ _ (level_cut_delta K j u.val hj').1
          (level_cut_delta K j v.val hj').1
      have he : (∑ i ∈ t, X i ω) =
          rankIncrement rx ry K j X (u,v) ω + ∑ i ∈ s, X i ω := by
        rw [← Finset.sum_sdiff hsub]
        congr 1
        simp only [rankIncrement, s, t, roundCut_coarse K j a hj', roundCut_coarse K j b hj']
        rfl
      have hM : |rankIncrement rx ry K j X (u,v) ω| ≤ rankLevelMax rx ry K j X ω :=
        Finset.le_sup' (fun uv => |rankIncrement rx ry K j X uv ω|)
          (Finset.mem_univ (u,v))
      change |∑ i ∈ t, X i ω| ≤ _
      rw [he, sum_range_succ]
      exact (abs_add_le _ _).trans (by simpa only [add_comm] using add_le_add hM (ih (by omega)))
  simpa [roundCut] using hstep K le_rfl


/-- Rectangles in the two rank orders, with half-open cut conventions. -/
def rankRectangle {n : ℕ} (rx ry : Fin n ≃ Fin n)
    (a b c d : Fin (n+1)) : Finset (Fin n) :=
  univ.filter fun i => a.val ≤ (rx i).val ∧ (rx i).val < c.val ∧
    b.val ≤ (ry i).val ∧ (ry i).val < d.val

private lemma sum_rankRectangle {n : ℕ} (rx ry : Fin n ≃ Fin n)
    (a b c d : Fin (n+1)) (ha : a ≤ c) (hb : b ≤ d) (z : Fin n → ℝ) :
    ∑ i ∈ rankRectangle rx ry a b c d, z i =
      (∑ i ∈ rankPrefix rx ry c.val d.val, z i) -
        (∑ i ∈ rankPrefix rx ry a.val d.val, z i) -
        (∑ i ∈ rankPrefix rx ry c.val b.val, z i) +
        (∑ i ∈ rankPrefix rx ry a.val b.val, z i) := by
  have ha' : a.val ≤ c.val := ha
  have hb' : b.val ≤ d.val := hb
  simp only [rankRectangle, rankPrefix, sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | ring

theorem rankRectangle_chaining {n : ℕ} (rx ry : Fin n ≃ Fin n)
    (K : ℕ) (hK : n < 4^K) (X : Fin n → Ω → ℝ)
    (a b c d : Fin (n+1)) (ω : Ω) :
    |∑ i ∈ rankRectangle rx ry a b c d, X i ω| ≤
      4 * ∑ j ∈ range K, rankLevelMax rx ry K j X ω := by
  let M := ∑ j ∈ range K, rankLevelMax rx ry K j X ω
  have hl (u v : Fin (n+1)) : |∑ i ∈ rankPrefix rx ry u.val v.val, X i ω| ≤ M :=
    rankPrefix_chaining rx ry K X u.val v.val (by omega) (by omega) ω
  have hnonneg : 0 ≤ M := (abs_nonneg _).trans (hl a b)
  by_cases h : a ≤ c ∧ b ≤ d
  · rw [sum_rankRectangle rx ry a b c d h.1 h.2]
    set A := ∑ i ∈ rankPrefix rx ry c.val d.val, X i ω
    set B := ∑ i ∈ rankPrefix rx ry a.val d.val, X i ω
    set C := ∑ i ∈ rankPrefix rx ry c.val b.val, X i ω
    set D := ∑ i ∈ rankPrefix rx ry a.val b.val, X i ω
    have hA : |A| ≤ M := hl c d
    have hB : |B| ≤ M := hl a d
    have hC : |C| ≤ M := hl c b
    have hD : |D| ≤ M := hl a b
    have h₁ : |A-B-C| ≤ |A-B| + |C| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (A-B) (-C)
    have h₂ : |A-B| ≤ |A| + |B| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le A (-B)
    linarith [abs_add_le (A-B-C) D]
  · have he : rankRectangle rx ry a b c d = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro i hi
      simp only [rankRectangle, mem_filter, mem_univ, true_and] at hi
      exact h ⟨hi.1.trans hi.2.1.le, hi.2.2.1.trans hi.2.2.2.le⟩
    rw [he, sum_empty, abs_zero]
    exact mul_nonneg (by norm_num) hnonneg

private lemma geometric_weight_sum (K : ℕ) :
    (∑ j ∈ range K, ((j:ℝ)+1) / (2:ℝ)^(j+1)) =
      2 - ((K:ℝ)+2) / (2:ℝ)^K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, pow_succ (2:ℝ) K]
    field_simp <;> ring

private lemma exists_rank_scale {n : ℕ} (hn : 0 < n) :
    ∃ K : ℕ, n < 4^K ∧ 4^K ≤ 4*n := by
  have he : ∃ K : ℕ, n < 4^K := ⟨n, Nat.lt_pow_self (by decide : 1 < 4)⟩
  let K := Nat.find he
  have hK : n < 4^K := Nat.find_spec he
  have hk : K ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at hK
    omega
  have hprev : 4^(K-1) ≤ n := not_lt.mp (Nat.find_min he (by omega : K-1 < K))
  refine ⟨K, hK, ?_⟩
  calc
    4^K = 4^(K-1)*4 := by rw [← pow_succ]; congr 1; omega
    _ ≤ 4*n := by omega

/-- Independent uniform signs supply the unit sub-Gaussian marginals. -/
theorem rademacher_subGaussian (X : Ω → ℝ) (hX : Measurable X)
    (hLaw : μ.map X = ((1/2 : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac (-1)))) :
    HasSubgaussianMGF X 1 μ := by
  refine HasSubgaussianMGF.of_map (X := fun x : ℝ => x) hX.aemeasurable ?_
  rw [hLaw]
  refine ⟨fun t => (integrable_dirac.add_measure integrable_dirac).smul_measure (by norm_num),
    fun t => ?_⟩
  rw [mgf_smul_measure, mgf_add_measure integrable_dirac integrable_dirac,
    mgf_dirac', mgf_dirac']
  have hhalf : ((1/2 : ℝ≥0∞)).toReal = 1/2 := by norm_num [ENNReal.toReal_div]
  rw [hhalf]
  calc
    _ = Real.cosh t := by rw [Real.cosh_eq]; simp; ring
    _ ≤ _ := by simpa using Real.cosh_le_exp_half_sq t


/-- Signed counts on all rank rectangles of one fixed sample. The independent
coordinates need only be unit sub-Gaussian; in the paper they are Rademacher. -/
theorem integral_rankRectangle_absMax_le {n : ℕ} (hn : 0 < n)
    (rx ry : Fin n ≃ Fin n) (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hSub : ∀ i, HasSubgaussianMGF (X i) 1 μ) :
    let score := fun q : (Fin (n+1) × Fin (n+1)) × (Fin (n+1) × Fin (n+1)) =>
      fun ω => ∑ i ∈ rankRectangle rx ry q.1.1 q.1.2 q.2.1 q.2.2, X i ω
    (∫ ω, absMax univ univ_nonempty score ω ∂μ) ≤ 128 * Real.sqrt n := by
  dsimp only
  let score := fun q : (Fin (n+1) × Fin (n+1)) × (Fin (n+1) × Fin (n+1)) =>
    fun ω => ∑ i ∈ rankRectangle rx ry q.1.1 q.1.2 q.2.1 q.2.2, X i ω
  let Y := absMax univ univ_nonempty score
  obtain ⟨K, hK, hK'⟩ := exists_rank_scale hn
  let M := fun ω => ∑ j ∈ range K, rankLevelMax rx ry K j X ω
  have hscore (q : (Fin (n+1) × Fin (n+1)) × (Fin (n+1) × Fin (n+1))) :
      Measurable (score q) := Finset.measurable_sum _ (fun i _ => hX i)
  have hY_meas : Measurable Y := by
    convert Finset.measurable_sup' univ_nonempty (fun q _ => (hscore q).abs) using 1
    ext ω
    simp [Y, absMax]
  have hYM (ω : Ω) : Y ω ≤ 4 * M ω := by
    apply sup'_le
    intro q _
    exact rankRectangle_chaining rx ry K hK X q.1.1 q.1.2 q.2.1 q.2.2 ω
  have hY_nonneg (ω : Ω) : 0 ≤ Y ω := by
    obtain ⟨q, _, he⟩ := exists_mem_eq_sup' univ_nonempty (fun q => |score q ω|)
    change 0 ≤ univ.sup' univ_nonempty (fun q => |score q ω|)
    rw [he]
    exact abs_nonneg _
  have hlevel (j : ℕ) (hj : j ∈ range K) :=
    integral_rankLevelMax_le rx ry K j (mem_range.mp hj) X hX hIndep hSub
  have hM_int : Integrable M μ := integrable_finset_sum _ (fun j hj => (hlevel j hj).1)
  have hY_int : Integrable Y μ := (hM_int.const_mul 4).mono' hY_meas.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hY_nonneg ω)]; exact hYM ω)
  have hM_bound : (∫ ω, M ω ∂μ) ≤ 16 * (2:ℝ)^K := by
    unfold M
    rw [integral_finset_sum _ (fun j hj => (hlevel j hj).1)]
    calc
      _ ≤ ∑ j ∈ range K, 8 * (j+1) * (2:ℝ)^K / (2:ℝ)^(j+1) :=
        sum_le_sum (fun j hj => (hlevel j hj).2)
      _ = 8 * (2:ℝ)^K * (∑ j ∈ range K, ((j:ℝ)+1)/(2:ℝ)^(j+1)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ _ := by
        rw [geometric_weight_sum]
        have hd : (0:ℝ) ≤ ((K:ℝ)+2)/(2:ℝ)^K := by positivity
        nlinarith [mul_nonneg hd (show (0:ℝ) ≤ (2:ℝ)^K by positivity)]
  have hscale : (2:ℝ)^K ≤ 2 * Real.sqrt n := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    rw [← sq, ← sq]
    have hp : ((2:ℝ)^K)^2 = (4:ℝ)^K := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hp, show (2 * Real.sqrt n)^2 = 4 * (Real.sqrt n)^2 by ring, Real.sq_sqrt (by positivity)]
    exact_mod_cast hK'
  change (∫ ω, Y ω ∂μ) ≤ _
  calc
    _ ≤ ∫ ω, 4 * M ω ∂μ := integral_mono hY_int (hM_int.const_mul _) hYM
    _ = 4 * (∫ ω, M ω ∂μ) := integral_const_mul _ _
    _ ≤ _ := by linarith


end
end GW.LEANEMP
