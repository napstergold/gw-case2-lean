import GW.LEANBM2.TwoSided
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.OptionalStopping

/-! A normalized Gaussian exponential martingale bounds finite-grid crossings. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace GW.LEANBM2

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private theorem integral_exp_centered {X : Ω → ℝ} {v : ℝ≥0}
    (hlaw : P.map X = gaussianReal 0 v) :
    (∫ ω, Real.exp (X ω - (v : ℝ) / 2) ∂P) = 1 := by
  simp_rw [sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (X _))]
  rw [integral_const_mul]
  have hmgf := mgf_gaussianReal hlaw 1
  simp only [mgf, one_mul, zero_mul, zero_add, one_pow, mul_one] at hmgf
  rw [hmgf, ← Real.exp_add]
  simp

omit [IsProbabilityMeasure P] in
private theorem integrable_exp_centered {X : Ω → ℝ} {v : ℝ≥0}
    (hlaw : P.map X = gaussianReal 0 v) :
    Integrable (fun ω => Real.exp (X ω - (v : ℝ) / 2)) P := by
  by_contra hn
  exact one_ne_zero ((integral_exp_centered hlaw).symm.trans (integral_undef hn))

private theorem grid_maximal
    (hB : ∀ t, Measurable (B t)) (hind : IndependentIncrements B P)
    (hlaw : ∀ s t : ℝ≥0, s ≤ t →
      P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0)
    (N : ℕ) (K c : ℝ) (hK : (t N : ℝ) ≤ K) :
    P {ω | ∃ i ≤ N, c < B (t i) ω - B 0 ω} ≤ ENNReal.ofReal (Real.exp (K / 2 - c)) := by
  classical
  let D (i : ℕ) (ω : Ω) := B (t (i + 1)) ω - B (t i) ω
  let past (i : ℕ) (ω : Ω) (j : (Finset.range i : Finset ℕ)) := D j ω
  have hD (i : ℕ) : Measurable (D i) := (hB _).sub (hB _)
  have hpast (i : ℕ) : Measurable (past i) := measurable_pi_lambda _ fun j => hD j
  let F : Filtration ℕ m := {
    seq := fun i => MeasurableSpace.comap (past i) inferInstance
    mono' := by
      intro i j hij
      let proj (x : ↥(Finset.range j) → ℝ) (k : ↥(Finset.range i)) : ℝ :=
        x ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp k.property).trans_le hij)⟩
      have hp : Measurable proj := measurable_pi_lambda _ fun _ => measurable_pi_apply _
      change MeasurableSpace.comap (proj ∘ past j) _ ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hp.comap_le
    le' := fun i => (hpast i).comap_le
  }
  let M (i : ℕ) (ω : Ω) := Real.exp (B (t i) ω - B 0 ω - (t i : ℝ) / 2)
  let L (i : ℕ) (ω : Ω) := Real.exp (D i ω - ((t (i + 1) - t i : ℝ≥0) : ℝ) / 2)
  have hMt (i : ℕ) : (∫ ω, M i ω ∂P) = 1 := by
    simpa only [M, tsub_zero] using integral_exp_centered (hlaw 0 (t i) (zero_le _))
  have hMi (i : ℕ) : Integrable (M i) P := by
    simpa only [M, tsub_zero] using integrable_exp_centered (hlaw 0 (t i) (zero_le _))
  have hLt (i : ℕ) : (∫ ω, L i ω ∂P) = 1 :=
    integral_exp_centered (hlaw _ _ (ht (Nat.le_succ _)))
  have hadapt : Adapted F M := by
    intro i
    apply Measurable.stronglyMeasurable
    let f (x : ↥(Finset.range i) → ℝ) :=
      Real.exp ((∑ k, x k) - (t i : ℝ) / 2)
    have hf : Measurable f :=
      ((Finset.measurable_sum _ fun k _ => measurable_pi_apply k).sub_const _).exp
    have hcomp : M i = f ∘ past i := by
      funext ω
      simp only [M, f, Function.comp_apply, past]
      rw [Finset.sum_coe_sort (Finset.range i) (fun k => D k ω)]
      unfold D
      rw [Finset.sum_range_sub (fun k => B (t k) ω), ht0]
    rw [hcomp]
    exact hf.comp (Measurable.of_comap_le le_rfl)
  have hstep (i : ℕ) : M (i + 1) = fun ω => M i ω * L i ω := by
    funext ω
    dsimp [M, L, D]
    rw [← Real.exp_add, NNReal.coe_sub (ht (Nat.le_succ _))]
    congr 1
    ring
  have hind' (i : ℕ) : Indep (MeasurableSpace.comap (D i) (borel ℝ)) (F i) P := by
    let S := Finset.range i
    have hgroups := (hind t ht).indepFun_finset {i} S
      (Finset.disjoint_singleton_left.mpr Finset.not_mem_range_self) hD
    let get (x : ({i} : Finset ℕ) → ℝ) := x ⟨i, Finset.mem_singleton_self i⟩
    have h := hgroups.comp (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ↥({i} : Finset ℕ)) : Measurable get)
      measurable_id
    exact h
  have hmart : Martingale M F P := by
    refine martingale_nat hadapt hMi fun i => ?_
    have hLm : StronglyMeasurable[MeasurableSpace.comap (D i) (borel ℝ)] (L i) :=
      ((Measurable.of_comap_le le_rfl).sub_const _).exp.stronglyMeasurable
    have hc := condExp_indep_eq (hD i).comap_le (F.le i) hLm (hind' i)
    rw [hLt] at hc
    rw [hstep]
    refine ((condExp_mul_of_stronglyMeasurable_left (hadapt i) ?_ ?_).trans ?_).symm
    · change Integrable (fun ω => M i ω * L i ω) P
      rw [← hstep]
      exact hMi _
    · exact integrable_exp_centered (hlaw _ _ (ht (Nat.le_succ _)))
    · filter_upwards [hc] with ω hω
      simp [hω]
  let ε : ℝ≥0 := ⟨Real.exp (c - K / 2), (Real.exp_pos _).le⟩
  let A := {ω | (ε : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_succ fun k => M k ω}
  have hle : P {ω | ∃ i ≤ N, c < B (t i) ω - B 0 ω} ≤ P A := by
    apply measure_mono
    rintro ω ⟨i, hi, hc⟩
    refine (show (ε : ℝ) ≤ M i ω from Real.exp_le_exp.mpr ?_).trans
      (Finset.le_sup' (f := fun k => M k ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    have h := (NNReal.coe_le_coe.mpr (ht hi)).trans hK
    change c - K / 2 ≤ B (t i) ω - B 0 ω - (t i : ℝ) / 2
    linarith
  refine hle.trans ?_
  have hnonneg : 0 ≤ M := fun _ _ => (Real.exp_pos _).le
  have hmax := maximal_ineq hmart.submartingale hnonneg (ε := ε) N
  have hleOne : (ε : ℝ≥0∞) * P A ≤ 1 := by
    refine hmax.trans ?_
    have h := integral_mono_measure (Measure.restrict_le_self (s := A))
      (Filter.Eventually.of_forall (hnonneg N)) (hMi N)
    rw [hMt] at h
    exact (ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_one
  have hInv : (ε : ℝ≥0∞)⁻¹ = ENNReal.ofReal (Real.exp (K / 2 - c)) := by
    rw [show (ε : ℝ≥0∞) = ENNReal.ofReal (Real.exp (c - K / 2)) from
      (ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le).symm,
      ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
    congr 2
    ring
  rw [← hInv, ENNReal.le_inv_iff_mul_le, mul_comm]
  exact hleOne

private theorem measure_finset_crossing
    (hB : ∀ t, Measurable (B t)) (hind : IndependentIncrements B P)
    (hlaw : ∀ s t : ℝ≥0, s ≤ t →
      P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (s : Finset ℝ≥0) {K : ℝ} (hK : 0 ≤ K) (hs : ∀ u ∈ s, (u : ℝ) ≤ K) (c : ℝ) :
    P {ω | ∃ u ∈ s, c < B u ω - B 0 ω} ≤ ENNReal.ofReal (Real.exp (K / 2 - c)) := by
  classical
  let S := insert 0 s
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨0, by simp [S]⟩
  let e := S.orderIsoOfFin rfl
  let N := S.card - 1
  let t (i : ℕ) : ℝ≥0 := e ⟨min i N, (min_le_right _ _).trans_lt (by dsimp [N]; omega)⟩
  have ht : Monotone t := fun _ _ hij => e.monotone (min_le_min_right N hij)
  have htS (i : ℕ) : t i ∈ S := (e _).property
  have htcover (q : S) : ∃ i ≤ N, t i = q := by
    have hi := (e.symm q).isLt
    have hle : (e.symm q).val ≤ N := by dsimp [N]; omega
    exact ⟨_, hle, by simp [t, min_eq_left hle]⟩
  obtain ⟨i, _, hi⟩ := htcover ⟨0, by simp [S]⟩
  have ht0 : t 0 = 0 := le_antisymm ((ht (Nat.zero_le i)).trans_eq hi) (zero_le _)
  have htN : (t N : ℝ) ≤ K := by
    rcases Finset.mem_insert.mp (htS N) with h | h
    · simpa [h] using hK
    · exact hs _ h
  refine (measure_mono ?_).trans (grid_maximal hB hind hlaw t ht ht0 N K c htN)
  rintro ω ⟨u, hu, hcross⟩
  obtain ⟨i, hi, rfl⟩ := htcover ⟨u, Finset.mem_insert_of_mem hu⟩
  exact ⟨i, hi, hcross⟩

/-- Uniform bound for the pasted process, valid on every finite rational grid. -/
noncomputable def shellBound (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.exp (((n : ℝ) + 2) / 2 - (n : ℝ)^2 / 2))

theorem summable_shellBound : (∑' n, shellBound n) ≠ ∞ := by
  let f (n : ℕ) : ℝ≥0 :=
    ⟨2 * Real.exp (((n : ℝ) + 2) / 2 - (n : ℝ)^2 / 2), by positivity⟩
  have hf (n : ℕ) : shellBound n = (f n : ℝ≥0∞) := by
    unfold shellBound
    exact ENNReal.ofReal_eq_coe_nnreal (f n).coe_nonneg
  simp_rw [hf]
  apply ENNReal.tsum_coe_ne_top_iff_summable.mpr
  apply NNReal.summable_coe.mp
  apply (summable_nat_add_iff 4).mp
  refine (Real.summable_exp_neg_nat.mul_left 2).of_nonneg_of_le
    (fun n => (f (n + 4)).coe_nonneg) fun n => ?_
  dsimp [f]
  gcongr
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith [sq_nonneg (n : ℝ)]

theorem measure_twoSided_grid
    (hB : ∀ t, Measurable (B t)) (hind : FiniteIndependentIncrements B P)
    (hlaw : ∀ s t : ℝ≥0, s ≤ t →
      P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (n : ℕ) (s : Finset ℚ) :
    (P.prod P) {ω | ∃ q ∈ s, |(q : ℝ)| < (n : ℝ) + 2 ∧
      (n : ℝ)^2 / 2 < LEANBM.twoSided B q ω} ≤ shellBound n := by
  classical
  let K := (n : ℝ) + 2
  let c := (n : ℝ)^2 / 2
  let S := s.filter (fun q : ℚ => |(q : ℝ)| < K)
  let L := S.image (fun q : ℚ => Real.toNNReal (-(q : ℝ)))
  let R := S.image (fun q : ℚ => Real.toNNReal (q : ℝ))
  let A (T : Finset ℝ≥0) := {ω | ∃ u ∈ T, c < B u ω - B 0 ω}
  have hA (T : Finset ℝ≥0) : MeasurableSet (A T) := by
    have heq : A T = ⋃ u : T, {ω | c < B u ω - B 0 ω} := by ext ω; simp [A]
    rw [heq]
    exact MeasurableSet.iUnion fun u => measurableSet_lt measurable_const ((hB u).sub (hB 0))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hR : ∀ u ∈ R, (u : ℝ) ≤ K := by
    rintro u hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    rw [Real.coe_toNNReal']
    exact max_le (le_of_lt ((le_abs_self _).trans_lt (Finset.mem_filter.mp hq).2)) hK
  have hL : ∀ u ∈ L, (u : ℝ) ≤ K := by
    rintro u hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    rw [Real.coe_toNNReal']
    exact max_le (le_of_lt ((neg_le_abs _).trans_lt (Finset.mem_filter.mp hq).2)) hK
  have hsub : {ω | ∃ q ∈ s, |(q : ℝ)| < K ∧ c < LEANBM.twoSided B q ω} ⊆
      Prod.fst ⁻¹' A R ∪ Prod.snd ⁻¹' A L := by
    rintro ω ⟨q, hq, hqK, hcross⟩
    have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hq, hqK⟩
    rcases le_total (0 : ℝ) (q : ℝ) with hqpos | hqneg
    · left
      rw [LEANBM.twoSided_of_nonneg B hqpos ω] at hcross
      exact ⟨_, Finset.mem_image_of_mem _ hqS, hcross⟩
    · right
      rw [LEANBM.twoSided_of_nonpos B hqneg ω] at hcross
      exact ⟨_, Finset.mem_image_of_mem _ hqS, hcross⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [← Measure.map_apply measurable_fst (hA R), ← Measure.map_apply measurable_snd (hA L),
    Measure.map_fst_prod, Measure.map_snd_prod]
  simp only [measure_univ, one_smul]
  refine (add_le_add (measure_finset_crossing hB (independentIncrements_of_finite hind) hlaw R hK hR c)
    (measure_finset_crossing hB (independentIncrements_of_finite hind) hlaw L hK hL c)).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]
  rfl

/-- The LEANBM selector for a supplied half-line Brownian process. The finite-grid
maximal estimate, gap law and exterior independence are all derived. -/
theorem chernoff_spec_twoSided
    (hB : ∀ t, Measurable (B t))
    (hcont : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hind : FiniteIndependentIncrements B P)
    (hlaw : ∀ s t : ℝ≥0, s ≤ t →
      P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s)) :
    Measurable (LEANBM.chernoff (LEANBM.twoSided B)) ∧
      ∀ᵐ ω ∂(P.prod P), ∀ x, (∀ t, LEANBM.objective (LEANBM.twoSided B) ω t ≤
        LEANBM.objective (LEANBM.twoSided B) ω x) ↔ x = LEANBM.chernoff (LEANBM.twoSided B) ω := by
  refine LEANBM.chernoff_spec_of_finset (fun _ => LEANBM.measurable_twoSided hB _)
    (LEANBM.ae_continuous_twoSided hcont) summable_shellBound
    (measure_twoSided_grid hB hind hlaw) ?_ ?_
  · intro a b hab
    exact map_twoSided_sub hB hlaw (by exact_mod_cast hab.le)
  · intro a b hab s
    refine indepFun_exterior_gap (fun _ => LEANBM.measurable_twoSided hB _) ?_ hab s
    intro t ht
    exact independentIncrements_twoSided hB hind (fun i => (t i : ℝ))
      (fun i j hij => by
        change (t i : ℝ) ≤ (t j : ℝ)
        exact_mod_cast ht hij)

#print axioms grid_maximal
#print axioms summable_shellBound
#print axioms measure_twoSided_grid
#print axioms chernoff_spec_twoSided

end GW.LEANBM2
