import GW.LEANJ1.Drift
import GW.LEANJ2.SecondMoment
import Mathlib.Probability.Integration
import Mathlib.Analysis.Convex.Integral
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

/-! Fourth-order prefix budgets for the fixed-size retained-score experiment. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANJ3

open LEANG1 LEANH2

/-- The diagonal part of the averaged sign budget costs one fourth
moment per observation. Distinct observations cost a product of second
moments, by independence in the actual finite sample law. -/
theorem sample_squared_energy_le (μ : Measure (LEANMIX.Schedule 1))
    [IsProbabilityMeasure μ] (n : ℕ) {Y : Observation → ℝ} (hY : Measurable Y)
    {B : ℝ} (hB : ∀ o, |Y o| ≤ B) :
    (∫ s : Sample n, (∑ i, Y (s i) ^ 2) ^ 2 ∂sampleLaw μ id n) ≤
      n * (∫ o, Y o ^ 4 ∂observationLaw μ id) +
        (n * (∫ o, Y o ^ 2 ∂observationLaw μ id)) ^ 2 := by
  classical
  letI := sampleLaw_probability μ LEANMIX.validCDF_id n
  letI := observationLaw_probability μ LEANMIX.validCDF_id
  let P := sampleLaw μ id n
  let m₂ := ∫ o, Y o ^ 2 ∂observationLaw μ id
  let m₄ := ∫ o, Y o ^ 4 ∂observationLaw μ id
  let X (i : Fin n) (s : Sample n) := Y (s i) ^ 2
  have hX (i : Fin n) : Measurable (X i) :=
    (hY.comp (measurable_pi_apply i)).pow_const 2
  have hprod (i j : Fin n) : Integrable (fun s => X i s * X j s) P := by
    refine ⟨((hX i).mul (hX j)).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (C := B ^ 2 * B ^ 2)
        (Eventually.of_forall fun s => ?_)⟩
    rw [norm_mul]
    exact mul_le_mul
      (by simpa [X, Real.norm_eq_abs, abs_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hB (s i)) 2)
      (by simpa [X, Real.norm_eq_abs, abs_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hB (s j)) 2)
      (norm_nonneg _) (sq_nonneg _)
  have hm (i : Fin n) (q : ℕ) :
      (∫ s : Sample n, Y (s i) ^ q ∂P) =
        ∫ o, Y o ^ q ∂observationLaw μ id := by
    rw [← sampleLaw_map_eval μ i,
      integral_map (measurable_pi_apply i).aemeasurable (hY.pow_const q).aestronglyMeasurable]
  have hpair (i j : Fin n) :
      (∫ s, X i s * X j s ∂P) = if i = j then m₄ else m₂ ^ 2 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      simpa only [X, ← pow_add] using hm i 4
    · rw [if_neg hij]
      have hind := ((sampleLaw_independent μ n).indepFun hij).comp
        (hY.pow_const 2) (hY.pow_const 2)
      change IndepFun (X i) (X j) P at hind
      change (∫ s, (X i * X j) s ∂P) = _
      rw [hind.integral_mul (hX i).aestronglyMeasurable (hX j).aestronglyMeasurable]
      change (∫ s : Sample n, Y (s i) ^ 2 ∂P) *
        (∫ s : Sample n, Y (s j) ^ 2 ∂P) = _
      rw [hm, hm, sq]
  have hrow (i : Fin n) : (∑ j : Fin n, if i = j then m₄ else m₂ ^ 2) ≤
      m₄ + n * m₂ ^ 2 := by
    calc
      _ ≤ ∑ j : Fin n, ((if i = j then m₄ else 0) + m₂ ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        split
        · linarith [sq_nonneg m₂]
        · simp only [zero_add, le_refl]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq, eq_comm]
  change (∫ s, (∑ i, X i s) ^ 2 ∂P) ≤ n * m₄ + (n * m₂) ^ 2
  conv_lhs =>
    arg 2
    ext s
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hprod i j]
  simp_rw [integral_finset_sum _ (fun j _ => hprod _ j), hpair]
  calc
    _ ≤ ∑ _i : Fin n, (m₄ + n * m₂ ^ 2) := Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- A single prefix's fourth power after centering is bounded by the
expected fourth power against an independent copy. The same integrable
envelope on the ghost row can be used for every prefix. -/
theorem centered_fourth_le_ghost {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {F G : Ω → ℝ}
    (hF : Integrable F P) (hG : Integrable G P) (x : ℝ)
    (hFG : ∀ y, (x - F y) ^ 4 ≤ G y) :
    (x - ∫ y, F y ∂P) ^ 4 ≤ ∫ y, G y ∂P := by
  have hsub : Integrable (fun y => x - F y) P := (integrable_const x).sub hF
  have hpow : Integrable (fun y => (x - F y) ^ 4) P := by
    apply hG.mono' ((measurable_const.aemeasurable.sub hF.aemeasurable).pow_const
      4).aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hFG y
  have hj := (show Even (4 : ℕ) by decide).convexOn_pow (𝕜 := ℝ)
  have h := hj.map_integral_le ((continuous_id.pow 4).continuousOn) isClosed_univ (Eventually.of_forall fun _ => mem_univ _)
    hsub hpow
  rw [integral_sub (integrable_const x) hF, integral_const] at h
  simp at h
  exact h.trans (integral_mono hpow hG hFG)

#print axioms sample_squared_energy_le
#print axioms centered_fourth_le_ghost

/-- The independent-copy experiment is invariant under swapping any
deterministic subset of pairs. In particular the sign mask can be
averaged after conditioning on the paired rows. -/
theorem measurePreserving_swap_pairs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (e : Fin n → Bool) :
    MeasurePreserving
      (fun x : Fin n → Ω × Ω => fun i => if e i then Prod.swap (x i) else x i)
      (Measure.pi fun _ : Fin n => P.prod P) (Measure.pi fun _ : Fin n => P.prod P) := by
  let f (i : Fin n) (p : Ω × Ω) := if e i then Prod.swap p else p
  have hf (i : Fin n) : MeasurePreserving (f i) (P.prod P) (P.prod P) := by
    cases he : e i
    · simpa [f, he, id_def] using (MeasurePreserving.id (P.prod P))
    · simpa [f, he] using (Measure.measurePreserving_swap (μ := P) (ν := P))
  have hm : Measurable (fun x : Fin n → Ω × Ω => fun i => f i (x i)) :=
    measurable_pi_lambda _ fun i => (hf i).measurable.comp (measurable_pi_apply i)
  refine ⟨hm, Eq.symm (Measure.pi_eq (μ := fun _ : Fin n => P.prod P) ?_)⟩
  intro S hS
  have hpre : (fun x : Fin n → Ω × Ω => fun i => f i (x i)) ⁻¹' (univ.pi S) =
      univ.pi (fun i => f i ⁻¹' S i) := by
    ext x
    simp [Set.mem_pi]
  rw [Measure.map_apply hm (MeasurableSet.pi countable_univ fun i _ => hS i),
    hpre, Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact (hf i).measure_preimage (hS i).nullMeasurableSet

/-- Sum of mesh fourth-moment budgets. The proof uses total mesh
length, so it also includes a shortened final cell. -/
theorem measure_oscFailure_le_of_linear_cell_budgets
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} {grid : ℕ → ℝ} (hgrid : Monotone grid) {W : Set ℝ}
    (hcover : ∀ s ∈ W, ∃ i : Fin m, s ∈ Icc (grid i) (grid (i.val + 1)))
    {r : ℝ} (hstep : ∀ i : Fin m, i.val + 1 < m → r ≤ grid (i.val + 1) - grid i)
    (hwidth : ∀ i : Fin m, grid (i.val + 1) - grid i ≤ r)
    {F : Ω → ℝ → ℝ} {V : Fin m → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    (hprefix : ∀ i : Fin m, ∀ ω, ∀ x ∈ Icc (grid i) (grid (i.val + 1)),
      |F ω x - F ω (grid i)| ≤ V i ω)
    {C ζ : ℝ} (hC : 0 ≤ C)
    (hmoment : ∀ i : Fin m, let d := grid (i.val + 1) - grid i
      (∫⁻ ω, ENNReal.ofReal (V i ω ^ 4) ∂P) ≤ ENNReal.ofReal (C * (d ^ 2 + ζ ^ 2 * d)))
    {a : ℝ} (ha : 0 < a) :
    P (LEANFCLT3.oscFailure (fun ω (s : W) => F ω s) r a) ≤
      ENNReal.ofReal (C * (grid m - grid 0) / (a / 3) ^ 4 * (r + ζ ^ 2)) := by
  let d (i : Fin m) := grid (i.val + 1) - grid i
  have hd (i : Fin m) : 0 ≤ d i := sub_nonneg.mpr (hgrid (Nat.le_succ i.val))
  have htel : ∑ i : Fin m, d i = grid m - grid 0 := by
    unfold d
    rw [Fin.sum_univ_eq_sum_range (fun i => grid (i + 1) - grid i)]
    exact Finset.sum_range_sub grid m
  have h := LEANFCLT3.measure_oscFailure_le_of_prefix_fourth P hgrid hcover hstep
    hV hprefix (fun i => ENNReal.ofReal (C * (d i ^ 2 + ζ ^ 2 * d i))) hmoment ha
  refine h.trans ?_
  have ha' : 0 < (a / 3) ^ 4 := by positivity
  simp_rw [← ENNReal.ofReal_div_of_pos ha']
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
    div_nonneg (mul_nonneg hC (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hd i))))
      ha'.le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i : Fin m, (C * (r + ζ ^ 2) / (a / 3) ^ 4) * d i := by
      apply Finset.sum_le_sum
      intro i _
      rw [show C * (r + ζ ^ 2) / (a / 3) ^ 4 * d i =
        C * ((r + ζ ^ 2) * d i) / (a / 3) ^ 4 by ring]
      apply div_le_div_of_nonneg_right _ ha'.le
      apply mul_le_mul_of_nonneg_left _ hC
      have hi : d i ≤ r := hwidth i
      nlinarith [mul_le_mul_of_nonneg_right hi (hd i)]
    _ = _ := by rw [← Finset.mul_sum, htel]; ring

#print axioms measurePreserving_swap_pairs
#print axioms measure_oscFailure_le_of_linear_cell_budgets

/-- Sorting a fixed row turns every marked threshold into a prefix,
including tied visit times. The same ordering serves every threshold
and every assignment of signs to the observations. -/
theorem exists_sorted_prefix {n : ℕ} (T : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), ∃ cut : ℝ → Fin (n + 1),
      ∀ (Y : Fin n → ℝ) x,
        (∑ i : Fin n, if T i ≤ x then Y i else 0) =
          LEANFCLT3.prefixReadout cut (Y ∘ σ) x := by
  classical
  let σ := Tuple.sort T
  let A (x : ℝ) := Finset.univ.filter (fun i : Fin n => T (σ i) ≤ x)
  let cut (x : ℝ) : Fin (n + 1) := ⟨(A x).card, by
    have h := Finset.card_le_card (Finset.filter_subset (fun i : Fin n => T (σ i) ≤ x)
      Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact Nat.lt_succ_of_le (show (A x).card ≤ n from h)⟩
  refine ⟨σ, cut, fun Y x => ?_⟩
  have hsort : Monotone (T ∘ σ) := Tuple.monotone_sort T
  have hcut (i : Fin n) : T (σ i) ≤ x ↔ (i : ℕ) < (cut x : ℕ) := by
    change _ ↔ (i : ℕ) < (A x).card
    constructor
    · intro hi
      have hsub : Finset.Iic i ⊆ A x := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsort (Finset.mem_Iic.mp hj)).trans hi⟩
      have h := Finset.card_le_card hsub
      rwa [Fin.card_Iic] at h
    · intro hi
      by_contra hn
      have hsub : A x ⊆ Finset.Iio i := by
        intro j hj
        apply Finset.mem_Iio.mpr
        by_contra hij
        exact hn ((hsort (le_of_not_gt hij)).trans (Finset.mem_filter.mp hj).2)
      have h := Finset.card_le_card hsub
      rw [Fin.card_Iio] at h
      exact (not_lt_of_ge h) hi
  calc
    _ = ∑ i : Fin n, if T (σ i) ≤ x then Y (σ i) else 0 := (Equiv.sum_comp σ (fun i => if T i ≤ x then Y i else 0)).symm
    _ = _ := by simp only [LEANFCLT3.prefixReadout, Function.comp_apply, hcut]

private theorem integrable_bounded {X : Type*} [MeasurableSpace X] (M : Measure X) [IsFiniteMeasure M]
    {g : X → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ x, |g x| ≤ c) :
    Integrable g M :=
  ⟨hg.aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := c)
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hc x)⟩

/-- Integrated ghost-sample comparison for a countable prefix trace.
A common measurable fourth-power envelope on the pair of rows
bounds the expectation of the centered trace supremum. -/
theorem integral_centered_trace_fourth_le_ghost
    {Ω I : Type*} [MeasurableSpace Ω] [Countable I] [Nonempty I]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : I → Ω → ℝ) (hF : ∀ i, Measurable (F i))
    {B : ℝ} (hB : ∀ i x, |F i x| ≤ B)
    (G : Ω × Ω → ℝ) (hG : Measurable G)
    {D : ℝ} (hD : ∀ p, |G p| ≤ D)
    (hdom : ∀ i x y, (F i x - F i y) ^ 4 ≤ G (x, y)) :
    (∫ x, ⨆ i, (F i x - ∫ y, F i y ∂P) ^ 4 ∂P) ≤ ∫ p, G p ∂P.prod P := by
  have hIF (i : I) := integrable_bounded P (hF i) (hB i)
  have hIG := integrable_bounded (P.prod P) hG hD
  have hinner (x : Ω) : Integrable (fun y => G (x, y)) P :=
    integrable_bounded P (hG.comp measurable_prodMk_left) (fun y => hD (x, y))
  have hcenter (x : Ω) :
      (⨆ i, (F i x - ∫ y, F i y ∂P) ^ 4) ≤ ∫ y, G (x, y) ∂P :=
    ciSup_le fun i => centered_fourth_le_ghost P (hIF i) (hinner x) _ (hdom i x)
  have hupper (i : I) : |∫ y, F i y ∂P| ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := F i) (C := B)
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hB i y)
    simpa using h
  have habs (i : I) (x : Ω) : |F i x - ∫ y, F i y ∂P| ≤ B + B := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (hB i x) (hupper i))
  have hnonneg (x : Ω) : 0 ≤ ⨆ i, (F i x - ∫ y, F i y ∂P) ^ 4 := by
    inhabit I
    exact (by positivity : 0 ≤ (F default x - ∫ y, F default y ∂P) ^ 4).trans
      (le_ciSup ⟨∫ y, G (x, y) ∂P, by
        rintro _ ⟨i, rfl⟩
        exact centered_fourth_le_ghost P (hIF i) (hinner x) _ (hdom i x)⟩ default)
  have hIc : Integrable (fun x => ⨆ i, (F i x - ∫ y, F i y ∂P) ^ 4) P := by
    refine integrable_bounded P (Measurable.iSup fun i => ((hF i).sub measurable_const).pow_const 4)
      (c := (B + B) ^ 4) fun x => ?_
    rw [abs_of_nonneg (hnonneg x)]
    apply ciSup_le
    intro i
    have h := pow_le_pow_left₀ (abs_nonneg _) (habs i x) 4
    rwa [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul] at h
  rw [integral_prod G hIG]
  exact integral_mono hIc hIG.integral_prod_left hcenter

#print axioms exists_sorted_prefix
#print axioms integral_centered_trace_fourth_le_ghost

/-- Averaging over all sign masks preserves the expectation of a
paired-row statistic. This is the exchangeability step in sample
symmetrization, before any maximal inequality is applied. -/
theorem integral_pair_swap_average {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    {G : (Fin n → Ω × Ω) → ℝ} (hG : Integrable G (Measure.pi fun _ : Fin n => P.prod P)) :
    (∫ x, ((∑ e : Fin n → Bool,
          G (fun i => if e i then Prod.swap (x i) else x i)) /
        (Fintype.card (Fin n → Bool) : ℝ)) ∂(Measure.pi fun _ : Fin n => P.prod P)) =
      ∫ x, G x ∂(Measure.pi fun _ : Fin n => P.prod P) := by
  classical
  let M := Measure.pi fun _ : Fin n => P.prod P
  let S (e : Fin n → Bool) (x : Fin n → Ω × Ω) (i : Fin n) :=
    if e i then Prod.swap (x i) else x i
  have hS (e : Fin n → Bool) : MeasurePreserving (S e) M M :=
    measurePreserving_swap_pairs P e
  have hI (e : Fin n → Bool) : Integrable (fun x => G (S e x)) M :=
    ((hS e).integrable_comp hG.aestronglyMeasurable).2 hG
  have hev (e : Fin n → Bool) : (∫ x, G (S e x) ∂M) = ∫ x, G x ∂M := by
    have h := integral_map (hS e).measurable.aemeasurable
      (show AEStronglyMeasurable G (M.map (S e)) by
        rw [(hS e).map_eq]
        exact hG.aestronglyMeasurable)
    rwa [(hS e).map_eq, eq_comm] at h
  change (∫ x, (∑ e : Fin n → Bool, G (S e x)) / _ ∂M) = _
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_finset_sum _ fun e _ => hI e]
  simp only [hev, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : 0 < (Fintype.card (Fin n → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  change _ = ∫ x, G x ∂M
  field_simp

#print axioms integral_pair_swap_average

/-- From the finite sign bound to the centered fourth moment on the
actual fixed-size sample. The hypothesis is pointwise in the two rows:
all its randomness is carried by the finite sign mask. -/
theorem sample_centered_trace_fourth_le_of_sign_budget
    (μ : Measure (LEANMIX.Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    {I : Type*} [Nonempty I] [Countable I]
    (F : I → Sample n → ℝ) (hF : ∀ i, Measurable (F i))
    {B : ℝ} (hB : ∀ i x, |F i x| ≤ B)
    (G : Sample n × Sample n → ℝ) (hG : Measurable G)
    {D : ℝ} (hD : ∀ p, |G p| ≤ D)
    (hdom : ∀ i x y, (F i x - F i y) ^ 4 ≤ G (x, y))
    {Y : Observation → ℝ} (hY : Measurable Y) {K C : ℝ}
    (hK : ∀ o, |Y o| ≤ K) (hC : 0 ≤ C)
    (hsign : ∀ (x : Fin n → Observation × Observation),
      ((∑ e : Fin n → Bool,
        G (fun i => if e i then (x i).2 else (x i).1,
           fun i => if e i then (x i).1 else (x i).2)) /
        (Fintype.card (Fin n → Bool) : ℝ)) ≤
      C * ((∑ i, Y (x i).1 ^ 2) ^ 2 + (∑ i, Y (x i).2 ^ 2) ^ 2)) :
    (∫ s, ⨆ i, (F i s - ∫ u, F i u ∂sampleLaw μ id n) ^ 4 ∂sampleLaw μ id n) ≤
      2 * C * (n * (∫ o, Y o ^ 4 ∂observationLaw μ id) +
        (n * (∫ o, Y o ^ 2 ∂observationLaw μ id)) ^ 2) := by
  letI := sampleLaw_probability μ LEANMIX.validCDF_id n
  letI := observationLaw_probability μ LEANMIX.validCDF_id
  let P := sampleLaw μ id n
  let Q := observationLaw μ id
  let M := Measure.pi fun _ : Fin n => Q.prod Q
  let E := MeasurableEquiv.arrowProdEquivProdArrow Observation Observation (Fin n)
  have hE : MeasurePreserving E M (P.prod P) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => Q) (fun _ => Q)
  let A (x : Sample n) : ℝ := (∑ i, Y (x i) ^ 2) ^ 2
  have hA : Measurable A :=
    (Finset.measurable_sum _ fun i _ => (hY.comp (measurable_pi_apply i)).pow_const 2).pow_const 2
  have hAB (x : Sample n) : |A x| ≤ (n * K ^ 2) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => sq_nonneg _) _ 2
    calc
      _ ≤ ∑ _ : Fin n, K ^ 2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hK (x i)) 2
      _ = _ := by simp
  have hIfst : Integrable (fun p : Sample n × Sample n => A p.1) (P.prod P) :=
    integrable_bounded _ (hA.comp measurable_fst) (fun p => hAB p.1)
  have hIsnd : Integrable (fun p : Sample n × Sample n => A p.2) (P.prod P) :=
    integrable_bounded _ (hA.comp measurable_snd) (fun p => hAB p.2)
  let H (p : Sample n × Sample n) := C * (A p.1 + A p.2)
  have hIH : Integrable H (P.prod P) :=
    (hIfst.add hIsnd).const_mul C
  have hIG : Integrable G (P.prod P) := integrable_bounded _ hG hD
  have hIC : Integrable (G ∘ E) M :=
    (hE.integrable_comp hIG.aestronglyMeasurable).2 hIG
  have hBudget : (∫ p, G p ∂P.prod P) ≤ ∫ p, H p ∂P.prod P := by
    rw [← hE.integral_comp' G, ← hE.integral_comp' H]
    change (∫ x, (G ∘ E) x ∂M) ≤ _
    rw [← integral_pair_swap_average Q hIC]
    simp only [div_eq_mul_inv]
    apply integral_mono
    · apply Integrable.mul_const
      exact integrable_finset_sum _ fun e _ =>
        ((measurePreserving_swap_pairs Q e).integrable_comp hIC.aestronglyMeasurable).2 hIC
    · exact (hE.integrable_comp hIH.aestronglyMeasurable).2 hIH
    · intro x
      simpa [E, H, A, Function.comp_def, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow, apply_ite, div_eq_mul_inv] using hsign x
  refine (integral_centered_trace_fourth_le_ghost P F hF hB G hG hD hdom).trans
    (hBudget.trans ?_)
  have hsplit : (∫ p, H p ∂P.prod P) = 2 * C * ∫ x, A x ∂P := by
    unfold H
    rw [integral_const_mul, integral_add hIfst hIsnd,
      integral_fun_fst, integral_fun_snd]
    simp
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (sample_squared_energy_le μ n hY hK) (by positivity)

#print axioms sample_centered_trace_fourth_le_of_sign_budget

private def maskSign (e : Bool) : ℝ := if e then -1 else 1

private theorem sum_masks_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    (∑ e, f e) = (∑ e : Fin n → Bool, f (Fin.cons false e)) +
      (∑ e : Fin n → Bool, f (Fin.cons true e)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f, Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  exact add_comm _ _

private noncomputable def walk {n : ℕ} (a : Fin n → ℝ)
    (e : Fin n → Bool) (x : ℝ) (k : Fin (n+1)) : ℝ :=
  x + LEANFCLT3.prefixReadout id (fun i => maskSign (e i) * a i) k

private theorem walk_zero {n : ℕ} (a : Fin n → ℝ) (e : Fin n → Bool) (x : ℝ) :
    walk a e x 0 = x := by
  simp [walk, LEANFCLT3.prefixReadout]

private theorem walk_succ {n : ℕ} (a : Fin (n+1) → ℝ) (b : Bool) (e : Fin n → Bool)
    (x : ℝ) (k : Fin (n+1)) :
    walk a (Fin.cons b e) x k.succ =
      walk (Fin.tail a) e (x + maskSign b * a 0) k := by
  simp only [walk, LEANFCLT3.prefixReadout, id_eq]
  rw [Fin.sum_univ_succ]
  simp [Fin.tail, add_assoc]

private theorem walk_last {n : ℕ} (a : Fin n → ℝ) (e : Fin n → Bool) (x : ℝ) :
    walk a e x (Fin.last n) = x + ∑ i, maskSign (e i) * a i := by
  simp [walk, LEANFCLT3.prefixReadout]

private def opMask (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun e i := !(e i)
  invFun e i := !(e i)
  left_inv e := by ext i; exact Bool.not_not (e i)
  right_inv e := by ext i; exact Bool.not_not (e i)

open Classical in
/-- First crossing on a fixed row. The mirror condition holds for
thresholds in absolute value and for thresholds on any even power.
Keeping the threshold payoff as an indicator permits layer averaging
without losing the fourth-moment exponent. -/
private theorem sum_crossing_le_twice_terminal {n : ℕ} (a : Fin n → ℝ) (x : ℝ)
    (good : ℝ → Prop) (hgood : ∀ x, good x → ∀ z, good (x + z) ∨ good (x - z)) :
    (∑ e : Fin n → Bool, if ∃ k, good (walk a e x k) then (1 : ℝ) else 0) ≤
      2 * (∑ e : Fin n → Bool, if good (walk a e x (Fin.last n)) then (1 : ℝ) else 0) := by
  induction n generalizing x with
  | zero =>
    have hz : ∀ (k : Fin 1) (e : Fin 0 → Bool), walk a e x k = x := by
      intro k e
      rw [Subsingleton.elim k 0, walk_zero]
    simp only [hz, exists_const]
    split <;> simp
  | succ n ih =>
    by_cases hx : good x
    · have hpair (e : Fin (n + 1) → Bool) :
          (if good (walk a e x (Fin.last (n+1))) then (1 : ℝ) else 0) +
          (if good (walk a (opMask _ e) x (Fin.last (n+1))) then (1 : ℝ) else 0) ≥ 1 := by
        have hs (i : Fin (n + 1)) : maskSign (opMask _ e i) * a i =
            -(maskSign (e i) * a i) := by
          change maskSign (!(e i)) * a i = _
          cases e i <;> simp [maskSign]
        simp only [walk_last, hs, Finset.sum_neg_distrib, ← sub_eq_add_neg]
        rcases hgood x hx (∑ i, maskSign (e i) * a i) with h | h
        · rw [if_pos h]
          split <;> norm_num
        · rw [if_pos h]
          split <;> norm_num
      calc
        _ = ∑ _e : Fin (n + 1) → Bool, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro e _
          exact if_pos ⟨0, by simpa only [walk_zero] using hx⟩
        _ ≤ ∑ e : Fin (n + 1) → Bool,
            ((if good (walk a e x (Fin.last (n+1))) then (1 : ℝ) else 0) +
             (if good (walk a (opMask _ e) x (Fin.last (n+1))) then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun e _ => hpair e
        _ = _ := by
          rw [Finset.sum_add_distrib, Equiv.sum_comp (opMask (n + 1))
            (fun e => if good (walk a e x (Fin.last (n+1))) then (1 : ℝ) else 0)]
          ring
    · have hcross (b : Bool) (e : Fin n → Bool) :
          (∃ k, good (walk a (Fin.cons b e) x k)) ↔
            ∃ k, good (walk (Fin.tail a) e (x + maskSign b * a 0) k) := by
        constructor
        · rintro ⟨k, hk⟩
          refine Fin.cases ?_ (fun j hj => ⟨j, by simpa only [walk_succ] using hj⟩) k hk
          simp [walk_zero, hx]
        · rintro ⟨k, hk⟩
          exact ⟨k.succ, by simpa only [walk_succ] using hk⟩
      simp only [sum_masks_succ, hcross, ← Fin.succ_last, walk_succ]
      linarith [ih (Fin.tail a) (x + maskSign false * a 0),
        ih (Fin.tail a) (x + maskSign true * a 0)]

#print axioms sum_crossing_le_twice_terminal

open Classical in
/-- Layer averaging of a finite family of nonnegative values. -/
private theorem sum_le_of_tail_le {I : Type*} [Fintype I] (A B : I → ℝ)
    (hA : ∀ e, 0 ≤ A e) (hB : ∀ e, 0 ≤ B e)
    (htail : ∀ t > 0, (∑ e, if t < A e then (1 : ℝ) else 0) ≤
      2 * (∑ e, if t < B e then (1 : ℝ) else 0)) :
    (∑ e, A e) ≤ 2 * (∑ e, B e) := by
  let T (c t : ℝ) : ℝ≥0∞ := if t < c then 1 else 0
  have hm (c : ℝ) : Measurable (T c) :=
    measurable_const.ite measurableSet_Iio measurable_const
  have hint (c : ℝ) :
      (∫⁻ t in Ioi (0 : ℝ), T c t) = ENNReal.ofReal c := by
    have heq : T c = (Iio c).indicator (1 : ℝ → ℝ≥0∞) := by
      ext t
      simp [T, Set.indicator]
    rw [heq, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (Finset.sum_nonneg
    fun i _ => hB i))).mp
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hA i), ENNReal.ofReal_sum_of_nonneg
    (fun i _ => hB i)]
  simp_rw [← hint]
  rw [← lintegral_finset_sum _ (fun i _ => hm (A i)), ← lintegral_finset_sum _
    (fun i _ => hm (B i)), ← lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm (B i))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h := ENNReal.ofReal_le_ofReal (htail t ht)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> norm_num)] at h
  simpa only [T, apply_ite ENNReal.ofReal, ENNReal.ofReal_one,
    ENNReal.ofReal_zero, ENNReal.ofReal_ofNat] using h

private noncomputable def maxFourth {n : ℕ} (a : Fin n → ℝ) (e : Fin n → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => walk a e 0 k ^ 4)

private theorem walk_fourth_le_max {n : ℕ} (a : Fin n → ℝ) (e : Fin n → Bool)
    (k : Fin (n + 1)) : walk a e 0 k ^ 4 ≤ maxFourth a e :=
  Finset.le_sup' (fun j => walk a e 0 j ^ 4) (Finset.mem_univ k)

private theorem fourth_mirror (t x : ℝ) (hx : t < x ^ 4) (z : ℝ) :
    t < (x + z) ^ 4 ∨ t < (x - z) ^ 4 := by
  have ht := abs_add_le (x + z) (x - z)
  rw [show x + z + (x - z) = 2 * x by ring, abs_mul, abs_of_nonneg (by norm_num)] at ht
  have h (v : ℝ) (hv : |x| ≤ |v|) : t < v ^ 4 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg x) hv 4
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs, sq_abs] at hpow
    exact hx.trans_le (by simpa only [← pow_mul] using hpow)
  by_cases h₁ : |x| ≤ |x + z|
  · exact Or.inl (h _ h₁)
  · exact Or.inr (h _ (by linarith))

private theorem sum_maxFourth_le {n : ℕ} (a : Fin n → ℝ) :
    (∑ e, maxFourth a e) ≤ 2 * (∑ e, walk a e 0 (Fin.last n) ^ 4) := by
  apply sum_le_of_tail_le _ _
    (fun e => (show 0 ≤ walk a e 0 0 ^ 4 by positivity).trans (walk_fourth_le_max a e 0))
    (fun _ => by positivity)
  intro t _
  simpa only [maxFourth, Finset.lt_sup'_iff, Finset.mem_univ, true_and] using
    sum_crossing_le_twice_terminal a 0 (fun x => t < x ^ 4) (fourth_mirror t)

#print axioms sum_maxFourth_le

private theorem sum_terminal_fourth {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :
    (∑ e : Fin n → Bool, walk a e x (Fin.last n) ^ 4) =
      (2 : ℝ) ^ n * (x ^ 4 + 6 * x ^ 2 * (∑ i, a i ^ 2) +
        3 * (∑ i, a i ^ 2) ^ 2 - 2 * (∑ i, a i ^ 4)) := by
  induction n generalizing x with
  | zero => simp [walk_last, walk_zero]
  | succ n ih =>
    rw [sum_masks_succ]
    simp only [← Fin.succ_last, walk_succ, ih, Fin.sum_univ_succ,
      Fin.tail, pow_succ (2 : ℝ) n, maskSign, Bool.false_eq_true, if_false,
      if_true, one_mul, neg_mul, add_neg_cancel_comm]
    ring

private theorem sum_maxFourth_le_energy {n : ℕ} (a : Fin n → ℝ) :
    (∑ e, maxFourth a e) ≤ (Fintype.card (Fin n → Bool) : ℝ) * (6 * (∑ i, a i ^ 2) ^ 2) := by
  refine (sum_maxFourth_le a).trans ?_
  rw [sum_terminal_fourth]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hnonneg : 0 ≤ ∑ i, a i ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
  have h := mul_nonneg (show 0 ≤ (2 : ℝ) ^ n by positivity) hnonneg
  nlinarith

private theorem fourth_sub_le (u v : ℝ) : (u - v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
  have h₁ : (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u + v)]
  have h₂ := pow_le_pow_left₀ (sq_nonneg (u - v)) h₁ 2
  nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]

/-- Finite sign budget for every threshold of a fixed marked row.
The envelope is the maximum of the sorted signed prefixes, and its
average is bounded by the square of the original unsigned energy. -/
private theorem exists_signed_mark_envelope {n : ℕ} (T Y : Fin n → ℝ) :
    ∃ V : (Fin n → Bool) → ℝ,
      (∀ e t, (∑ i, if T i ≤ t then maskSign (e i) * Y i else 0) ^ 4 ≤ V e) ∧
      (∑ e, V e) ≤ (Fintype.card (Fin n → Bool) : ℝ) * (6 * (∑ i, Y i ^ 2) ^ 2) := by
  obtain ⟨σ, cut, hcut⟩ := exists_sorted_prefix T
  let τ : Equiv.Perm (Fin n → Bool) :=
    ⟨fun e => e ∘ σ, fun e => e ∘ σ.symm, fun e => by ext i; simp, fun e => by ext i; simp⟩
  refine ⟨fun e => maxFourth (Y ∘ σ) (τ e), ?_, ?_⟩
  · intro e t
    rw [hcut]
    simpa only [walk, zero_add] using walk_fourth_le_max (Y ∘ σ) (τ e) (cut t)
  · rw [Equiv.sum_comp τ (maxFourth (Y ∘ σ))]
    simpa only [Function.comp_apply, Equiv.sum_comp σ (fun i => Y i ^ 2)] using
      sum_maxFourth_le_energy (Y ∘ σ)

#print axioms exists_signed_mark_envelope

open Classical in
/-- Centered marked-prefix fourth moment on the actual iid sample law.
The countable trace may include arbitrary thresholds. The mark must
already be set to zero outside the cell under consideration. -/
theorem sample_centered_marked_trace_fourth (μ : Measure (LEANMIX.Schedule 1))
    [IsProbabilityMeasure μ] (n : ℕ) {I : Type*} [Nonempty I] [Countable I]
    (q : I → ℝ) {T Y : Observation → ℝ} (hT : Measurable T) (hY : Measurable Y)
    {K : ℝ} (hK₀ : 0 ≤ K) (hK : ∀ o, |Y o| ≤ K) :
    let F (i : I) (s : Sample n) := ∑ j, if T (s j) ≤ q i then Y (s j) else 0
    (∫ s, ⨆ i, (F i s - ∫ u, F i u ∂sampleLaw μ id n) ^ 4 ∂sampleLaw μ id n) ≤
      96 * (n * (∫ o, Y o ^ 4 ∂observationLaw μ id) +
        (n * (∫ o, Y o ^ 2 ∂observationLaw μ id)) ^ 2) := by
  dsimp only
  let F (i : I) (s : Sample n) := ∑ j, if T (s j) ≤ q i then Y (s j) else 0
  have hF (i : I) : Measurable (F i) :=
    Finset.measurable_sum _ fun j _ =>
      (hY.comp (measurable_pi_apply j)).ite
        ((hT.comp (measurable_pi_apply j)) measurableSet_Iic) measurable_const
  have hBF (i : I) (s : Sample n) : |F i s| ≤ n * K := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin n, K := by
        apply Finset.sum_le_sum
        intro j _
        split
        · exact hK _
        · simpa only [abs_zero] using hK₀
      _ = _ := by simp
  let G (p : Sample n × Sample n) := ⨆ i, (F i p.1 - F i p.2) ^ 4
  have hG : Measurable G := Measurable.iSup fun i =>
    (((hF i).comp measurable_fst).sub ((hF i).comp measurable_snd)).pow_const 4
  have hb (p : Sample n × Sample n) (i : I) : (F i p.1 - F i p.2) ^ 4 ≤ (n * K + n * K) ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg (F i p.1 - F i p.2))
      ((by simpa using abs_sub_le (F i p.1) (0 : ℝ) (F i p.2) :
        |F i p.1 - F i p.2| ≤ |F i p.1| + |F i p.2|).trans
        (add_le_add (hBF i p.1) (hBF i p.2))) 4
    rwa [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul] at h
  have hdom (i : I) (x y : Sample n) : (F i x - F i y) ^ 4 ≤ G (x,y) :=
    le_ciSup ⟨_, by rintro _ ⟨j,rfl⟩; exact hb (x,y) j⟩ i
  have hBG (p : Sample n × Sample n) : |G p| ≤ (n * K + n * K) ^ 4 := by
    inhabit I
    rw [abs_of_nonneg ((show 0 ≤ (F default p.1 - F default p.2) ^ 4 by positivity).trans
      (hdom default p.1 p.2))]
    exact ciSup_le (hb p)
  change (∫ s, ⨆ i, (F i s - ∫ u, F i u ∂sampleLaw μ id n) ^ 4 ∂sampleLaw μ id n) ≤ _
  rw [show (96 : ℝ) = 2 * 48 by norm_num]
  refine sample_centered_trace_fourth_le_of_sign_budget μ n F hF hBF G hG hBG hdom hY hK
    (C := 48) (by norm_num) ?_
  intro x
  obtain ⟨A, hA, hsumA⟩ := exists_signed_mark_envelope (fun j => T (x j).1) (fun j => Y (x j).1)
  obtain ⟨B, hB, hsumB⟩ := exists_signed_mark_envelope (fun j => T (x j).2) (fun j => Y (x j).2)
  let c := (Fintype.card (Fin n → Bool) : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ e : Fin n → Bool, 8 * (A e + B e) := by
      apply Finset.sum_le_sum
      intro e _
      apply ciSup_le
      intro i
      have heq :
          F i (fun j => if e j then (x j).2 else (x j).1) -
            F i (fun j => if e j then (x j).1 else (x j).2) =
          (∑ j, if T (x j).1 ≤ q i then maskSign (e j) * Y (x j).1 else 0) -
            (∑ j, if T (x j).2 ≤ q i then maskSign (e j) * Y (x j).2 else 0) := by
        simp only [F, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        cases he : e j
        · simp [he, maskSign]
        · by_cases h₁ : T (x j).1 ≤ q i <;> by_cases h₂ : T (x j).2 ≤ q i <;>
            simp [he, maskSign, h₁, h₂, sub_eq_add_neg, add_comm]
      rw [heq]
      exact (fourth_sub_le _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add (hA e (q i)) (hB e (q i))) (by norm_num))
    _ = 8 * ((∑ e, A e) + (∑ e, B e)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by linarith

#print axioms sample_centered_marked_trace_fourth

open Classical in
/-- A real threshold is approached from the right by rational
thresholds. Every fixed row eventually has identical readout along
this sequence, and dominated convergence handles its deterministic mean. -/
theorem sample_centered_marked_prefix_fourth (μ : Measure (LEANMIX.Schedule 1))
    [IsProbabilityMeasure μ] (n : ℕ) {T Y : Observation → ℝ}
    (hT : Measurable T) (hY : Measurable Y)
    {K : ℝ} (hK₀ : 0 ≤ K) (hK : ∀ o, |Y o| ≤ K) :
    let F (t : ℝ) (s : Sample n) := ∑ j, if T (s j) ≤ t then Y (s j) else 0
    ∃ V : Sample n → ℝ, Measurable V ∧
      (∀ s t, |F t s - ∫ u, F t u ∂sampleLaw μ id n| ≤ V s) ∧
      (∫⁻ s, ENNReal.ofReal (V s ^ 4) ∂sampleLaw μ id n) ≤
        ENNReal.ofReal (96 * (n * (∫ o, Y o ^ 4 ∂observationLaw μ id) +
          (n * (∫ o, Y o ^ 2 ∂observationLaw μ id)) ^ 2)) := by
  dsimp only
  letI := sampleLaw_probability μ LEANMIX.validCDF_id n
  let P := sampleLaw μ id n
  let F (t : ℝ) (s : Sample n) := ∑ j, if T (s j) ≤ t then Y (s j) else 0
  have hF (t : ℝ) : Measurable (F t) :=
    Finset.measurable_sum _ fun j _ =>
      (hY.comp (measurable_pi_apply j)).ite
        ((hT.comp (measurable_pi_apply j)) measurableSet_Iic) measurable_const
  have hBF (t : ℝ) (s : Sample n) : |F t s| ≤ n * K := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin n, K := by
        apply Finset.sum_le_sum
        intro j _
        split
        · exact hK _
        · simpa only [abs_zero] using hK₀
      _ = _ := by simp
  let M (t : ℝ) := ∫ u, F t u ∂P
  let G (s : Sample n) := ⨆ q : ℚ, (F q s - M q) ^ 4
  have hG : Measurable G := Measurable.iSup fun q : ℚ => ((hF q).sub measurable_const).pow_const 4
  have hM (t : ℝ) : |M t| ≤ n * K := by
    simpa [M, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := P) (f := F t)
      (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hBF t s)
  have hB (t : ℝ) (s : Sample n) : (F t s - M t) ^ 4 ≤ (n * K + n * K) ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg (F t s - M t))
      ((by simpa using abs_sub_le (F t s) (0 : ℝ) (M t) :
        |F t s - M t| ≤ |F t s| + |M t|).trans (add_le_add (hBF t s) (hM t))) 4
    rwa [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul] at h
  have hrat (s : Sample n) (q : ℚ) : (F q s - M q) ^ 4 ≤ G s :=
    le_ciSup ⟨_, by rintro _ ⟨j, rfl⟩; exact hB j s⟩ q
  have hG₀ (s : Sample n) : 0 ≤ G s :=
    (show 0 ≤ (F 0 s - M 0) ^ 4 by positivity).trans (by simpa using hrat s 0)
  have hG' (s : Sample n) : |G s| ≤ (n * K + n * K) ^ 4 := by
    rw [abs_of_nonneg (hG₀ s)]
    exact ciSup_le fun q => hB q s
  let V (s : Sample n) := Real.sqrt (Real.sqrt (G s))
  have hV (s : Sample n) : V s ^ 4 = G s := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (hG₀ s)]
  refine ⟨V, Real.continuous_sqrt.measurable.comp (Real.continuous_sqrt.measurable.comp hG),
    ?_, ?_⟩
  · intro s t
    have he (m : ℕ) : ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((m : ℝ) + 1) :=
      exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
    choose q hq using he
    have hqLim : Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun m => (hq m).1.le) (fun m => (hq m).2.le)
    have htF (u : Sample n) : Tendsto (fun m => F (q m) u) atTop (𝓝 (F t u)) := by
      have hui (j : Fin n) : ∀ᶠ m in atTop, (T (u j) ≤ (q m : ℝ)) = (T (u j) ≤ t) := by
        by_cases h : T (u j) ≤ t
        · exact Eventually.of_forall fun m => by simp [h, h.trans (hq m).1.le]
        · filter_upwards [hqLim.eventually_lt_const (lt_of_not_ge h)] with m hm
          simp [h, not_le_of_gt hm]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_all.mpr hui] with m hm
      exact (Finset.sum_congr rfl fun j _ => if_congr (iff_of_eq (hm j)) rfl rfl).symm
    have htM : Tendsto (fun m => M (q m)) atTop (𝓝 (M t)) :=
      tendsto_integral_of_dominated_convergence (μ := P) (fun _ => n * K)
        (fun m => (hF (q m)).aestronglyMeasurable) (integrable_const _)
        (fun m => Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hBF (q m) u)
        (Eventually.of_forall htF)
    have h := le_of_tendsto (((htF s).sub htM).pow 4) (Eventually.of_forall fun m => hrat s (q m))
    apply le_of_not_gt
    intro hlarge
    have hp := pow_lt_pow_left₀ hlarge (Real.sqrt_nonneg _) (by decide : 4 ≠ 0)
    rw [hV, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs] at hp
    exact (not_le_of_gt hp) (by simpa only [← pow_mul] using h)
  · simp_rw [hV]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bounded P hG hG')
      (Eventually.of_forall hG₀)]
    exact ENNReal.ofReal_le_ofReal
      (sample_centered_marked_trace_fourth μ n (fun q : ℚ => (q : ℝ)) hT hY hK₀ hK)

#print axioms sample_centered_marked_prefix_fourth

private theorem markedInterval_clip {v Y a b t : ℝ} (ht : t ≤ b) :
    LEANFCLT3.markedInterval v Y a t =
      if v ≤ t then LEANFCLT3.markedInterval v Y a b else 0 := by
  by_cases h : v ≤ t
  · simp [LEANFCLT3.markedInterval, h, mem_Ioc, h.trans ht]
  · simp [LEANFCLT3.markedInterval, h, mem_Ioc]

open Classical in
/-- The fixed-sample retained-score increment in a cutoff cell has a
measurable centered prefix envelope with the required second/fourth
moment budget. The coordinate used for each mark is chosen measurably
from its two visits before applying the iid bound. -/
theorem retained_cell_prefix_fourth (μ : Measure (LEANMIX.Schedule 1))
    [IsProbabilityMeasure μ] (n : ℕ)
    {y c r w a b : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hw : |w - y| ≤ c / 2)
    (h0 : c ≤ y) (h1 : c ≤ 1 - y) (hb : b < y + c) :
    let Y (o : Observation) := retained y c r w a b (visitPair o.1) o.2
    let F (t : ℝ) (s : Sample n) :=
      ∑ j, retained y c r w a t (visitPair (s j).1) (s j).2
    ∃ V : Sample n → ℝ, Measurable V ∧
      (∀ s t, t ≤ b → |F t s - ∫ u, F t u ∂sampleLaw μ id n| ≤ V s) ∧
      (∫⁻ s, ENNReal.ofReal (V s ^ 4) ∂sampleLaw μ id n) ≤
        ENNReal.ofReal (96 * (((n : ℝ) * (∫ o, Y o ^ 2 ∂observationLaw μ id)) ^ 2 +
          (2 * r / c) ^ 2 * ((n : ℝ) * ∫ o, Y o ^ 2 ∂observationLaw μ id))) := by
  dsimp only
  let p (o : Observation) := visitPair o.1
  let T (o : Observation) := if o.2 = 0 ∨ (o.2 = 1 ∧ y + c ≤ (p o).2)
    then (p o).1 else (p o).2
  let Y (o : Observation) := retained y c r w a b (p o) o.2
  have hp : Measurable p := visitPair_embedding.measurable.comp measurable_fst
  have hT : Measurable T := hp.fst.ite
    ((measurableSet_eq_fun measurable_snd measurable_const).union
      ((measurableSet_eq_fun measurable_snd measurable_const).inter
        (measurableSet_le measurable_const hp.snd))) hp.snd
  have hY : Measurable Y := (measurable_retained ..).comp (hp.prodMk measurable_snd)
  have hK : ∀ o, |Y o| ≤ 2 * r / c := fun o => retained_bound hr hc hw h0 h1 (p o) o.2
  obtain ⟨V, hV, hv, hm⟩ :=
    sample_centered_marked_prefix_fourth μ n hT hY (by positivity) hK
  have hcell (o : Observation) (t : ℝ) (ht : t ≤ b) :
      retained y c r w a t (p o) o.2 = if T o ≤ t then Y o else 0 := by
    by_cases hi₀ : o.2 = 0
    · simpa [retained, T, Y, hi₀, LEANFCLT3.markedInterval] using
        (markedInterval_clip (v := (p o).1) (Y := r / w) (a := a) ht)
    · by_cases hi₁ : o.2 = 1
      · by_cases hu : y + c ≤ (p o).2
        · have hlt : b < (p o).2 := hb.trans_le hu
          have h₁ : (p o).2 ∉ Ioc a t := fun h => not_le_of_gt (ht.trans_lt hlt) h.2
          have h₂ : (p o).2 ∉ Ioc a b := fun h => not_le_of_gt hlt h.2
          simpa [retained, T, Y, hi₀, hi₁, hu, h₁, h₂, not_le_of_gt hlt, not_le_of_gt (ht.trans_lt hlt), LEANFCLT3.markedInterval] using
            (markedInterval_clip (v := (p o).1) (Y := r / (w - (p o).2)) (a := a) ht)
        · by_cases hl : (p o).1 ≤ y - c
          · simpa [retained, T, Y, hi₀, hi₁, hu, hl, LEANFCLT3.markedInterval] using
              (markedInterval_clip (v := (p o).2) (Y := r / (w - (p o).1)) (a := a) ht)
          · simp [retained, T, Y, hi₀, hi₁, hu, hl]
      · simpa [retained, T, Y, hi₀, hi₁, LEANFCLT3.markedInterval] using
          (markedInterval_clip (v := (p o).2) (Y := r / (w - 1)) (a := a) ht)
  refine ⟨V, hV, ?_, hm.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · intro s t ht
    change |(∑ j, retained y c r w a t (p (s j)) (s j).2) -
      ∫ u : Sample n, ∑ j, retained y c r w a t (p (u j)) (u j).2 ∂sampleLaw μ id n| ≤ _
    simpa only [hcell _ _ ht] using hv s t
  · have h := observation_fourth_le μ (a := a) (b := b) hr hc hw h0 h1
    change (∫ o, Y o ^ 4 ∂observationLaw μ id) ≤
      (2 * r / c) ^ 2 * ∫ o, Y o ^ 2 ∂observationLaw μ id at h
    nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

#print axioms retained_cell_prefix_fourth

open Classical in
/-- Finite-sample centered oscillation on a mesh of the retained
oracle. A linear single-observation second-moment budget gives the
mesh-rate bound after averaging, Markov and summing cell lengths. -/
theorem retained_centered_mesh
    (μ : Measure (LEANMIX.Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    {y c r w R : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hw : |w - y| ≤ c / 2)
    (h0 : c ≤ y) (h1 : c ≤ 1 - y) (hR : r * R < c)
    {m : ℕ} {grid : ℕ → ℝ} (hgrid : Monotone grid)
    (hleft : -R ≤ grid 0) (hright : grid m ≤ R)
    (hcover : ∀ s ∈ Icc (-R) R, ∃ i : Fin m, s ∈ Icc (grid i) (grid (i.val + 1)))
    {δ : ℝ} (hstep : ∀ i : Fin m, i.val + 1 < m → δ ≤ grid (i.val + 1) - grid i)
    (hwidth : ∀ i : Fin m, grid (i.val + 1) - grid i ≤ δ)
    {L : ℝ} (hL : 0 ≤ L)
    (hsecond : ∀ i : Fin m,
      (n : ℝ) * (∫ o : Observation, retained y c r w (y + r * grid i)
        (y + r * grid (i.val + 1)) (visitPair o.1) o.2 ^ 2 ∂observationLaw μ id) ≤
        L * (grid (i.val + 1) - grid i))
    {a : ℝ} (ha : 0 < a) :
    let P := sampleLaw μ id n
    let F (s : Sample n) (t : ℝ) := oracle y c r w R s t - ∫ u, oracle y c r w R u t ∂P
    P (LEANFCLT3.oscFailure (fun s (t : Icc (-R) R) => F s t) δ a) ≤
      ENNReal.ofReal (96 * (L ^ 2 + L) * (grid m - grid 0) / (a / 3) ^ 4 *
        (δ + (2 * r / c) ^ 2)) := by
  dsimp only
  letI := sampleLaw_probability μ LEANMIX.validCDF_id n
  let P := sampleLaw μ id n
  let F (s : Sample n) (t : ℝ) := oracle y c r w R s t - ∫ u, oracle y c r w R u t ∂P
  let ζ := 2 * r / c
  let d (i : Fin m) := grid (i.val + 1) - grid i
  have hbig (t : ℝ) (ht : t ≤ R) : y + r * t < y + c := by
    linarith [mul_le_mul_of_nonneg_left ht hr]
  let b (i : Fin m) := y + r * grid (i.val + 1)
  let l (i : Fin m) := y + r * grid i
  let S (i : Fin m) := (n : ℝ) * ∫ o : Observation,
    retained y c r w (l i) (b i) (visitPair o.1) o.2 ^ 2 ∂observationLaw μ id
  let H (i : Fin m) (t : ℝ) (s : Sample n) :=
    ∑ j, retained y c r w (l i) t (visitPair (s j).1) (s j).2
  have henv (i : Fin m) : ∃ V : Sample n → ℝ, Measurable V ∧
      (∀ s t, t ≤ b i → |H i t s - ∫ u, H i t u ∂P| ≤ V s) ∧
      (∫⁻ s, ENNReal.ofReal (V s ^ 4) ∂P) ≤ ENNReal.ofReal (96 * (S i ^ 2 + ζ ^ 2 * S i)) :=
    retained_cell_prefix_fourth μ n hr hc hw h0 h1
      (hbig _ ((hgrid (Nat.succ_le_of_lt i.isLt)).trans hright))
  choose V hV hpref hm using henv
  have hInt (t : ℝ) : Integrable (fun s : Sample n => oracle y c r w R s t) P := by
    apply integrable_bounded P (measurable_oracle ..) (c := n * ζ)
    intro s
    unfold oracle
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, ζ := Finset.sum_le_sum fun i _ => retained_bound hr hc hw h0 h1 _ _
      _ = _ := by simp
  have hprefix (i : Fin m) (s : Sample n) (t : ℝ) (ht : t ∈ Icc (grid i) (grid (i.val + 1))) :
      |F s t - F s (grid i)| ≤ V i s := by
    have hl : -R ≤ grid i := hleft.trans (hgrid (Nat.zero_le _))
    have hu := hbig t (ht.2.trans ((hgrid (Nat.succ_le_of_lt i.isLt)).trans hright))
    have heq (u : Sample n) : oracle y c r w R u t - oracle y c r w R u (grid i) =
        H i (y + r * t) u :=
      oracle_increment u hr (by linarith) hl ht.1 hu
    have hle : y + r * t ≤ b i := add_le_add_left (mul_le_mul_of_nonneg_left ht.2 hr) _
    have hi := hpref i s (y + r * t) hle
    have hre : F s t - F s (grid i) = H i (y + r * t) s - ∫ u, H i (y + r * t) u ∂P := by
      unfold F
      simp_rw [← heq]
      rw [integral_sub (hInt _) (hInt _)]
      ring
    rwa [hre]
  have hmom (i : Fin m) :
      (∫⁻ s, ENNReal.ofReal (V i s ^ 4) ∂P) ≤
        ENNReal.ofReal ((96 * (L ^ 2 + L)) * (d i ^ 2 + ζ ^ 2 * d i)) := by
    apply (hm i).trans
    apply ENNReal.ofReal_le_ofReal
    have hs₀ : 0 ≤ S i := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    have hd₀ : 0 ≤ d i := sub_nonneg.mpr (hgrid (Nat.le_succ _))
    have hs : S i ≤ L * d i := hsecond i
    have hs' := pow_le_pow_left₀ hs₀ hs 2
    have hz := mul_le_mul_of_nonneg_left hs (sq_nonneg ζ)
    have h₁ := mul_nonneg hL (sq_nonneg (d i))
    have h₂ := mul_nonneg (sq_nonneg L) (mul_nonneg (sq_nonneg ζ) hd₀)
    nlinarith only [hs', hz, h₁, h₂]
  exact measure_oscFailure_le_of_linear_cell_budgets P hgrid hcover hstep hwidth hV
    hprefix (C := 96 * (L ^ 2 + L)) (by positivity) hmom ha

#print axioms retained_centered_mesh

private theorem mesh_cover {g : ℕ → ℝ} (k : ℕ)
    {x : ℝ} (h₀ : g 0 ≤ x) (h₁ : x ≤ g (k + 1)) :
    ∃ i : Fin (k + 1), x ∈ Icc (g i) (g (i.val + 1)) := by
  induction k with
  | zero => exact ⟨0, h₀, h₁⟩
  | succ k ih =>
    by_cases h : x ≤ g (k + 1)
    · obtain ⟨i, hi⟩ := ih h
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last (k + 1), (lt_of_not_ge h).le, h₁⟩

/-- A mesh with full-width cells followed by one possibly shortened
cell. The construction includes the endpoints and each width is positive. -/
theorem exists_window_mesh {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ (m : ℕ) (grid : ℕ → ℝ), Monotone grid ∧ grid 0 = -R ∧ grid m = R ∧
      (∀ s ∈ Icc (-R) R, ∃ i : Fin m, s ∈ Icc (grid i) (grid (i.val + 1))) ∧
      (∀ i : Fin m, i.val + 1 < m → δ ≤ grid (i.val + 1) - grid i) ∧
      ∀ i : Fin m, 0 < grid (i.val + 1) - grid i ∧ grid (i.val + 1) - grid i ≤ δ := by
  let m := ⌈2 * R / δ⌉₊
  let grid (i : ℕ) := min R (-R + (i : ℝ) * δ)
  have hmono : Monotone grid := fun i j hij => min_le_min_left _
    (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hδ.le) _)
  have h₀ : grid 0 = -R := by simp [grid, min_eq_right (show -R ≤ R by linarith)]
  have hm : grid m = R := by
    have h := (div_le_iff₀ hδ).mp (Nat.le_ceil (2 * R / δ))
    exact min_eq_left (by change 2 * R ≤ (m : ℝ) * δ at h; linarith)
  have hpos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hlt (i : ℕ) (hi : i < m) : -R + (i : ℝ) * δ < R := by
    have h := (lt_div_iff₀ hδ).mp (Nat.lt_ceil.mp hi)
    linarith
  refine ⟨m, grid, hmono, h₀, hm, ?_, ?_, ?_⟩
  · intro s hs
    rw [← h₀, ← hm] at hs
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk] at hs ⊢
    exact mesh_cover k hs.1 hs.2
  · intro i hi
    have hi' : (i : ℕ) < m := i.isLt
    simp only [grid, min_eq_right (hlt _ hi').le, min_eq_right (hlt _ hi).le, Nat.cast_add,
      Nat.cast_one]
    linarith
  · intro i
    have hi := hlt _ i.isLt
    have heq : grid i = -R + (i : ℝ) * δ := min_eq_right hi.le
    constructor
    · rw [sub_pos, heq]
      apply lt_min hi
      push_cast
      linarith
    · rw [sub_le_iff_le_add, heq]
      apply (min_le_right _ _).trans
      push_cast
      linarith

#print axioms exists_window_mesh

open LEANINT2 LEANINT3 LEANI1

/-- Centered mesh rate on the padded common space of LEANINT4.
The cellwise second-moment limits suffice, since each fixed mesh
uses only finitely many intervals. -/
theorem retained_row_centered_mesh
    (d : Observation) (μ : Measure (LEANMIX.Schedule 1)) [IsProbabilityMeasure μ]
    {y α z σ₂ : ℝ} (hy : 0 < y) (hy' : y < 1) (hα : 0 < α) {R : ℕ} (hR : 0 < R)
    (hsecond : ∀ s t : ℝ, -(R : ℝ) ≤ s → s ≤ t → t ≤ R →
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, cell y α z s t n o ^ 2 ∂observationLaw μ id)
        atTop (𝓝 (σ₂ * (t - s)))) :
    let M (n : ℕ) (t : ℝ) := ∫ u : Sample n, oracle y (cutoff α n) (scale n)
      (LEANINT.testLevel y z n) R u t ∂sampleLaw μ id n
    ∀ a > 0, ∃ C ≥ (0 : ℝ), ∀ δ > 0, ∀ᶠ n in atTop,
      (rowProbability d μ inferInstance n : Measure Outcomes)
        (LEANFCLT3.oscFailure
          (fun ω (s : LEANG4.Window (R : ℝ)) => retainedOracle y α z R n ω s - M n s) δ a) ≤
        ENNReal.ofReal (C * (δ + (Real.log n ^ (-α)) ^ 2)) := by
  intro M a ha
  let L := |σ₂| + 1
  let C := 96 * (L ^ 2 + L) * (2 * (R : ℝ)) / (a / 3) ^ 4
  have hL : 0 ≤ L := by positivity
  have hC : 0 ≤ C := by positivity
  refine ⟨4 * C, by positivity, fun δ hδ => ?_⟩
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  obtain ⟨m, grid, hgrid, hleft, hright, hcover, hstep, hwidth⟩ :=
    exists_window_mesh hR' hδ
  have hsec (i : Fin m) : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (∫ o, cell y α z (grid i) (grid (i.val + 1)) n o ^ 2 ∂observationLaw μ id)
        ≤ L * (grid (i.val + 1) - grid i) := by
    have h₁ : -(R : ℝ) ≤ grid i := hleft.ge.trans (hgrid (Nat.zero_le _))
    have h₂ : grid (i.val + 1) ≤ R := (hgrid (Nat.succ_le_of_lt i.isLt)).trans hright.le
    apply (hsecond _ _ h₁ (hgrid (Nat.le_succ _)) h₂).eventually_le_const
    apply mul_lt_mul_of_pos_right _ (hwidth i).1
    dsimp [L]
    linarith [le_abs_self σ₂]
  filter_upwards [eventually_cutoff_geometry (z := z) (R := (R : ℝ)) hy hy' hα,
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually_gt_atTop 1,
    eventually_all.mpr hsec] with n ⟨hc, h0, h1, hw, hRcut⟩ hn hsec'
  have hl : 0 < Real.log n := Real.log_pos hn
  have hr : 0 < scale n := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (by positivity) hl) _)
  have hg : scale n * (R : ℝ) < cutoff α n := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at hRcut
    linarith
  let P := sampleLaw μ id n
  let F (s : Sample n) (t : LEANG4.Window (R : ℝ)) := oracle y (cutoff α n) (scale n)
    (LEANINT.testLevel y z n) R s t - M n t
  have hh := retained_centered_mesh μ n hr.le hc hw h0 h1 hg hgrid hleft.ge hright.le
    hcover hstep (fun i => (hwidth i).2) hL hsec' ha
  have hmap := Measure.le_map_apply (measurable_prefix n).aemeasurable
    (μ := (rowProbability d μ inferInstance n : Measure Outcomes)) (LEANFCLT3.oscFailure F δ a)
  rw [rowProbability_prefix] at hmap
  change _ ≤ ENNReal.ofReal (4 * C * (δ + (Real.log n ^ (-α)) ^ 2))
  refine hmap.trans (hh.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [hleft, hright, show (R : ℝ) - -(R : ℝ) = 2 * (R : ℝ) by ring]
  have hz : 2 * scale n / cutoff α n = 2 * (Real.log n ^ (-α)) := by
    rw [cutoff, Real.rpow_neg hl.le]
    field_simp [hr.ne', (Real.rpow_pos_of_pos hl α).ne']
    ring
  rw [hz]
  change C * (δ + (2 * (Real.log n ^ (-α))) ^ 2) ≤ _
  nlinarith only [mul_nonneg hC hδ.le]

#print axioms retained_row_centered_mesh

/-- LEANINT4's uncentered mesh premise follows from the centered rate
and an eventual Lipschitz bound on the deterministic oracle mean. -/
theorem retained_row_mesh_of_mean_lipschitz
    (d : Observation) (μ : Measure (LEANMIX.Schedule 1)) [IsProbabilityMeasure μ]
    {y α z σ₂ : ℝ} (hy : 0 < y) (hy' : y < 1) (hα : 0 < α) {R : ℕ} (hR : 0 < R)
    (hsecond : ∀ s t : ℝ, -(R : ℝ) ≤ s → s ≤ t → t ≤ R →
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, cell y α z s t n o ^ 2 ∂observationLaw μ id)
        atTop (𝓝 (σ₂ * (t - s))))
    {D : ℝ} (hD : 0 ≤ D)
    (hmean : let M (n : ℕ) (t : ℝ) := (∫ u : Sample n, oracle y (cutoff α n) (scale n)
      (LEANINT.testLevel y z n) R u t ∂(sampleLaw μ id n));
      ∀ᶠ n in atTop, ∀ s t : LEANG4.Window (R : ℝ), |M n s - M n t| ≤ D * |(s : ℝ) - t|) :
    ∀ a > 0, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ᶠ n in atTop,
      (rowProbability d μ inferInstance n : Measure Outcomes)
        (LEANFCLT3.oscFailure (fun ω (s : LEANG4.Window (R : ℝ)) =>
          retainedOracle y α z R n ω s) δ a) ≤ ENNReal.ofReal (C * (δ + (Real.log n ^ (-α)) ^ 2)) := by
  let M (n : ℕ) (t : ℝ) := ∫ u : Sample n, oracle y (cutoff α n) (scale n)
    (LEANINT.testLevel y z n) R u t ∂sampleLaw μ id n
  intro a ha
  obtain ⟨C, hC, hbound⟩ := retained_row_centered_mesh d μ hy hy' hα hR hsecond
    (a / 2) (by positivity)
  let B := max C (2 * D / a)
  have hCB : C ≤ B := le_max_left _ _
  refine ⟨B, hC.trans hCB, fun δ hδ => ?_⟩
  by_cases hsmall : D * δ ≤ a / 2
  · filter_upwards [hbound δ hδ.1, hmean] with n hb hm
    refine (measure_mono ?_).trans (hb.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω hcent
      apply hω
      intro s t hst
      have hf : dist (retainedOracle y α z R n ω s - M n s)
          (retainedOracle y α z R n ω t - M n t) ≤ a / 2 := hcent s t hst
      have hd : dist (M n s) (M n t) ≤ a / 2 := by
        rw [Real.dist_eq]
        exact (hm s t).trans ((mul_le_mul_of_nonneg_left
          (by simpa only [Subtype.dist_eq, Real.dist_eq] using hst.le) hD).trans hsmall)
      have hsum := dist_add_add_le
        (retainedOracle y α z R n ω s - M n s) (M n s)
        (retainedOracle y α z R n ω t - M n t) (M n t)
      have htotal : _ ≤ a := add_le_add hf hd |>.trans_eq (by ring)
      simpa only [sub_add_cancel] using hsum.trans htotal
    · exact mul_le_mul_of_nonneg_right hCB (add_nonneg hδ.1.le (sq_nonneg _))
  · apply Eventually.of_forall
    intro n
    refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      1 ≤ (2 * D / a) * δ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        linarith [lt_of_not_ge hsmall]
      _ ≤ B * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.1.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Real.log n ^ (-α))]) (hC.trans hCB)

#print axioms retained_row_mesh_of_mean_lipschitz

/-- The uniform signed-density estimate of LEANJ1 controls increments
of the finite-sample oracle mean on the whole rescaled window. -/
theorem retained_mean_eventually_lipschitz
    (μ : Measure (LEANMIX.Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hdesign : μ.map visitPair = originalDesign 0 1 J)
    {K y α z : ℝ} (hK : ∀ p, |J p| ≤ K) (hcont : ContinuousAt J (y,y))
    (hdiag : 0 ≤ J (y,y)) (hy : 0 < y) (hy' : y < 1) (hα : 0 < α) (hα' : α < 1)
    (R : ℕ) :
    let M (n : ℕ) (t : ℝ) := ∫ u : Sample n, oracle y (cutoff α n) (scale n)
      (LEANINT.testLevel y z n) R u t ∂sampleLaw μ id n
    ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s t : LEANG4.Window (R : ℝ),
      |M n s - M n t| ≤ D * |(s : ℝ) - t| := by
  intro M
  let D := 1 + ((R : ℝ) + |z|) * (1 + 2 * J (y,y) / 3)
  refine ⟨D, by positivity, ?_⟩
  have hbias := (tendsto_const_nhds (x := 4*K)).mul (cutoff_bias_scale_vanish hα')
  rw [mul_zero] at hbias
  have hinfo := LEANJ1.uniform_information (z := z) hJ hK hcont hdiag hy hy' hα
    (Nat.cast_nonneg (α := ℝ) R) 1 one_pos
  filter_upwards [eventually_cutoff_geometry (z := z) (R := (R : ℝ)) hy hy' hα,
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually_gt_atTop 1,
    hinfo, hbias.eventually_le_const one_pos] with n ⟨hc, h0, h1, hw, hRcut⟩ hn hi hb
  let r := scale n
  let c := cutoff α n
  let w := LEANINT.testLevel y z n
  let g (u : ℝ) := (n : ℝ) * r * LEANJ1.signedDensity J y c r w (y + r * u)
  have hl : 0 < Real.log n := Real.log_pos hn
  have hnp : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hnp hl) _)
  have hshift (u : ℝ) (hu : u ∈ Icc (-(R : ℝ)) R) : |y + r * u - y| ≤ c / 2 := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hu) hr.le).trans (by simpa using hRcut.le)
  have hflat : (n : ℝ) * r ^ 3 = 1 / Real.log n := by
    exact (eq_div_iff hl.ne').mpr (LEANG4.cube_root_normalization hnp hl)
  have hJbound : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K := fun p _ => hK p
  have hgnorm (u : ℝ) (hu : u ∈ Icc (-(R : ℝ)) R) : |g u| ≤ D := by
    have hshift' := hshift u hu
    have hstrip : y + r * u ∈ Ioo (y - c) (y + c) := by
      obtain ⟨hl', hu'⟩ := abs_le.mp hshift'
      exact ⟨by linarith, by linarith⟩
    have htrue : |LEANJ1.signedDensity J y c r (y + r * u) (y + r * u)| ≤ 4*K*r*c := by
      let T := orderedTriangle 0 1
      let U (p : ℝ × ℝ) := T.indicator (fun q => (Real.toNNReal (J q) : ℝ)) p
      let v := y + r * u
      change |(∫ b in Ioo (0 : ℝ) 1, U (v,b) * lowerKernel id y c r v (v,b)) +
        (∫ b in Ioo (0 : ℝ) 1, U (b,v) * upperKernel id y c r v (b,v))| ≤ _
      simpa only [U, T, indicator_mul_left] using true_level_density_bias hJbound hr.le hc.le hstrip
    let I := LEANJ1.information J y c w (y + r * u) / Real.log n
    have heq : g u =
        (n : ℝ) * r * LEANJ1.signedDensity J y c r (y + r * u) (y + r * u) + (u - z) * I := by
      unfold g
      rw [LEANJ1.signed_density_eq hJ hJbound hr.le hc hw h0 h1 hshift']
      have htest : w = y + r * z := rfl
      rw [show y + r * u - w = r * (u - z) by rw [htest]; ring]
      rw [show ∀ A B : ℝ, (n : ℝ) * r * (A + r * (r * (u - z)) * B) =
        (n : ℝ) * r * A + ((n : ℝ) * r ^ 3) * (u - z) * B by intros; ring, hflat]
      dsimp [I]
      ring
    have hA : |(n : ℝ) * r * LEANJ1.signedDensity J y c r (y + r * u) (y + r * u)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hnp.le hr.le)]
      apply (mul_le_mul_of_nonneg_left htrue (mul_nonneg hnp.le hr.le)).trans
      convert hb using 1
      change _ = 4 * K * ((n : ℝ) * r ^ 2 * c)
      ring
    have hI : |I| ≤ 1 + 2 * J (y,y) / 3 := by
      calc
        |I| = |(I - 2 * J (y,y) / 3) + 2 * J (y,y) / 3| := by ring_nf
        _ ≤ _ := by
          apply (abs_add_le _ _).trans
          rw [abs_of_nonneg (by positivity : 0 ≤ 2 * J (y,y) / 3)]
          exact add_le_add_right (hi u hu) _
    have huz := (abs_sub u z).trans (add_le_add_right (abs_le.mpr hu) _)
    rw [heq]
    apply (abs_add_le _ _).trans
    rw [abs_mul (u - z) I]
    exact add_le_add hA (mul_le_mul huz hI (abs_nonneg _) (by positivity))
  have hordered (s t : LEANG4.Window (R : ℝ)) (hst : (s : ℝ) ≤ t) :
      |M n t - M n s| ≤ D * ((t : ℝ) - s) := by
    have hs := hshift s s.2
    have ht := hshift t t.2
    have hspan : Ioc (y + r * s) (y + r * t) ⊆ Ioo (0 : ℝ) 1 := by
      intro u hu
      exact ⟨by linarith [(abs_le.mp hs).1, hu.1], by linarith [(abs_le.mp ht).2, hu.2]⟩
    have hrt : y + r * t < y + c := by linarith [(abs_le.mp ht).2]
    have hlr : y - c ≤ y - r * R := by
      change r * |(R : ℝ)| < c / 2 at hRcut
      rw [abs_of_nonneg (Nat.cast_nonneg _)] at hRcut
      linarith
    have hst' := add_le_add_left (mul_le_mul_of_nonneg_left hst hr.le) y
    let P := sampleLaw μ id n
    letI := sampleLaw_probability μ LEANMIX.validCDF_id n
    have hInt (v : ℝ) : Integrable (fun x : Sample n => oracle y c r w R x v) P := by
      apply integrable_bounded P (measurable_oracle ..) (c := n * (2 * r / c))
      intro x
      unfold oracle
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j : Fin n, 2 * r / c := Finset.sum_le_sum fun _ _ => retained_bound hr.le hc hw h0 h1 _ _
        _ = _ := by simp
    let Y (o : Observation) := retained y c r w (y + r * s) (y + r * t) (visitPair o.1) o.2
    have hY : Measurable Y := (measurable_retained ..).comp
      ((visitPair_embedding.measurable.comp measurable_fst).prodMk measurable_snd)
    have hEq : M n t - M n s = (n : ℝ) * ∫ o, Y o ∂observationLaw μ id := by
      change (∫ x : Sample n, oracle y c r w R x t ∂P) - (∫ x : Sample n, oracle y c r w R x s ∂P) = _
      rw [← integral_sub (hInt _) (hInt _)]
      simp_rw [oracle_increment _ hr.le hlr s.2.1 hst hrt]
      change (∫ x : Sample n, ∑ j, Y (x j) ∂P) = _
      have hYi (j : Fin n) : Integrable (fun x : Sample n => Y (x j)) P :=
        integrable_bounded P (hY.comp (measurable_pi_apply j))
          (fun _ => retained_bound hr.le hc hw h0 h1 _ _)
      rw [integral_finset_sum _ fun j _ => hYi j]
      have hproj (j : Fin n) : (∫ x : Sample n, Y (x j) ∂P) = ∫ o, Y o ∂observationLaw μ id := by
        rw [← sampleLaw_map_eval μ j,
          integral_map (measurable_pi_apply j).aemeasurable hY.aestronglyMeasurable]
      simp only [hproj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hiEq : (∫ u in (s : ℝ)..t, g u) = M n t - M n s := by
      rw [hEq]
      dsimp only [Y]
      rw [LEANJ1.signed_cell_integral μ hJ hdesign hJbound hr.le hc hw h0 h1 hrt hst' hspan]
      unfold g
      rw [intervalIntegral.integral_const_mul]
      have h := intervalIntegral.integral_comp_mul_add (a := (s : ℝ)) (b := (t : ℝ))
        (f := LEANJ1.signedDensity J y c r w) hr.ne' y
      simp only [smul_eq_mul, add_comm y] at h ⊢
      rw [h]
      field_simp
      dsimp only [c, w]
      ring
    rw [← hiEq]
    have he : ∀ u ∈ Set.uIoc (s : ℝ) (t : ℝ), ‖g u‖ ≤ D := by
      rw [Set.uIoc_of_le hst]
      intro u hu
      exact hgnorm u ⟨s.2.1.trans hu.1.le, hu.2.trans t.2.2⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using
      intervalIntegral.norm_integral_le_of_norm_le_const he
  intro s t
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · simpa only [abs_sub_comm (M n s), abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using hordered s t h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using hordered t s h

#print axioms retained_mean_eventually_lipschitz

/-- Mesh oscillation for the quantile design. The second-moment
coefficient is the separate cell-moment result, and all maximal and
drift estimates are derived on the fixed-size sample. -/
theorem retained_row_mesh
    (d : Observation) (μ : Measure (LEANMIX.Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hdesign : μ.map visitPair = originalDesign 0 1 J)
    {K y α z σ₂ : ℝ} (hK : ∀ p, |J p| ≤ K) (hcont : ContinuousAt J (y,y))
    (hdiag : 0 ≤ J (y,y)) (hy : 0 < y) (hy' : y < 1) (hα : 0 < α) (hα' : α < 1)
    {R : ℕ} (hR : 0 < R)
    (hsecond : ∀ s t : ℝ, -(R : ℝ) ≤ s → s ≤ t → t ≤ R →
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, cell y α z s t n o ^ 2 ∂observationLaw μ id)
        atTop (𝓝 (σ₂ * (t - s)))) :
    ∀ a > 0, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ᶠ n in atTop,
      (rowProbability d μ inferInstance n : Measure Outcomes)
        (LEANFCLT3.oscFailure (fun ω (s : LEANG4.Window (R : ℝ)) =>
          retainedOracle y α z R n ω s) δ a) ≤ ENNReal.ofReal (C * (δ + (Real.log n ^ (-α)) ^ 2)) := by
  obtain ⟨D, hD, hmean⟩ :=
    retained_mean_eventually_lipschitz (z := z) μ hJ hdesign hK hcont hdiag hy hy' hα hα' R
  exact retained_row_mesh_of_mean_lipschitz d μ hy hy' hα hR hsecond hD hmean

#print axioms retained_row_mesh

/-- The mesh premise of LEANINT4, from the compact-design sampling
assumptions alone. The density is extended by clamping the inverse
CDF to the compact support and ordering its two coordinates. -/
theorem compact_design_mesh
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀, t₀)) (d : Observation) :
    let y := cdf ν t₀
    let μ := compactScheduleLaw a b k (cdf ν)
    let hμ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
    let α : ℝ := 5 / 12
    ∀ (z : ℝ) (R : ℕ), 0 < R → ∀ a > 0, ∃ C ≥ (0 : ℝ),
      ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ᶠ n in atTop,
        (rowProbability d μ hμ n : Measure Outcomes)
          (LEANFCLT3.oscFailure
            (fun ω (s : LEANG4.Window (R : ℝ)) => retainedOracle y α z R n ω s) δ a) ≤
          ENNReal.ofReal (C * (δ + (Real.log n ^ (-α)) ^ 2)) := by
  intro y μ hμ α z R hR
  letI : IsProbabilityMeasure μ := hμ
  have hab := ht.1.trans ht.2
  obtain ⟨hcdf, hFa, hFb, hd⟩ := compact_event_cdf hab hf
    (fun x hx => (hpos x hx).le) ν hν
  have hder (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (ProbabilityTheory.cdf ν) (f x) x ∧ 0 < f x :=
    ⟨hd x hx, hpos x (Ioo_subset_Icc_self hx)⟩
  obtain ⟨Q, hQc, hQ, hmono, hright, hleft⟩ := compact_inverse hab hcdf hFa hFb hder
  have hy : y ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨u, hu, he⟩ := hQ.surjOn ht
    simpa only [y, ← he, hright u hu] using hu
  have hderQ (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) := hder (Q u) (hQ.mapsTo hu)
  have hFm := (ProbabilityTheory.monotone_cdf ν).measurable
  have hraw : μ.map visitPair = originalDesign 0 1 (quantileDensity Q f k) :=
    compactScheduleLaw_pair hFm hQ hmono hright (fun _ _ => hQc.continuousAt) hderQ
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2}
  let g (p : ℝ × ℝ) := k p / (f p.1 * f p.2)
  have hg : ContinuousOn g T := hk.div
    ((hf.comp continuous_fst.continuousOn (fun _ hp => hp.1)).mul
      (hf.comp continuous_snd.continuousOn (fun _ hp => hp.2.1)))
    (fun p hp => mul_ne_zero (hpos p.1 hp.1).ne' (hpos p.2 hp.2.1).ne')
  have hT : IsCompact T := by
    have heq : T = (Icc a b ×ˢ Icc a b) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
      ext p
      simp only [T, mem_setOf_eq, mem_inter_iff, mem_prod, and_assoc]
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_fst continuous_snd)
  obtain ⟨K, hK⟩ := hT.bddAbove_image hg.abs
  let q (x : ℝ) := max a (min b (Q x))
  have hq (x : ℝ) : q x ∈ Icc a b := ⟨le_max_left .., max_le hab.le (min_le_left ..)⟩
  have hqeq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : q x = Q x := by
    dsimp [q]
    rw [min_eq_right (hQ.mapsTo hx).2.le, max_eq_right (hQ.mapsTo hx).1.le]
  have hqc : Continuous q := continuous_const.max (continuous_const.min hQc)
  let P (p : ℝ × ℝ) := (min (q p.1) (q p.2), max (q p.1) (q p.2))
  have hPc : Continuous P :=
    ((hqc.comp continuous_fst).min (hqc.comp continuous_snd)).prodMk
      ((hqc.comp continuous_fst).max (hqc.comp continuous_snd))
  have hPT : ∀ p, P p ∈ T := fun p =>
    ⟨⟨le_min (hq p.1).1 (hq p.2).1, (min_le_left ..).trans (hq p.1).2⟩,
     ⟨(hq p.1).1.trans (le_max_left ..), max_le (hq p.1).2 (hq p.2).2⟩,
     (min_le_left ..).trans (le_max_left ..)⟩
  let J := g ∘ P
  have hJ : Continuous J := continuous_iff_continuousOn_univ.mpr
    (hg.comp hPc.continuousOn (fun p _ => hPT p))
  have hmatch : μ.map visitPair = originalDesign 0 1 J := by
    rw [hraw]
    apply LEANH1.design_eq_of_eqOn_triangle
    intro p hp
    have horder := (hmono hp.1 hp.2.1 hp.2.2).le
    simp [J, P, g, quantileDensity, hqeq _ hp.1, hqeq _ hp.2.1, min_eq_left horder,
      max_eq_right horder]
  have hdiag : J (y, y) = k (t₀, t₀) / f t₀ ^ 2 := by
    have hd := diagonal_density (f := f) k (hleft t₀ ht)
    simpa only [J, Function.comp_apply, P, min_self, max_self, hqeq y hy, g,
      quantileDensity] using hd
  have hJ0 : 0 ≤ J (y, y) := by
    rw [hdiag]
    exact (div_pos hkpos (sq_pos_of_pos (hpos t₀ (Ioo_subset_Icc_self ht)))).le

  have hbounded (p : ℝ × ℝ) : |J p| ≤ K := hK (mem_image_of_mem (fun p => |g p|) (hPT p))
  refine retained_row_mesh (z := z) (σ₂ := 2 * J (y,y) / 3) d μ
    hJ.measurable hmatch hbounded hJ.continuousAt hJ0 hy.1 hy.2
    (by norm_num [α]) (by norm_num [α]) hR ?_
  intro s t _ hst _
  exact LEANJ2.tendsto_cell_second_moment (z := z) μ hJ.measurable hmatch hbounded
    hy.1 hy.2 (by norm_num [α]) hJ.continuousAt hJ0 hst

#print axioms compact_design_mesh

end GW.LEANJ3
