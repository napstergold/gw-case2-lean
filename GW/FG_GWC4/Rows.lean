import GW.FG_GWC4.Inner
import GW.LEANJ4C.Transfer

/-!
# The raw score of the slab interface in row coordinates

The fixed-window interface (`GW.LEANINT8.SlabBudget`) is stated for
`sampleScore (observations w) F x y r R s`.  This file rewrites the
fitted-minus-oracle difference of that score as a sum over the sample rows of
the cell scores of `Bands.lean`, cut into the three partner zones of the
centered estimate (RESULT.md, §7.1):

* `raw_score_cells` — exact, for every sample, fit, level and cut: the
  difference is `r` times the sum of two cell scores (local visit first with
  any partner; local visit second with partner outside the window).  It is a
  row form of `GW.LEANJ4C.raw_score_partner_sum`; the row computation follows
  `GW.FG_GWC3.cutPartner_row`;
* `Separated`, `separated_exception` — no middle row has one visit in the
  window and the other within `b` of the center, outside an event of
  probability at most `16 n M ρ b²` (union bound over the rows);
* `cellScore_above_of_separated`, `cellScore_below_of_separated` — on that
  event the partners are at distance at least `b`, on the correct side;
* `cellScore_dyadic_above`, `cellScore_dyadic_below` — the partner half-lines
  are cut into dyadic bands plus a remote band, exactly;
* `sum_rows_split` — the bookkeeping identity: inner bands uncentered, the
  other bands centered at the exact fitted population value.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.FG_GWC4

open GW.LEANG1 GW.LEANMIX GW.LEANBRK GW.LEANH1
open GW.LEANEMP (centeredCount)

noncomputable section

/-! ### Rows and visits -/

theorem visits_false (o : Observation) : visits false o = visitPair o.1 := by
  simp [visits, orient]

theorem visits_true (o : Observation) : visits true o = (visitPair o.1).swap := by
  simp [visits, orient]

theorem visitPair_lt (v : Schedule 1) : (visitPair v).1 < (visitPair v).2 :=
  v.2.1 (show (0 : Fin 2) < 1 by decide)

theorem visitPair_mem_Ioo (v : Schedule 1) :
    (visitPair v).1 ∈ Ioo (0 : ℝ) 1 ∧ (visitPair v).2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨v.2.2 0, v.2.2 1⟩

/-- One sample row as an observation of the score interface. -/
def rowObs (o : Observation) : LEANSW.Observation :=
  (LEANG2.observations (fun _ : Fin 1 => o))[0]'(by simp [LEANG2.observations])

open Classical in
/-- The contribution of one row to the fitted-minus-oracle score of a cut, as
the sum of two cell scores. -/
theorem cutPartner_rowObs_score (W : Set ℝ) (c x : ℝ) (F : ℝ → ℝ) (o : Observation) :
    ((LEANJ4C.cutPartner W c (rowObs o)).map fun v => (x - F v)⁻¹ - (x - v)⁻¹).getD 0 =
      cellScore false (W ∩ Iic c) univ F (fun _ => x) o +
        cellScore true (W ∩ Iic c) Wᶜ F (fun _ => x) o := by
  classical
  obtain ⟨sch, mark⟩ := o
  simp only [rowObs, LEANG2.observations, List.getElem_ofFn]
  fin_cases mark
  · change ((LEANJ4C.cutPartner W c (.left (sch.val 0))).map
      (fun v => (x - F v)⁻¹ - (x - v)⁻¹)).getD 0 = _
    simp [LEANJ4C.cutPartner, cellScore, eligible, Set.indicator_apply]
  · erw [show occupied sch (1 : Fin 3) = .inr (.inl (sch.val 0, sch.val 1)) from
      occupied_middle sch (0 : Fin 1)]
    change ((LEANJ4C.cutPartner W c (.middle (sch.val 0) (sch.val 1))).map
      (fun v => (x - F v)⁻¹ - (x - v)⁻¹)).getD 0 = _
    by_cases ha : sch.val 0 ∈ W
    · by_cases hc : sch.val 0 ≤ c <;>
        simp [LEANJ4C.cutPartner, cellScore, eligible, visits, orient, visitPair,
          Set.indicator_apply, ha, hc]
    · by_cases hb : sch.val 1 ∈ W
      · by_cases hc : sch.val 1 ≤ c <;>
          simp [LEANJ4C.cutPartner, cellScore, eligible, visits, orient, visitPair,
            Set.indicator_apply, ha, hb, hc]
      · simp [LEANJ4C.cutPartner, cellScore, eligible, visits, orient, visitPair,
          Set.indicator_apply, ha, hb]
  · erw [show occupied sch (2 : Fin 3) = .inr (.inr (sch.val 1)) from
      occupied_last sch]
    change ((LEANJ4C.cutPartner W c (.right (sch.val 1))).map
      (fun v => (x - F v)⁻¹ - (x - v)⁻¹)).getD 0 = _
    simp [LEANJ4C.cutPartner, cellScore, eligible, Set.indicator_apply]

/-- **The raw score in row coordinates.**  Exact, for every cut, ties
included. -/
theorem raw_score_cells {n : ℕ} (w : Sample n) (F : ℝ → ℝ) (x y r R s : ℝ) :
    LEANG2.sampleScore (LEANG2.observations w) F x y r R s -
        LEANG2.sampleScore (LEANG2.observations w) id x y r R s =
      r * ∑ i, (cellScore false (Ioo (y - r * R) (y + r * R) ∩ Iic (y + r * s)) univ F
            (fun _ => x) (w i) +
          cellScore true (Ioo (y - r * R) (y + r * R) ∩ Iic (y + r * s))
            (Ioo (y - r * R) (y + r * R))ᶜ F (fun _ => x) (w i)) := by
  classical
  rw [LEANJ4C.raw_score_partner_sum, LEANG2.observations, List.map_ofFn, List.sum_ofFn]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((LEANJ4C.cutPartner (Ioo (y - r * R) (y + r * R)) (y + r * s) (rowObs (w i))).map
    fun v => (x - F v)⁻¹ - (x - v)⁻¹).getD 0 = _
  exact cutPartner_rowObs_score _ _ _ _ _

/-! ### Separation -/

/-- No middle row has one visit in `W` and the other in `B`. -/
def Separated {n : ℕ} (W B : Set ℝ) (row : Sample n) : Prop :=
  ∀ i, row i ∉ eligible false W B ∧ row i ∉ eligible true W B

theorem cellScore_congr {upper : Bool} {S V V' : Set ℝ} {F w : ℝ → ℝ} {o : Observation}
    (h : o ∈ eligible upper S V ↔ o ∈ eligible upper S V') :
    cellScore upper S V F w o = cellScore upper S V' F w o := by
  unfold cellScore
  by_cases ho : o ∈ eligible upper S V
  · rw [indicator_of_mem ho, indicator_of_mem (h.mp ho)]
  · rw [indicator_of_not_mem ho, indicator_of_not_mem fun h' => ho (h.mpr h')]

/-- On the separation event the partner of a row whose first visit is local
lies in `[y + b, 1)`. -/
theorem cellScore_above_of_separated {n : ℕ} {row : Sample n} {y ρ b : ℝ} (hρ : ρ ≤ b)
    (hsep : Separated (Ioo (y - ρ) (y + ρ)) (Ioo (y - b) (y + b)) row) {S : Set ℝ}
    (hS : S ⊆ Ioo (y - ρ) (y + ρ)) (F w : ℝ → ℝ) (i : Fin n) :
    cellScore false S univ F w (row i) = cellScore false S (Ico (y + b) 1) F w (row i) := by
  have hlt := visitPair_lt (row i).1
  have hunit := visitPair_mem_Ioo (row i).1
  refine cellScore_congr ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun h => ⟨h.1, h.2.1, mem_univ _⟩⟩
  have h1 : (visits false (row i)).1 ∈ Ioo (y - ρ) (y + ρ) := hS h.2.1
  have hnot : (visits false (row i)).2 ∉ Ioo (y - b) (y + b) :=
    fun hB => (hsep i).1 ⟨h.1, h1, hB⟩
  rw [visits_false] at h1 hnot ⊢
  refine ⟨?_, hunit.2.2⟩
  by_contra hcon
  exact hnot ⟨by linarith [h1.1], lt_of_not_ge hcon⟩

/-- On the separation event the partner of a row whose second visit is local
lies in `(0, y - b]`. -/
theorem cellScore_below_of_separated {n : ℕ} {row : Sample n} {y ρ b : ℝ} (hρ : ρ ≤ b)
    (hsep : Separated (Ioo (y - ρ) (y + ρ)) (Ioo (y - b) (y + b)) row) {S : Set ℝ}
    (hS : S ⊆ Ioo (y - ρ) (y + ρ)) (F w : ℝ → ℝ) (i : Fin n) :
    cellScore true S (Ioo (y - ρ) (y + ρ))ᶜ F w (row i) =
      cellScore true S (Ioc 0 (y - b)) F w (row i) := by
  have hlt := visitPair_lt (row i).1
  have hunit := visitPair_mem_Ioo (row i).1
  refine cellScore_congr ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩
  · have h1 : (visits true (row i)).1 ∈ Ioo (y - ρ) (y + ρ) := hS h.2.1
    have hnot : (visits true (row i)).2 ∉ Ioo (y - b) (y + b) :=
      fun hB => (hsep i).2 ⟨h.1, h1, hB⟩
    rw [visits_true] at h1 hnot ⊢
    simp only [Prod.fst_swap, Prod.snd_swap] at h1 hnot ⊢
    refine ⟨hunit.1.1, ?_⟩
    by_contra hcon
    exact hnot ⟨lt_of_not_ge hcon, by linarith [h1.2]⟩
  · have h2 : (visits true (row i)).2 ∈ Ioc 0 (y - b) := h.2.2
    intro hW
    exact absurd hW.1 (not_lt.mpr (by linarith [h2.2]))

/-- A measurable set of observations of mass at most `p` contains no row,
outside an event of probability at most `n p`. -/
theorem except_no_row (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ)
    {E : Set Observation} (hE : MeasurableSet E) {p : ℝ}
    (hp : (observationLaw μ id).real E ≤ p) :
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (n * p))
      (fun row : Sample n => ∀ i, row i ∉ E) := by
  letI := sampleLaw_probability μ validCDF_id n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmean : ∫ row : Sample n, ∑ i, E.indicator (fun _ => (1 : ℝ)) (row i)
      ∂sampleLaw μ id n ≤ n * p := by
    rw [integral_rowCount μ n hE]
    exact mul_le_mul_of_nonneg_left hp hn0
  have h := except_lt_of_integral_le (sampleLaw μ id n) (measurable_rowCount n hE)
    (integrable_rowCount μ n hE)
    (fun row => Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    hmean one_pos
  rw [div_one] at h
  refine h.mono le_rfl fun row hrow i hi => ?_
  have hrow' : ∑ i, E.indicator (fun _ => (1 : ℝ)) (row i) < 1 := hrow
  have h1 : (1 : ℝ) ≤ ∑ i, E.indicator (fun _ => (1 : ℝ)) (row i) :=
    calc (1 : ℝ) = E.indicator (fun _ => (1 : ℝ)) (row i) := (indicator_of_mem hi (fun _ => (1 : ℝ))).symm
      _ ≤ ∑ i, E.indicator (fun _ => (1 : ℝ)) (row i) :=
        Finset.single_le_sum (f := fun i => E.indicator (fun _ => (1 : ℝ)) (row i))
          (fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ i)
  linarith

/-- **The separation event** under the compact design. -/
theorem separated_exception (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M) (n : ℕ)
    {y ρ b : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ b) :
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (16 * n * M * ρ * b ^ 2))
      (fun row : Sample n => Separated (Ioo (y - ρ) (y + ρ)) (Ioo (y - b) (y + b)) row) := by
  letI := observationLaw_probability μ validCDF_id
  have hb₀ : 0 ≤ b := hρ₀.trans hρ
  have hmass (upper : Bool) : (observationLaw μ id).real
      (eligible upper (Ioo (y - ρ) (y + ρ)) (Ioo (y - b) (y + b))) ≤ 8 * M * ρ * b ^ 2 := by
    have h := eligible_mass_le μ hj hμ hM₀ hM upper (S := Ioo (y - ρ) (y + ρ))
      (V := Ioo (y - b) (y + b)) (s₀ := y - ρ) (s₁ := y + ρ) (v₀ := y - b) (v₁ := y + b)
      (D := 2 * b) (by linarith) (by linarith) (by linarith) Ioo_subset_Icc_self
      Ioo_subset_Icc_self
      (fun t ht v hv => abs_le.mpr ⟨by linarith [ht.2, hv.1], by linarith [ht.1, hv.2]⟩)
    calc _ ≤ M * (2 * b) * ((y + ρ - (y - ρ)) * (y + b - (y - b))) := h
      _ = 8 * M * ρ * b ^ 2 := by ring
  have hE : MeasurableSet (eligible false (Ioo (y - ρ) (y + ρ)) (Ioo (y - b) (y + b)) ∪
      eligible true (Ioo (y - ρ) (y + ρ)) (Ioo (y - b) (y + b))) :=
    (measurable_eligible false measurableSet_Ioo measurableSet_Ioo).union
      (measurable_eligible true measurableSet_Ioo measurableSet_Ioo)
  have hp : (observationLaw μ id).real
      (eligible false (Ioo (y - ρ) (y + ρ)) (Ioo (y - b) (y + b)) ∪
        eligible true (Ioo (y - ρ) (y + ρ)) (Ioo (y - b) (y + b))) ≤ 16 * M * ρ * b ^ 2 :=
    (measureReal_union_le _ _).trans (by linarith [hmass false, hmass true])
  have h := except_no_row μ n hE hp
  have e : (n : ℝ) * (16 * M * ρ * b ^ 2) = 16 * n * M * ρ * b ^ 2 := by ring
  rw [e] at h
  exact h.mono le_rfl fun row hrow i =>
    ⟨fun hi => hrow i (Or.inl hi), fun hi => hrow i (Or.inr hi)⟩

/-! ### Dyadic bands -/

/-- The `k`-th dyadic band above the center. -/
def bandAbove (y b : ℝ) (k : ℕ) : Set ℝ := Ico (y + b * 2 ^ k) (y + b * 2 ^ (k + 1))

/-- The `k`-th dyadic band below the center. -/
def bandBelow (y b : ℝ) (k : ℕ) : Set ℝ := Ioc (y - b * 2 ^ (k + 1)) (y - b * 2 ^ k)

theorem cellScore_union (upper : Bool) (S : Set ℝ) {A A' : Set ℝ} (h : Disjoint A A')
    (F w : ℝ → ℝ) (o : Observation) :
    cellScore upper S (A ∪ A') F w o =
      cellScore upper S A F w o + cellScore upper S A' F w o := by
  have e : eligible upper S (A ∪ A') = eligible upper S A ∪ eligible upper S A' := by
    ext o'
    constructor
    · rintro ⟨h1, h2, h3 | h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, Or.inl h3⟩
      · exact ⟨h1, h2, Or.inr h3⟩
  have hd : Disjoint (eligible upper S A) (eligible upper S A') :=
    Set.disjoint_left.mpr fun o' h1 h2 => Set.disjoint_left.mp h h1.2.2 h2.2.2
  unfold cellScore
  rw [e, Set.indicator_union_of_disjoint hd]

/-- The half-line of partners above the center, cut into `K` dyadic bands and
a remote band. -/
theorem cellScore_dyadic_above (upper : Bool) (S : Set ℝ) (F w : ℝ → ℝ) {y b : ℝ}
    (hb : 0 ≤ b) (K : ℕ) (hK : y + b * 2 ^ K ≤ 1) (o : Observation) :
    cellScore upper S (Ico (y + b) 1) F w o =
      ∑ k ∈ Finset.range K, cellScore upper S (bandAbove y b k) F w o +
        cellScore upper S (Ico (y + b * 2 ^ K) 1) F w o := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hstep : b * 2 ^ K ≤ b * 2 ^ (K + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)) hb
    have hK' : y + b * 2 ^ K ≤ 1 := by linarith
    have hsplit : Ico (y + b * 2 ^ K) 1 = bandAbove y b K ∪ Ico (y + b * 2 ^ (K + 1)) 1 :=
      (Ico_union_Ico_eq_Ico (by linarith) hK).symm
    have hdisj : Disjoint (bandAbove y b K) (Ico (y + b * 2 ^ (K + 1)) 1) :=
      Ico_disjoint_Ico_same
    rw [ih hK', hsplit, cellScore_union upper S hdisj F w o, Finset.sum_range_succ]
    ring

/-- The half-line of partners below the center, cut into `K` dyadic bands and
a remote band. -/
theorem cellScore_dyadic_below (upper : Bool) (S : Set ℝ) (F w : ℝ → ℝ) {y b : ℝ}
    (hb : 0 ≤ b) (K : ℕ) (hK : 0 ≤ y - b * 2 ^ K) (o : Observation) :
    cellScore upper S (Ioc 0 (y - b)) F w o =
      ∑ k ∈ Finset.range K, cellScore upper S (bandBelow y b k) F w o +
        cellScore upper S (Ioc 0 (y - b * 2 ^ K)) F w o := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hstep : b * 2 ^ K ≤ b * 2 ^ (K + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)) hb
    have hK' : 0 ≤ y - b * 2 ^ K := by linarith
    have hsplit : Ioc 0 (y - b * 2 ^ K) = Ioc 0 (y - b * 2 ^ (K + 1)) ∪ bandBelow y b K :=
      (Ioc_union_Ioc_eq_Ioc hK (by linarith)).symm
    have hdisj : Disjoint (Ioc 0 (y - b * 2 ^ (K + 1))) (bandBelow y b K) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    rw [ih hK', hsplit, cellScore_union upper S hdisj F w o, Finset.sum_range_succ]
    ring

/-! ### Bookkeeping -/

/-- Inner bands uncentered, the other bands centered at the exact population
value of the same function. -/
theorem sum_rows_split (P : Measure Observation) {n : ℕ} (row : Sample n) (K₁ K₂ : ℕ)
    (f₁ f₂ : ℕ → Observation → ℝ) (f₃ : Observation → ℝ) :
    (∑ i, ((∑ k ∈ Finset.range K₁, f₁ k (row i) + ∑ k ∈ Finset.range K₂, f₂ k (row i)) +
        f₃ (row i))) -
        n * (∑ k ∈ Finset.range K₂, ∫ o, f₂ k o ∂P + ∫ o, f₃ o ∂P) =
      ∑ k ∈ Finset.range K₁, ∑ i, f₁ k (row i) +
        ∑ k ∈ Finset.range K₂, centeredCount P row (f₂ k) + centeredCount P row f₃ := by
  have h1 : ∑ i, ∑ k ∈ Finset.range K₁, f₁ k (row i) =
      ∑ k ∈ Finset.range K₁, ∑ i, f₁ k (row i) := Finset.sum_comm
  have h2 : ∑ i, ∑ k ∈ Finset.range K₂, f₂ k (row i) =
      ∑ k ∈ Finset.range K₂, ∑ i, f₂ k (row i) := Finset.sum_comm
  have h3 : ∑ k ∈ Finset.range K₂, centeredCount P row (f₂ k) =
      ∑ k ∈ Finset.range K₂, ∑ i, f₂ k (row i) -
        n * ∑ k ∈ Finset.range K₂, ∫ o, f₂ k o ∂P := by
    unfold centeredCount
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3]
  unfold centeredCount
  ring

end

#print axioms raw_score_cells
#print axioms separated_exception
#print axioms cellScore_dyadic_above
#print axioms cellScore_dyadic_below
#print axioms sum_rows_split

end GW.FG_GWC4
