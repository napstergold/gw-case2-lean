import GW.LEANEMP.Bernstein
import GW.LEANEMP.PeelingMoment
import GW.LEANEMP.PeelingStopped

/-! Finite localized shell concentration for stopped empirical bracket chains. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GW.LEANEMP2

open GW.LEANEMP

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {Q : Measure Ω} {P : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
variable {n : ℕ} {sample : Fin n → Ω → X}

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private theorem centeredCount_eq_sum (f : X → ℝ) (ω : Ω) :
    centeredCount P (fun i => sample i ω) f =
      ∑ i, (f (sample i ω) - ∫ x, f x ∂P) := by
  simp [centeredCount, sum_sub_distrib, nsmul_eq_mul]

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure P] in
private theorem integral_sample
    (hs : ∀ i, Measurable (sample i)) (hlaw : ∀ i, Measure.map (sample i) Q = P)
    (a : X → ℝ) (ha : Measurable a) (i : Fin n) :
    (∫ ω, a (sample i ω) ∂Q) = ∫ x, a x ∂P := by
  rw [← integral_map (hs i).aemeasurable ha.aestronglyMeasurable, hlaw i]

/-- Centering a nonnegative bounded increment retains its range length and
costs no increase in its second-moment bound. -/
theorem bounded_increment_tail
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P)
    {f : X → ℝ} (hf : Measurable f) {b v u : ℝ} (hb : 0 < b) (hv : 0 ≤ v)
    (hu : 0 < u) (hbound : ∀ x, 0 ≤ f x ∧ f x ≤ b)
    (hsecond : (∫ x, (f x)^2 ∂P) ≤ v) :
    Q.real {ω | 2 * Real.sqrt (n * v * u) + 2 * b * u ≤
      |centeredCount P (fun i => sample i ω) f|} ≤ 2 * Real.exp (-u) := by
  let m := ∫ x, f x ∂P
  have hI : Integrable f P :=
    (integrable_const b).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hbound x).1]
        using (hbound x).2)
  have hI₂ : Integrable (fun x => (f x)^2) P :=
    (integrable_const (b^2)).mono' (hf.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hbound x).1 (hbound x).2 2)
  have hm0 : 0 ≤ m := integral_nonneg fun x => (hbound x).1
  have hmb : m ≤ b := by
    simpa using integral_mono hI (integrable_const b) (fun x => (hbound x).2)
  let g (x : X) := f x - m
  have hg : Measurable g := hf.sub_const _
  have hEg : (∫ x, g x ∂P) = 0 := by
    dsimp [g]
    rw [integral_sub hI (integrable_const m)]
    simp [m]
  have hVg : (∫ x, (g x)^2 ∂P) ≤ v := by
    calc
      _ = ∫ x, (f x)^2 - 2 * m * f x + m^2 ∂P := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by dsimp [g]; ring)
      _ = (∫ x, (f x)^2 ∂P) - m^2 := by
        rw [integral_add (f := fun x => f x ^ 2 - 2 * m * f x)
          (g := fun _ => m ^ 2) (hI₂.sub (hI.const_mul _)) (integrable_const _),
          integral_sub (f := fun x => f x ^ 2) (g := fun x => (2 * m) * f x)
            hI₂ (hI.const_mul _), integral_const_mul]
        simp [integral_const, Measure.real]
        change _ - 2 * m * m + m^2 = _
        ring
      _ ≤ v := by linarith [sq_nonneg m]
  have h := bernstein_sqrt (μ := Q) (X := fun i ω => g (sample i ω)) univ
    (fun i => hg.comp (hs i)) (hind.comp (fun _ => g) (fun _ => hg)) hb hu
    (fun _ => v) (fun _ _ => hv)
    (fun i _ => ae_of_all _ fun ω => by
      rw [abs_le]
      have := hbound (sample i ω)
      dsimp [g]
      constructor <;> linarith)
    (fun i _ => (integral_sample hs hlaw g hg i).trans hEg)
    (fun i _ => (integral_sample hs hlaw (fun x => g x ^ 2) (hg.pow_const 2) i).trans_le hVg)
  simpa [g, m, centeredCount_eq_sum, nsmul_eq_mul] using h

omit [IsProbabilityMeasure P] in
/-- Common-law version of the exponential-moment bound for the initial edge. -/
theorem initial_edge_tail
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P)
    {f : X → ℝ} (hf : Measurable f) (hI : Integrable f P)
    (hMoment : Integrable (fun x => expRemainder |f x|) P)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (y : ℝ) :
    Q.real {ω | y ≤ centeredCount P (fun i => sample i ω) f} ≤
      Real.exp (-t * y + t^2 * (n * ∫ x, expRemainder |f x| ∂P)) := by
  have hI_sample (a : X → ℝ) (ha : Integrable a P) (i : Fin n) :
      Integrable (a ∘ sample i) Q := by
    rw [← integrable_map_measure _ (hs i).aemeasurable]
    · rwa [hlaw i]
    · rw [hlaw i]
      exact ha.aestronglyMeasurable
  have hM : Measurable (fun x => expRemainder |f x|) := by
    have ha : Measurable (fun x => |f x|) := continuous_abs.measurable.comp hf
    exact (ha.exp.sub_const 1).sub ha
  have h := bernstein_moment_chernoff (μ := Q) (X := fun i ω => f (sample i ω)) univ
    (fun i => hf.comp (hs i)) (hind.comp (fun _ => f) (fun _ => hf))
    (fun i _ => hI_sample f hI i) (fun i _ => hI_sample _ hMoment i) ht ht' y
  simpa [integral_sample hs hlaw f hf, integral_sample hs hlaw _ hM, centeredCount_eq_sum, nsmul_eq_mul] using h

/-- Simultaneous upper-tail control over a shell. An arbitrary index type can
be covered because only the initial edges and stopped increments enter the
finite exceptional event. Probabilities here are outer probabilities. -/
theorem stopped_shell_tail {ι : Type*}
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P)
    (g : ι → X → ℝ) (upper width : ι → ℕ → X → ℝ) (J : ℕ)
    (initial : Finset (X → ℝ)) (increments : ℕ → Finset (X → ℝ))
    (cutoff variance confidence : ℕ → ℝ) (terminal moment y t : ℝ)
    (hg : ∀ k, Integrable (g k) P)
    (hui : ∀ k j, Integrable (upper k j) P)
    (hwm : ∀ k j, Measurable (width k j))
    (hwi : ∀ k j, Integrable (width k j) P)
    (hw2 : ∀ k j, Integrable (fun x => (width k j x)^2) P)
    (hupper : ∀ k j x, g k x ≤ upper k j x)
    (hwidth : ∀ k j x, upper k j x - g k x ≤ width k j x)
    (hb : ∀ j, 0 < cutoff j)
    (hv : ∀ j, 0 ≤ variance j) (hc : ∀ j, 0 < confidence j)
    (hterminal : ∀ k, (∫ x, width k J x ∂P) ≤ terminal)
    (hvariance : ∀ k j, (∫ x, (width k j x)^2 ∂P) ≤ variance j)
    (hinit : ∀ k, upper k 0 ∈ initial)
    (hinc : ∀ k j, j < J →
      (fun x => stoppedUpper (fun i => upper k i x) (fun i => width k i x) cutoff j -
        stoppedUpper (fun i => upper k i x) (fun i => width k i x) cutoff (j + 1)) ∈
          increments j)
    (hinitMom : ∀ f ∈ initial, Measurable f ∧ Integrable f P ∧
      Integrable (fun x => expRemainder |f x|) P ∧
      (∫ x, expRemainder |f x| ∂P) ≤ moment)
    (hincMom : ∀ j < J, ∀ f ∈ increments j, Measurable f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ cutoff j) ∧ (∫ x, (f x)^2 ∂P) ≤ variance j)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let budget j := 2 * Real.sqrt (n * variance j * confidence j) +
      2 * cutoff j * confidence j
    let threshold := y + (∑ j ∈ range J, budget j) +
      n * (terminal + ∑ j ∈ range J, variance j / cutoff j)
    Q.real {ω | ∃ k, threshold < centeredCount P (fun i => sample i ω) (g k)} ≤
      initial.card * Real.exp (-t * y + t^2 * (n * moment)) +
        ∑ j ∈ range J, (increments j).card * (2 * Real.exp (-confidence j)) := by
  classical
  dsimp only
  let score (f : X → ℝ) (ω : Ω) := centeredCount P (fun i => sample i ω) f
  let budget j := 2 * Real.sqrt (n * variance j * confidence j) +
    2 * cutoff j * confidence j
  let initialBad (f : X → ℝ) : Set Ω := {ω | y ≤ score f ω}
  let stepBad (j : ℕ) (f : X → ℝ) : Set Ω := {ω | budget j ≤ |score f ω|}
  let bad₀ := ⋃ f ∈ initial, initialBad f
  let badStep j := ⋃ f ∈ increments j, stepBad j f
  have hcover : {ω | ∃ k, y + (∑ j ∈ range J, budget j) +
      n * (terminal + ∑ j ∈ range J, variance j / cutoff j) < score (g k) ω} ⊆
      bad₀ ∪ ⋃ j ∈ range J, badStep j := by
    rintro ω ⟨k, hk⟩
    by_contra hout
    let step j : X → ℝ := fun x =>
      stoppedUpper (fun i => upper k i x) (fun i => width k i x) cutoff j -
        stoppedUpper (fun i => upper k i x) (fun i => width k i x) cutoff (j + 1)
    have hstart : score (upper k 0) ω ≤ y := by
      by_contra! h
      exact hout (Or.inl (Set.mem_iUnion₂.mpr ⟨_, hinit k, h.le⟩))
    have hsteps : -(∑ j ∈ range J, score (step j) ω) ≤ ∑ j ∈ range J, budget j := by
      rw [← sum_neg_distrib]
      apply sum_le_sum
      intro j hj
      have habs : |score (step j) ω| ≤ budget j := by
        by_contra! h
        exact hout (Or.inr (Set.mem_iUnion₂.mpr
          ⟨j, hj, Set.mem_iUnion₂.mpr ⟨_, hinc k j (mem_range.mp hj), h.le⟩⟩))
      exact (neg_le_abs _).trans habs
    have hrem : (∫ x, width k J x ∂P) +
        ∑ j ∈ range J, (∫ x, (width k j x)^2 ∂P) / cutoff j ≤
        terminal + ∑ j ∈ range J, variance j / cutoff j :=
      add_le_add (hterminal k) (sum_le_sum fun j _ =>
        div_le_div_of_nonneg_right (hvariance k j) (hb j).le)
    have hchain := centeredCount_le_stopped_chain P (upper k) (width k) cutoff
      (fun i => sample i ω) J (hg k) (hui k) (hwm k) (hwi k) (hw2 k)
      (hupper k) (hwidth k) hb
    change score (g k) ω ≤ score (upper k 0) ω - (∑ j ∈ range J, score (step j) ω) +
      n * ((∫ x, width k J x ∂P) + ∑ j ∈ range J, (∫ x, (width k j x)^2 ∂P) / cutoff j)
      at hchain
    linarith only [hk, hstart, hsteps, hchain,
      mul_le_mul_of_nonneg_left hrem (Nat.cast_nonneg (α := ℝ) n)]
  have h₀ : Q.real bad₀ ≤ initial.card * Real.exp (-t * y + t^2 * (n * moment)) := by
    refine (measureReal_biUnion_finset_le initial initialBad).trans ?_
    have hterm (f : X → ℝ) (hf : f ∈ initial) :
        Q.real (initialBad f) ≤ Real.exp (-t * y + t^2 * (n * moment)) := by
      obtain ⟨hfm, hfi, hfe, hfv⟩ := hinitMom f hf
      exact (initial_edge_tail hs hind hlaw hfm hfi hfe ht ht' y).trans
        (Real.exp_le_exp.mpr (add_le_add_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfv (by positivity))
            (sq_nonneg t)) _))
    simpa [nsmul_eq_mul] using sum_le_sum hterm
  have hstep (j : ℕ) (hj : j ∈ range J) :
      Q.real (badStep j) ≤ (increments j).card * (2 * Real.exp (-confidence j)) := by
    refine (measureReal_biUnion_finset_le (increments j) (stepBad j)).trans ?_
    have hterm (f : X → ℝ) (hf : f ∈ increments j) :
        Q.real (stepBad j f) ≤ 2 * Real.exp (-confidence j) := by
      obtain ⟨hfm, hfb, hfv⟩ := hincMom j (mem_range.mp hj) f hf
      exact bounded_increment_tail hs hind hlaw hfm (hb j) (hv j) (hc j) hfb hfv
    simpa [nsmul_eq_mul] using sum_le_sum hterm
  exact (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans
    (add_le_add h₀ ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum hstep))))

section Brackets

variable {ι : Type*}

private def nestedUpper (hi : ℕ → X → ℝ) : ℕ → X → ℝ
  | 0 => hi 0
  | j + 1 => fun x => min (nestedUpper hi j x) (hi (j + 1) x)

omit [MeasurableSpace X] in

private theorem nestedUpper_le (hi : ℕ → X → ℝ) (j : ℕ) (x : X) :
    nestedUpper hi j x ≤ hi j x := by
  cases j with
  | zero => exact le_rfl
  | succ => exact min_le_right _ _

omit [MeasurableSpace X] in

private theorem nestedUpper_congr {hi hi' : ℕ → X → ℝ} (j : ℕ)
    (h : ∀ i ≤ j, hi i = hi' i) : nestedUpper hi j = nestedUpper hi' j := by
  induction j with
  | zero => exact h 0 le_rfl
  | succ j ih =>
    simp only [nestedUpper, ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (j + 1) le_rfl]

private theorem stoppedUpper_congr {u u' w w' b : ℕ → ℝ} (j : ℕ)
    (hu : ∀ i ≤ j, u i = u' i) (hw : ∀ i < j, w i = w' i) :
    stoppedUpper u w b j = stoppedUpper u' w' b j := by
  classical
  induction j with
  | zero => exact hu 0 le_rfl
  | succ j ih =>
    have hactive : bracketActive w b (j + 1) ↔ bracketActive w' b (j + 1) := by
      unfold bracketActive
      exact forall_congr' fun i => forall_congr' fun hi => by rw [hw i hi]
    by_cases h : bracketActive w b (j + 1)
    · rw [stoppedUpper, stoppedUpper, if_pos h, if_pos (hactive.mp h), hu _ le_rfl]
    · rw [stoppedUpper, stoppedUpper, if_neg h, if_neg (fun h' => h (hactive.mpr h'))]
      exact ih (fun i hi => hu i (Nat.le_succ_of_le hi)) (fun i hi => hw i (by omega))

private theorem measurable_stopped {u w : ℕ → X → ℝ} (b : ℕ → ℝ)
    (hu : ∀ j, Measurable (u j)) (hw : ∀ j, Measurable (w j)) (j : ℕ) :
    Measurable (fun x => stoppedUpper (fun i => u i x) (fun i => w i x) b j) := by
  classical
  induction j with
  | zero => exact hu 0
  | succ j ih =>
    let good : Set X := {x | bracketActive (fun i => w i x) b (j + 1)}
    have hgood : MeasurableSet good := by
      rw [show good = ⋂ i : Fin (j + 1), {x | w i x ≤ b i} by
        ext x
        simp only [good, Set.mem_setOf_eq, bracketActive, Set.mem_iInter]
        exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩]
      exact MeasurableSet.iInter (fun i => measurableSet_le (hw i) measurable_const)
    change Measurable (good.piecewise (u (j + 1))
      (fun x => stoppedUpper (fun i => u i x) (fun i => w i x) b j))
    exact (hu (j + 1)).piecewise hgood ih

private theorem finite_image_of_codes {α β γ : Type*} [Fintype β] [Nonempty γ]
    (f : α → γ) (code : α → β) (h : f.FactorsThrough code) :
    ∃ s : Finset γ, (∀ y, y ∈ s ↔ ∃ x, f x = y) ∧ s.card ≤ Fintype.card β := by
  classical
  obtain ⟨decode, hd⟩ := (Function.factorsThrough_iff (f := code) f).1 h
  let s := (univ.image decode).filter (fun y => ∃ x, f x = y)
  refine ⟨s, ?_, (card_filter_le _ _).trans (card_image_le.trans_eq card_univ)⟩
  intro y
  simp only [s, mem_filter, mem_image, mem_univ, true_and, and_iff_right_iff_imp]
  rintro ⟨x, rfl⟩
  exact ⟨code x, (congrFun hd x).symm⟩

/-- The initial edge uses one bracket index. Each stopped increment uses the
prefix through the next level, giving a product bound on its candidate count. -/
theorem bracket_shell_tail
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P)
    (g : ι → X → ℝ) (size : ℕ → ℕ)
    (lo hi : (j : ℕ) → Fin (size j) → X → ℝ)
    (select : (k : ι) → (j : ℕ) → Fin (size j)) (J : ℕ)
    (cutoff variance confidence : ℕ → ℝ) (terminal moment y t : ℝ)
    (hg : ∀ k, Integrable (g k) P)
    (hhi : ∀ k j, Measurable (hi j (select k j)) ∧ Integrable (hi j (select k j)) P)
    (hlo : ∀ k j, Measurable (lo j (select k j)))
    (hwidths : ∀ k j, Integrable (hi j (select k j) - lo j (select k j)) P ∧
      Integrable (fun x => (hi j (select k j) x - lo j (select k j) x)^2) P)
    (hbracket : ∀ k j x, lo j (select k j) x ≤ g k x ∧ g k x ≤ hi j (select k j) x)
    (hb : ∀ j, 0 < cutoff j)
    (hv : ∀ j, 0 ≤ variance j) (hc : ∀ j, 0 < confidence j)
    (hterminal : ∀ k, (∫ x, hi J (select k J) x - lo J (select k J) x ∂P) ≤ terminal)
    (hvariance : ∀ k j, (∫ x, (hi j (select k j) x - lo j (select k j) x)^2 ∂P) ≤
      variance j)
    (hinitMom : ∀ k, Integrable (fun x => expRemainder |hi 0 (select k 0) x|) P ∧
      (∫ x, expRemainder |hi 0 (select k 0) x| ∂P) ≤ moment)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let budget j := 2 * Real.sqrt (n * variance j * confidence j) +
      2 * cutoff j * confidence j
    let threshold := y + (∑ j ∈ range J, budget j) +
      n * (terminal + ∑ j ∈ range J, variance j / cutoff j)
    Q.real {ω | ∃ k, threshold < centeredCount P (fun i => sample i ω) (g k)} ≤
      size 0 * Real.exp (-t * y + t^2 * (n * moment)) +
        ∑ j ∈ range J, (∏ i : Fin (j + 2), (size i : ℝ)) *
          (2 * Real.exp (-confidence j)) := by
  classical
  let raw k j := hi j (select k j)
  let u k := nestedUpper (raw k)
  let w k j := raw k j - lo j (select k j)
  let stop k j x := stoppedUpper (fun i => u k i x) (fun i => w k i x) cutoff j
  let step k j := fun x => stop k j x - stop k (j + 1) x
  have hu k j x : g k x ≤ u k j x := by
    induction j with
    | zero => exact (hbracket k 0 x).2
    | succ j ih => exact le_min ih (hbracket k (j + 1) x).2
  have huw k j x : u k j x - g k x ≤ w k j x :=
    sub_le_sub (nestedUpper_le (raw k) j x) (hbracket k j x).1
  have hum k j : Measurable (u k j) := by
    induction j with
    | zero => exact (hhi k 0).1
    | succ j ih => exact ih.min (hhi k (j + 1)).1
  have hui k j : Integrable (u k j) P := by
    induction j with
    | zero => exact (hhi k 0).2
    | succ j ih => exact ih.inf (hhi k (j + 1)).2
  have hwm k j : Measurable (w k j) := (hhi k j).1.sub (hlo k j)
  obtain ⟨initial, hinit, hcard₀⟩ := finite_image_of_codes
    (fun k => raw k 0) (fun k => select k 0) (fun _ _ h => by simp [raw, h])
  have hfin (j : ℕ) : ∃ s : Finset (X → ℝ), (∀ f, f ∈ s ↔ ∃ k, step k j = f) ∧
      s.card ≤ ∏ i : Fin (j + 2), size i := by
    let code (k : ι) (i : Fin (j + 2)) := select k i
    have hfactor : (fun k => step k j).FactorsThrough code := by
      intro k l h
      have hselect (i : ℕ) (hij : i < j + 2) : select k i = select l i :=
        congrFun h (⟨i, hij⟩ : Fin (j + 2))
      have hraw i (hij : i < j + 2) : raw k i = raw l i := by simp [raw, hselect i hij]
      have hstop (r : ℕ) (hr : r ≤ j + 1) (x : X) : stop k r x = stop l r x := by
        apply stoppedUpper_congr
        · intro i hi
          exact congrFun (nestedUpper_congr i (fun q hq => hraw q (by omega))) x
        · intro i hi
          simp [w, hraw i (by omega), hselect i (by omega)]
      funext x
      exact congrArg₂ (· - ·) (hstop j (by omega) x) (hstop (j + 1) le_rfl x)
    simpa only [Fintype.card_pi, Fintype.card_fin] using
      finite_image_of_codes (fun k => step k j) code hfactor
  choose increments hinc hcard using hfin
  have hincMom j (f : X → ℝ) (hf : f ∈ increments j) :
      Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ cutoff j) ∧
        (∫ x, (f x)^2 ∂P) ≤ variance j := by
    obtain ⟨k, rfl⟩ := (hinc j f).1 hf
    have hm : ∀ r, Measurable (stop k r) := measurable_stopped cutoff (hum k) (hwm k)
    have hpt (x : X) := stoppedUpper_increment (fun i => u k i x) (fun i => w k i x)
      cutoff j (fun l => hu k l x) (fun l => huw k l x) (fun _ => min_le_left _ _) (hb j).le
    have hsq (x : X) : (step k j x)^2 ≤ (w k j x)^2 :=
      pow_le_pow_left₀ (hpt x).1 (hpt x).2.2 2
    have hwi := (hwidths k j).2
    have hmeas : Measurable (step k j) := (hm j).sub (hm (j + 1))
    have hsi : Integrable (fun x => (step k j x)^2) P :=
      hwi.mono' (hmeas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq x)
    exact ⟨hmeas, fun x => ⟨(hpt x).1, (hpt x).2.1⟩,
      (integral_mono hsi hwi hsq).trans (hvariance k j)⟩
  have h := stopped_shell_tail hs hind hlaw g u w J initial increments cutoff variance
    confidence terminal moment y t hg hui hwm (fun k j => (hwidths k j).1)
    (fun k j => (hwidths k j).2) hu huw hb hv hc hterminal hvariance
    (fun k => (hinit _).2 ⟨k, rfl⟩) (fun k j _ => (hinc j _).2 ⟨k, rfl⟩)
    (fun f hf => by
      obtain ⟨k, rfl⟩ := (hinit f).1 hf
      exact ⟨(hhi k 0).1, (hhi k 0).2, hinitMom k⟩)
    (fun j _ => hincMom j) ht ht'
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)) ?_)
  · simpa using (show (initial.card : ℝ) ≤ Fintype.card (Fin (size 0)) by
      exact_mod_cast hcard₀)
  · apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard j) (by positivity)

end Brackets

end GW.LEANEMP2
