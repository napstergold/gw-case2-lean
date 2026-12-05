import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The one-sided stopped upper bracket chain for a localized likelihood shell. -/

open Finset MeasureTheory
open scoped BigOperators

namespace GW.LEANEMP

section Pointwise

variable (upper width cutoff : ℕ → ℝ)

/-- A point remains active at level `j` when all earlier widths pass their cutoffs. -/
def bracketActive (j : ℕ) : Prop := ∀ i < j, width i ≤ cutoff i

private theorem bracketActive_succ (j : ℕ) :
    bracketActive width cutoff (j + 1) ↔ bracketActive width cutoff j ∧ width j ≤ cutoff j := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h j (by omega)⟩
  · rintro ⟨h, hj⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · exact h i hlt
    · simpa [heq] using hj

/-- At the first oversized width, keep that level's upper edge and freeze the chain. -/
noncomputable def stoppedUpper (upper width cutoff : ℕ → ℝ) : ℕ → ℝ
  | 0 => upper 0
  | j + 1 => by
    classical exact if bracketActive width cutoff (j + 1) then upper (j + 1)
      else stoppedUpper upper width cutoff j

theorem stoppedUpper_eq_of_active {j : ℕ} (h : bracketActive width cutoff j) :
    stoppedUpper upper width cutoff j = upper j := by
  cases j with
  | zero => rfl
  | succ j => simp [stoppedUpper, h]

/-- Signed increments have a deterministic bound and retain the original width's variance. -/
theorem stoppedUpper_increment (j : ℕ) {f : ℝ}
    (hupper : ∀ j, f ≤ upper j) (hwidth : ∀ j, upper j - f ≤ width j)
    (hnest : ∀ j, upper (j + 1) ≤ upper j) (hcutoff : 0 ≤ cutoff j) :
    let step := stoppedUpper upper width cutoff j - stoppedUpper upper width cutoff (j + 1)
    0 ≤ step ∧ step ≤ cutoff j ∧ step ≤ width j := by
  classical
  dsimp
  by_cases ha : bracketActive width cutoff (j + 1)
  · obtain ⟨hj, hw⟩ := (bracketActive_succ width cutoff j).1 ha
    rw [stoppedUpper_eq_of_active upper width cutoff hj,
      stoppedUpper_eq_of_active upper width cutoff ha]
    have hstep : upper j - upper (j + 1) ≤ width j :=
      (sub_le_sub_left (hupper (j + 1)) _).trans (hwidth j)
    exact ⟨sub_nonneg.mpr (hnest j), hstep.trans hw, hstep⟩
  · rw [stoppedUpper, if_neg ha, sub_self]
    exact ⟨le_rfl, hcutoff, (sub_nonneg.mpr (hupper j)).trans (hwidth j)⟩

/-- The stopped upper edge dominates the function, and its bias is controlled
by the terminal width plus one quadratic oversize charge per earlier level. -/
theorem stoppedUpper_remainder (J : ℕ) {f : ℝ}
    (hupper : ∀ j, f ≤ upper j) (hwidth : ∀ j, upper j - f ≤ width j)
    (hcutoff : ∀ j, 0 < cutoff j) :
    0 ≤ stoppedUpper upper width cutoff J - f ∧
    stoppedUpper upper width cutoff J - f ≤
      width J + ∑ j ∈ range J, (width j)^2 / cutoff j := by
  classical
  have hwidth0 (j : ℕ) : 0 ≤ width j := (sub_nonneg.mpr (hupper j)).trans (hwidth j)
  have hnonneg (j : ℕ) : 0 ≤ ∑ i ∈ range j, (width i)^2 / cutoff i :=
    sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hcutoff i).le)
  have hcharge (j : ℕ) (hbig : cutoff j < width j) : width j ≤ (width j)^2 / cutoff j := by
    rw [le_div_iff₀ (hcutoff j), pow_two]
    exact mul_le_mul_of_nonneg_left hbig.le (hwidth0 j)
  have hinactive (j : ℕ) (h : ¬ bracketActive width cutoff j) :
      0 ≤ stoppedUpper upper width cutoff j - f ∧
      stoppedUpper upper width cutoff j - f ≤ ∑ i ∈ range j, (width i)^2 / cutoff i := by
    induction j with
    | zero => exact False.elim (h (by simp [bracketActive]))
    | succ j ih =>
      rw [stoppedUpper, if_neg h, sum_range_succ]
      by_cases hj : bracketActive width cutoff j
      · rw [stoppedUpper_eq_of_active upper width cutoff hj]
        have hbig : cutoff j < width j := lt_of_not_ge
          (fun hw => h ((bracketActive_succ width cutoff j).2 ⟨hj, hw⟩))
        exact ⟨sub_nonneg.mpr (hupper j),
          (hwidth j).trans ((hcharge j hbig).trans (le_add_of_nonneg_left (hnonneg j)))⟩
      · exact ⟨(ih hj).1, (ih hj).2.trans
          (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (hcutoff j).le))⟩
  by_cases hJ : bracketActive width cutoff J
  · rw [stoppedUpper_eq_of_active upper width cutoff hJ]
    exact ⟨sub_nonneg.mpr (hupper J), (hwidth J).trans (le_add_of_nonneg_right (hnonneg J))⟩
  · exact ⟨(hinactive J hJ).1, (hinactive J hJ).2.trans (le_add_of_nonneg_left (hwidth0 J))⟩

end Pointwise

section Empirical

variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) (u w : ℕ → X → ℝ) (b : ℕ → ℝ)

private theorem measurableSet_active (hmw : ∀ j, Measurable (w j)) (j : ℕ) :
    MeasurableSet {x | bracketActive (fun i => w i x) b j} := by
  induction j with
  | zero => simp [bracketActive]
  | succ j ih =>
    simp_rw [bracketActive_succ]
    exact ih.inter (measurableSet_le (hmw j) measurable_const)

private theorem integrable_stoppedUpper (hui : ∀ j, Integrable (u j) μ)
    (hmw : ∀ j, Measurable (w j)) (j : ℕ) :
    Integrable (fun x => stoppedUpper (fun i => u i x) (fun i => w i x) b j) μ := by
  classical
  induction j with
  | zero => exact hui 0
  | succ j ih =>
    change Integrable
      ({x | bracketActive (fun i => w i x) b (j + 1)}.piecewise (u (j + 1))
        (fun x => stoppedUpper (fun i => u i x) (fun i => w i x) b j)) μ
    exact Integrable.piecewise (measurableSet_active w b hmw (j + 1))
      (hui (j + 1)).integrableOn ih.integrableOn

/-- A finite empirical process with the normalization `n(Pₙ-P)`. -/
noncomputable def centeredCount {n : ℕ} (sample : Fin n → X) (f : X → ℝ) : ℝ :=
    (∑ i, f (sample i)) - (n : ℝ) * ∫ x, f x ∂μ

private theorem centeredCount_sub {n : ℕ} (sample : Fin n → X) {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    centeredCount μ sample (f - g) = centeredCount μ sample f - centeredCount μ sample g := by
  unfold centeredCount
  simp only [Pi.sub_apply, sum_sub_distrib, integral_sub hf hg]
  ring

/-- A pathwise one-sided reduction to its initial upper edge and bounded increments.
The deterministic remainder contains only terminal-width and oversize moments. -/
theorem centeredCount_le_stopped_chain {n : ℕ} (sample : Fin n → X) (J : ℕ) {f : X → ℝ}
    (hf : Integrable f μ) (hui : ∀ j, Integrable (u j) μ)
    (hmw : ∀ j, Measurable (w j)) (hwi : ∀ j, Integrable (w j) μ)
    (hw2i : ∀ j, Integrable (fun x => (w j x)^2) μ)
    (hupper : ∀ j x, f x ≤ u j x) (hwidth : ∀ j x, u j x - f x ≤ w j x)
    (hb : ∀ j, 0 < b j) :
    let upper (j : ℕ) (x : X) := stoppedUpper (fun i => u i x) (fun i => w i x) b j
    centeredCount μ sample f ≤ centeredCount μ sample (u 0) -
      (∑ j ∈ range J, centeredCount μ sample (upper j - upper (j + 1))) +
      (n : ℝ) * ((∫ x, w J x ∂μ) + ∑ j ∈ range J, (∫ x, (w j x)^2 ∂μ) / b j) := by
  let upper (j : ℕ) (x : X) := stoppedUpper (fun i => u i x) (fun i => w i x) b j
  change centeredCount μ sample f ≤ centeredCount μ sample (u 0) -
      (∑ j ∈ range J, centeredCount μ sample (upper j - upper (j + 1))) +
      (n : ℝ) * ((∫ x, w J x ∂μ) + ∑ j ∈ range J, (∫ x, (w j x)^2 ∂μ) / b j)
  have hu (j : ℕ) : Integrable (upper j) μ := integrable_stoppedUpper μ u w b hui hmw j
  have htel : centeredCount μ sample (upper J) = centeredCount μ sample (u 0) -
      ∑ j ∈ range J, centeredCount μ sample (upper j - upper (j + 1)) := by
    induction J with
    | zero => simp [upper, stoppedUpper]
    | succ J ih =>
      rw [sum_range_succ, centeredCount_sub μ sample (hu J) (hu (J + 1))]
      linarith only [ih]
  have hrem (x : X) := stoppedUpper_remainder (fun i => u i x) (fun i => w i x) b J
    (fun j => hupper j x) (fun j => hwidth j x) hb
  have hqui (j : ℕ) : Integrable (fun x => (w j x)^2 / b j) μ := (hw2i j).div_const _
  have hmean : (∫ x, upper J x - f x ∂μ) ≤
      (∫ x, w J x ∂μ) + ∑ j ∈ range J, (∫ x, (w j x)^2 ∂μ) / b j := by
    calc
      _ ≤ ∫ x, w J x + ∑ j ∈ range J, (w j x)^2 / b j ∂μ :=
        integral_mono ((hu J).sub hf)
          ((hwi J).add (integrable_finset_sum (range J) fun j _ => hqui j))
          (fun x => (hrem x).2)
      _ = _ := by
        rw [integral_add (hwi J) (integrable_finset_sum (range J) fun j _ => hqui j),
          integral_finset_sum (range J) (fun j _ => hqui j)]
        simp only [integral_div]
  have hsample : ∑ i, f (sample i) ≤ ∑ i, upper J (sample i) :=
    sum_le_sum (fun i _ => sub_nonneg.mp (hrem (sample i)).1)
  have hmult := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg (α := ℝ) n)
  rw [integral_sub (hu J) hf] at hmult
  rw [← htel]
  unfold centeredCount
  linarith only [hsample, hmult]

end Empirical

end GW.LEANEMP
