import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Occupied cells in mixed interval-censoring schedules

A stratum with index `n` has `n + 1` visits and `n + 2` cells.
The two tails and the middle cells have separate marks.
-/

open scoped BigOperators

namespace GW.LEANMIX

abbrev Schedule (n : ℕ) :=
  {v : Fin (n + 1) → ℝ // StrictMono v ∧ ∀ i, v i ∈ Set.Ioo (0 : ℝ) 1}

abbrev Cell := ℝ ⊕ ((ℝ × ℝ) ⊕ ℝ)

def ValidCDF (F : ℝ → ℝ) : Prop :=
  Monotone F ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1, F x ∈ Set.Icc (0 : ℝ) 1

theorem validCDF_id : ValidCDF id := ⟨monotone_id, fun _ hx => ⟨hx.1.le, hx.2.le⟩⟩

def occupied {n : ℕ} (v : Schedule n) : Fin (n + 2) → Cell :=
  Fin.cases (.inl (v.val 0)) <|
    Fin.lastCases (.inr (.inr (v.val (Fin.last n)))) <|
      fun j => .inr (.inl (v.val j.castSucc, v.val j.succ))

@[simp] theorem occupied_zero {n : ℕ} (v : Schedule n) :
    occupied v 0 = .inl (v.val 0) := rfl

@[simp] theorem occupied_last {n : ℕ} (v : Schedule n) :
    occupied v (Fin.last n).succ = .inr (.inr (v.val (Fin.last n))) := by
  rw [occupied, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem occupied_middle {n : ℕ} (v : Schedule n) (j : Fin n) :
    occupied v j.castSucc.succ = .inr (.inl (v.val j.castSucc, v.val j.succ)) := by
  simp [occupied]

def cellMass (F : ℝ → ℝ) : Cell → ℝ
  | .inl x => F x
  | .inr (.inl (x, y)) => F y - F x
  | .inr (.inr y) => 1 - F y

theorem measurable_occupied {n : ℕ} (i : Fin (n + 2)) :
    Measurable (fun v : Schedule n => occupied v i) := by
  have h (j : Fin (n + 1)) : Measurable (fun v : Schedule n => v.val j) :=
    (measurable_pi_apply j).comp measurable_subtype_coe
  induction i using Fin.cases with
  | zero => exact measurable_inl.comp (h 0)
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      rw [show (fun v : Schedule n => occupied v (Fin.last n).succ) =
        (fun v => (Sum.inr (Sum.inr (v.val (Fin.last n))) : Cell)) by
          funext v; exact occupied_last v]
      exact measurable_inr.comp (measurable_inr.comp (h (Fin.last n)))
    | cast j =>
      rw [show (fun v : Schedule n => occupied v j.castSucc.succ) =
        (fun v => (Sum.inr (Sum.inl (v.val j.castSucc, v.val j.succ)) : Cell)) by
          funext v; exact occupied_middle v j]
      exact measurable_inr.comp (measurable_inl.comp ((h j.castSucc).prodMk (h j.succ)))

theorem measurable_cellMass {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable (cellMass F) :=
  hF.sumElim <| ((hF.comp measurable_snd).sub (hF.comp measurable_fst)).sumElim
    (measurable_const.sub hF)

private def boundary {n : ℕ} (F : ℝ → ℝ) (v : Schedule n) : ℕ → ℝ
  | 0 => 0
  | j + 1 => if hj : j < n + 1 then F (v.val ⟨j, hj⟩) else 1

private theorem mass_eq_boundary {n : ℕ} (F : ℝ → ℝ) (v : Schedule n)
    (i : Fin (n + 2)) :
    cellMass F (occupied v i) = boundary F v (i.val + 1) - boundary F v i.val := by
  induction i using Fin.cases with
  | zero => simp [occupied, cellMass, boundary]
  | succ j =>
    induction j using Fin.lastCases with
    | last => rw [occupied_last]; simp [cellMass, boundary, Fin.last]
    | cast j =>
      rw [occupied_middle]
      have hj := j.isLt
      simp [cellMass, boundary, show j.val + 1 < n + 1 by omega,
        show j.val < n + 1 by omega, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]

theorem cellMass_nonneg {F : ℝ → ℝ} (hF : ValidCDF F)
    {n : ℕ} (v : Schedule n) (i : Fin (n + 2)) :
    0 ≤ cellMass F (occupied v i) := by
  induction i using Fin.cases with
  | zero => exact (hF.2 _ (v.property.2 _)).1
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      rw [occupied_last]
      exact sub_nonneg.mpr (hF.2 _ (v.property.2 _)).2
    | cast j =>
      rw [occupied_middle]
      apply sub_nonneg.mpr (hF.1 (v.property.1.monotone _))
      exact Nat.le_succ _

private theorem sum_prefix_boundary {n : ℕ} (F : ℝ → ℝ) (v : Schedule n)
    (k : ℕ) (hk : k ≤ n + 2) :
    ∑ i : Fin k, cellMass F (occupied v (i.castLE hk)) = boundary F v k := by
  induction k with
  | zero => simp [boundary]
  | succ k ih =>
    have hkle : k ≤ n + 2 := by omega
    rw [Fin.sum_univ_castSucc]
    have hprefix : (∑ i : Fin k, cellMass F (occupied v ((i.castSucc).castLE hk))) =
        boundary F v k := ih hkle
    rw [hprefix, mass_eq_boundary]
    change boundary F v k + (boundary F v (k + 1) - boundary F v k) = _
    abel

theorem sum_cellMass {n : ℕ} (F : ℝ → ℝ) (v : Schedule n) :
    ∑ i : Fin (n + 2), cellMass F (occupied v i) = 1 := by
  simpa [boundary] using sum_prefix_boundary F v (n + 2) le_rfl

theorem sum_prefix_cellMass {n : ℕ} (F : ℝ → ℝ) (v : Schedule n)
    (j : Fin (n + 1)) :
    ∑ i : Fin (j.val + 1), cellMass F (occupied v (i.castLE (by omega))) = F (v.val j) := by
  simpa [boundary, j.isLt] using sum_prefix_boundary F v (j.val + 1) (by omega)

end GW.LEANMIX
