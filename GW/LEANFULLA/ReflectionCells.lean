import GW.LEANFULLA.Fitting
import GW.LEANJ5B.Reflection
import GW.LEANFBALL.FittingBalls

/-! Reflecting the complete mixed experiment preserves its occupied-cell likelihood. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANH4 (reflectFit reflectSample)
open private map_withDensity_comp from GW.LEANMIX.Reduction

/-- Reflect the visit coordinates of a marked cell and exchange the two tails. -/
def reflectCell : Cell → Cell :=
  Sum.elim (fun t => .inr (.inr (1-t)))
    (Sum.elim (fun p => .inr (.inl (1-p.2,1-p.1))) (fun t => .inl (1-t)))

theorem measurable_reflectCell : Measurable reflectCell := by
  have h : Measurable (fun t : ℝ => 1-t) := measurable_const.sub measurable_id
  exact (measurable_inr.comp (measurable_inr.comp h)).sumElim
    ((measurable_inr.comp (measurable_inl.comp
      ((h.comp measurable_snd).prodMk (h.comp measurable_fst)))).sumElim (measurable_inl.comp h))

/-- The likelihood has the same cell mass at the reflected levels for each mark. -/
theorem cellMass_reflectCell (F : ℝ → ℝ) (c : Cell) :
    cellMass (reflectFit F) (reflectCell c) = cellMass F c := by
  rcases c with t | (⟨t,u⟩ | u) <;> simp [reflectCell,reflectFit,cellMass]

/-- Reverse any finite schedule about the midpoint of the unit interval. -/
def reflectMixedSchedule {m : ℕ} (v : Schedule m) : Schedule m :=
  ⟨fun j => 1-v.val j.rev,
    fun _ _ hij => sub_lt_sub_left (v.property.1 (Fin.rev_lt_rev.mpr hij)) 1,
    fun j => ⟨sub_pos.mpr (v.property.2 j.rev).2, sub_lt_self _ (v.property.2 j.rev).1⟩⟩

theorem measurable_reflectMixedSchedule (m : ℕ) :
    Measurable (@reflectMixedSchedule m) := by
  apply Measurable.subtype_mk
  exact measurable_pi_lambda _ fun j => measurable_const.sub (measurable_visit j.rev)

/-- The reversed cell rank selects exactly the reflection of the original
occupied cell, including schedules with one visit. -/
theorem occupied_reflectMixedSchedule {m : ℕ} (v : Schedule m) (i : Fin (m+2)) :
    occupied (reflectMixedSchedule v) i.rev = reflectCell (occupied v i) := by
  induction i using Fin.cases with
  | zero =>
    rw [Fin.rev_zero, ← Fin.succ_last, occupied_last, occupied_zero]
    simp only [reflectCell, Sum.elim_inl, reflectMixedSchedule, Fin.rev_last]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.rev_last, occupied_zero, ← Fin.succ_last, occupied_last]
      simp only [reflectCell, Sum.elim_inr, reflectMixedSchedule, Fin.rev_zero]
    | cast i =>
      rw [Fin.rev_succ, Fin.rev_castSucc, ← Fin.succ_castSucc, occupied_middle, occupied_middle]
      simp only [reflectCell, Sum.elim_inr, Sum.elim_inl, reflectMixedSchedule,
        Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]

/-- A two-visit representative can be reflected before or after reducing
to its occupied cells. The unused tail endpoint still has no effect. -/
theorem reduce_reflectSample {n : ℕ} (row : LEANG1.Sample n) :
    LEANG1.reduce ∘ reflectSample row = reflectCell ∘ LEANG1.reduce ∘ row := by
  funext i
  exact occupied_reflectMixedSchedule (row i).1 (row i).2

def reflectMixedDesign (μ : Design) : Design :=
  fun m => (μ m).map reflectMixedSchedule

/-- Reflection pushes each stratum's base to the base of the reversed
schedule. The finite sum runs over the same marks in reverse order. -/
theorem cellBase_reflectMixedDesign (μ : Design) :
    (cellBase μ).map reflectCell = cellBase (reflectMixedDesign μ) := by
  unfold cellBase
  rw [Measure.map_sum measurable_reflectCell.aemeasurable]
  congr 1
  funext m
  rw [← Measure.mapₗ_apply_of_measurable measurable_reflectCell, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable measurable_reflectCell]
  let N (i : Fin (m+2)) := (reflectMixedDesign μ m).map (fun v => occupied v i)
  calc
    _ = ∑ i : Fin (m+2), N i.rev := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [N,reflectMixedDesign]
      rw [Measure.map_map measurable_reflectCell (measurable_occupied i),
        Measure.map_map (measurable_occupied i.rev) (measurable_reflectMixedSchedule m)]
      congr 1
      funext v
      exact (occupied_reflectMixedSchedule v i).symm
    _ = ∑ i : Fin (m+2), N i := Equiv.sum_comp Fin.revPerm N

/-- The true cell density is invariant under reflection of the quantile
coordinates and the mark. -/
theorem cellLaw_reflectMixedDesign (μ : Design) :
    (cellLaw μ).map reflectCell = cellLaw (reflectMixedDesign μ) := by
  simp only [cellLaw, withDensity_eq_occupied]
  let p : Cell → ℝ≥0∞ := fun c => ENNReal.ofReal (cellMass id c)
  have htruth : reflectFit id = id := by funext x; simp [reflectFit]
  have hp : Measurable p := (measurable_cellMass measurable_id).ennreal_ofReal
  have hcomp : p ∘ reflectCell = p := by
    funext c
    have h := cellMass_reflectCell id c
    rw [htruth] at h
    exact congrArg ENNReal.ofReal h
  change ((cellBase μ).withDensity p).map reflectCell = (cellBase (reflectMixedDesign μ)).withDensity p
  rw [← cellBase_reflectMixedDesign, ← map_withDensity_comp _ measurable_reflectCell hp, hcomp]

/-- Reflecting the occupied row gives the iid sample under the reflected
mixed design, allowing exceptions to be pulled back to the original row. -/
theorem cellSampleLaw_reflectMixedDesign (μ : Design) [IsProbabilityMeasure (cellLaw μ)] (n : ℕ) :
    (cellSampleLaw μ n).map (fun row : CellSample n => reflectCell ∘ row) =
      cellSampleLaw (reflectMixedDesign μ) n := by
  letI : IsProbabilityMeasure (cellLaw (reflectMixedDesign μ)) := by
    rw [← cellLaw_reflectMixedDesign]
    exact isProbabilityMeasure_map measurable_reflectCell.aemeasurable
  exact (measurePreserving_pi (fun _ : Fin n => cellLaw μ)
    (fun _ => cellLaw (reflectMixedDesign μ))
    (fun _ => ⟨measurable_reflectCell,cellLaw_reflectMixedDesign μ⟩)).map_eq

/-- Visits retain their multiplicities under reflection, even for schedules
of unbounded length. -/
theorem visitMeasure_reflectMixedDesign (μ : Design) :
    (visitMeasure μ).map (fun x : ℝ => 1-x) = visitMeasure (reflectMixedDesign μ) := by
  let R : ℝ → ℝ := fun x => 1-x
  have hR : Measurable R := measurable_const.sub measurable_id
  change (visitMeasure μ).map R = _
  unfold visitMeasure
  rw [Measure.map_sum hR.aemeasurable]
  congr 1
  funext m
  rw [← Measure.mapₗ_apply_of_measurable hR, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable hR]
  let N (i : Fin (m+1)) := (reflectMixedDesign μ m).map (fun v => v.val i)
  calc
    _ = ∑ i : Fin (m+1), N i.rev := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [N,reflectMixedDesign]
      rw [Measure.map_map hR (measurable_visit i),
        Measure.map_map (measurable_visit i.rev) (measurable_reflectMixedSchedule m)]
      congr 1
      funext v
      simp [R,reflectMixedSchedule]
    _ = ∑ i : Fin (m+1), N i := Equiv.sum_comp Fin.revPerm N

/-- The mixed weighted fitting radius is invariant under reflection of
both the fit and the design. -/
theorem mixed_weightedError_reflect (μ : Design) {F : ℝ → ℝ} (hF : Measurable F) :
    LEANFBALL.weightedError (reflectMixedDesign μ) (reflectFit F) =
      LEANFBALL.weightedError μ F := by
  unfold LEANFBALL.weightedError
  congr 2
  unfold LEANFBALL.weightedErrorSq
  have hR : Measurable (fun x : ℝ => 1-x) := measurable_const.sub measurable_id
  have hh : Measurable (reflectFit F) := measurable_const.sub (hF.comp hR)
  have hg : Measurable (sqError (reflectFit F) id) :=
    ((hh.sub measurable_id).pow_const 2).ennreal_ofReal
  rw [rowMeasure_eq, rowMeasure_eq, ← visitMeasure_reflectMixedDesign, ← Measure.map_smul,
    lintegral_map hg hR]
  apply lintegral_congr
  intro u
  unfold sqError reflectFit
  congr 1
  simp only [id_eq,sub_sub_cancel]
  ring

#print axioms measurable_reflectCell
#print axioms cellMass_reflectCell
#print axioms measurable_reflectMixedSchedule
#print axioms occupied_reflectMixedSchedule
#print axioms reduce_reflectSample
#print axioms cellBase_reflectMixedDesign
#print axioms cellLaw_reflectMixedDesign
#print axioms cellSampleLaw_reflectMixedDesign
#print axioms visitMeasure_reflectMixedDesign
#print axioms mixed_weightedError_reflect

end GW.LEANFULLA
