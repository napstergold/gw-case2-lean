import GW.LEANFULLB.CountCoupling
import GW.LEANFULLB.FixedCount
import GW.LEANFULLB.BandBernstein
import GW.KMONL_5B.Moments
import GW.BT3L_GAUSS.Gaussian

/-! Both cutoff sums can be compared on the common sample. Each score
envelope used for that comparison is evaluated on an iid band. -/

open Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GW.LEANFULLB

open GW.KMONL_5B (markSum)
open GW.BT3L_GAUSS (map_eval_pi iIndepFun_eval_pi)
open private map_iid_restrict measurable_common_fun from GW.LEANFULLB.CountCoupling

variable {α : Type*} [MeasurableSpace α]

private def bandIndex (lo hi : ℕ) : Fin (hi-lo) ↪ Fin hi where
  toFun i := ⟨lo + i, by omega⟩
  inj' := by
    intro i j he
    apply Fin.ext
    have h := congrArg Fin.val he
    exact Nat.add_left_cancel h

def commonBand {lo hi : ℕ} (w : CommonRows α hi) (i : Fin (hi-lo)) : α :=
  commonFixedRow w (bandIndex lo hi i)

private theorem measurable_commonBand (lo hi : ℕ) :
    Measurable (@commonBand α lo hi) :=
  measurable_common_fun fun m => measurable_pi_lambda _ fun i =>
    measurable_pi_apply (Fin.castLE (le_max_left hi m) (bandIndex lo hi i))

/-- The entire fixed band has the iid law, without conditioning it on
the event used to choose a successful Poisson window. -/
theorem common_band_law (P : Measure α) [IsProbabilityMeasure P]
    (rate : ℝ≥0) (lo hi : ℕ) :
    (commonCountLaw P rate hi).map (@commonBand α lo hi) = Measure.pi (fun _ : Fin (hi-lo) => P) := by
  have hf : Measurable (@commonFixedRow α hi) := measurable_common_fun fun m =>
    measurable_pi_lambda _ fun i => measurable_pi_apply (Fin.castLE (le_max_left hi m) i)
  have he : Measurable (fun (x : Fin hi → α) (i : Fin (hi-lo)) => x (bandIndex lo hi i)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  change (commonCountLaw P rate hi).map ((fun x i => x (bandIndex lo hi i)) ∘ commonFixedRow) = _
  rw [← Measure.map_map he hf, (commonCountLaw_marginals P rate hi).1, map_iid_restrict]

omit [MeasurableSpace α] in
/-- A single band controls the change simultaneously in all directions
dominated by its recordwise envelope, with a common centering. -/
theorem common_band_score_error {lo hi n : ℕ} (hn₀ : lo ≤ n) (hn₁ : n ≤ hi)
    (w : CommonRows α hi) (hN₀ : lo ≤ w.1) (hN₁ : w.1 ≤ hi)
    {f g : α → ℝ} (hEnv : ∀ i : Fin (hi-lo), |f (commonBand (lo := lo) w i)| ≤ g (commonBand (lo := lo) w i))
    (m : ℝ) :
    |((∑ i : Fin n, f (commonFixedRow w (Fin.castLE hn₁ i))) - m) -
        (markSum f (commonPoissonRow w) - m)| ≤ ∑ i : Fin (hi-lo), g (commonBand (lo := lo) w i) := by
  let f' (i : ℕ) := if hi' : i < hi then f (commonFixedRow w ⟨i, hi'⟩) else 0
  let g' (i : ℕ) := if hi' : i < hi then g (commonFixedRow w ⟨i, hi'⟩) else 0
  have hbound : ∀ i ∈ Ico lo hi, |f' i| ≤ g' i := by
    intro i hi'
    obtain ⟨hil, hih⟩ := mem_Ico.mp hi'
    have hindex : i-lo < hi-lo := by omega
    have hv : lo + (i-lo) = i := Nat.add_sub_of_le hil
    have h := hEnv ⟨i-lo, hindex⟩
    simp only [f', g', dif_pos hih]
    have heq : bandIndex lo hi ⟨i-lo, hindex⟩ = ⟨i, hih⟩ := Fin.ext hv
    simpa only [commonBand, heq] using h
  have hfixed : (∑ i ∈ range n, f' i) = ∑ i : Fin n, f (commonFixedRow w (Fin.castLE hn₁ i)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => dif_pos (i.isLt.trans_le hn₁)
  have hpois : (∑ i ∈ range w.1, f' i) = markSum f (commonPoissonRow w) := by
    rw [← Fin.sum_univ_eq_sum_range]
    unfold markSum
    refine sum_congr rfl fun i _ => ?_
    rw [show f' i = f (commonFixedRow w (Fin.castLE hN₁ i)) from dif_pos (i.isLt.trans_le hN₁)]
    exact congrArg f (commonCountLaw_shared_record w (i.isLt.trans_le hN₁) i.isLt)
  have hband : (∑ i ∈ Ico lo hi, g' i) = ∑ i : Fin (hi-lo), g (commonBand (lo := lo) w i) := by
    rw [sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    have hi' : lo + (i : ℕ) < hi := (bandIndex lo hi i).isLt
    simp only [commonBand, g', dif_pos hi', Nat.add_comm (i : ℕ) lo]
    rfl
  simpa only [hfixed, hpois, hband] using fixed_count_band_score_error hn₀ hn₁ hN₀ hN₁ hbound m

/-- A bounded envelope with small total mean exceeds the deterministic
band budget with an exponentially small probability. -/
theorem common_band_weight_tail (P : Measure α) [IsProbabilityMeasure P]
    (rate : ℝ≥0) (lo hi : ℕ) {g : α → ℝ} (hg : Measurable g)
    {B t : ℝ} (hB : 0 < B) (ht : 0 < t) (hbound : ∀ x, g x ∈ Set.Icc 0 B)
    (hmean : ((hi-lo : ℕ) : ℝ) * (∫ x, g x ∂P) ≤ t / 2) :
    commonCountLaw P rate hi {w | t ≤ ∑ i : Fin (hi-lo), g (commonBand (lo := lo) w i)} ≤
      ENNReal.ofReal (Real.exp (-t / (12 * B))) := by
  let D := Measure.pi (fun _ : Fin (hi-lo) => P)
  let Y (i : Fin (hi-lo)) (r : Fin (hi-lo) → α) := g (r i)
  have hY (i : Fin (hi-lo)) : Measurable (Y i) := hg.comp (measurable_pi_apply i)
  have hYi : iIndepFun Y D :=
    (iIndepFun_eval_pi (fun _ : Fin (hi-lo) => P)).comp (g := fun _ => g) (fun _ => hg)
  have hEY (i : Fin (hi-lo)) : (∫ r, Y i r ∂D) = ∫ x, g x ∂P := by
    change (∫ r, g (r i) ∂D) = _
    rw [← integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]
    exact congrArg (fun Q => ∫ x, g x ∂Q) (map_eval_pi _ i)
  have hm : (∑ i, ∫ r, Y i r ∂D) ≤ t / 2 := by
    simpa [hEY, nsmul_eq_mul] using hmean
  have h := iid_band_weight_tail univ hY hYi hB ht (fun i _ r => hbound (r i)) hm
  let S : Set (Fin (hi-lo) → α) := {r | t ≤ ∑ i, Y i r}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (Finset.measurable_sum _ (fun i _ => hY i))
  change commonCountLaw P rate hi (commonBand ⁻¹' S) ≤ _
  rw [← Measure.map_apply (measurable_commonBand lo hi) hS, common_band_law]
  rw [← ENNReal.ofReal_toReal (measure_ne_top D S)]
  exact ENNReal.ofReal_le_ofReal h

#print axioms common_band_law
#print axioms common_band_score_error
#print axioms common_band_weight_tail

end GW.LEANFULLB
