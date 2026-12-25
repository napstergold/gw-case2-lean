import GW.LEANFULLB.Interpolation
import GW.P2_CR_NEG.Selection

/-! Agreement at occupied tail coordinates and between equal tail anchors. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace GW.LEANFULLB

open LEANMIX (Cell cellMass reducedLikelihood)

private theorem isCDF_midpoint {F G : ℝ → ℝ} (hF : IsCDF F) (hG : IsCDF G) :
    IsCDF (fun t => (F t + G t) / 2) := by
  obtain ⟨ν, _, rfl⟩ := hF
  obtain ⟨ι, _, rfl⟩ := hG
  let H : StieltjesFunction :=
    ⟨fun t => (cdf ν t + cdf ι t) / 2,
      fun _ _ h => div_le_div_of_nonneg_right
        (add_le_add (monotone_cdf ν h) (monotone_cdf ι h)) (by norm_num),
      fun t => ((cdf ν).right_continuous t |>.add ((cdf ι).right_continuous t)).div_const 2⟩
  have hbot : Tendsto H atBot (𝓝 0) := by
    simpa [H] using ((tendsto_cdf_atBot ν).add (tendsto_cdf_atBot ι)).div_const 2
  have htop : Tendsto H atTop (𝓝 1) := by
    convert ((tendsto_cdf_atTop ν).add (tendsto_cdf_atTop ι)).div_const 2 using 1
    norm_num
  exact ⟨H.measure, ⟨by rw [H.measure_univ hbot htop, sub_zero, ENNReal.ofReal_one]⟩,
    congrArg (fun K : StieltjesFunction => (K : ℝ → ℝ))
      (cdf_measure_stieltjesFunction H hbot htop).symm⟩

/-- With positive occupied probabilities, strict concavity fixes every
observed cell probability, including the levels at the occupied tails. -/
theorem maximizingCDFs_agree_cellMass {n : ℕ} {row : Rows Cell n}
    {F G : ℝ → ℝ} (hF : F ∈ maximizingCDFs row) (hG : G ∈ maximizingCDFs row)
    (hp : ∀ i, 0 < cellMass F (row i)) (hq : ∀ i, 0 < cellMass G (row i)) :
    ∀ i, cellMass F (row i) = cellMass G (row i) := by
  have hmid (c : Cell) : cellMass (fun t => (F t + G t) / 2) c =
      (cellMass F c + cellMass G c) / 2 := by
    rcases c with t | ⟨t,u⟩ | u <;> simp only [cellMass] <;> ring
  have heq := le_antisymm (hG.2 F hF.1) (hF.2 G hG.1)
  have hmax := hF.2 _ (isCDF_midpoint hF.1 hG.1)
  have hpositive (i : Fin n) : 0 < (cellMass F (row i) + cellMass G (row i)) / 2 :=
    div_pos (add_pos (hp i) (hq i)) (by norm_num)
  simp only [reducedLikelihood, hmid] at heq hmax
  have hlogeq := congrArg Real.log heq
  have hlogmax := Real.log_le_log (Finset.prod_pos fun i _ => hpositive i) hmax
  rw [Real.log_prod _ _ (fun i _ => (hp i).ne'),
    Real.log_prod _ _ (fun i _ => (hq i).ne')] at hlogeq
  rw [Real.log_prod _ _ (fun i _ => (hpositive i).ne'),
    Real.log_prod _ _ (fun i _ => (hp i).ne')] at hlogmax
  exact congrFun (GW.P2_CR_NEG.occupied_probabilities_agree hp hq hlogeq hlogmax)

private theorem maximizingCDFs_mass_pos {n : ℕ} {row : Rows Cell n} {F : ℝ → ℝ}
    (hF : F ∈ maximizingCDFs row)
    (hrow : ∀ i, 0 < cellMass id (row i))
    (hend : ∀ i, (cellEndpoints (row i) : Set ℝ) ⊆ Ioo 0 1) :
    ∀ i, 0 < cellMass F (row i) := by
  have hcomp := (maximizingCDFs_iff_monotone_competitors row zero_lt_one hend hF.1).mp hF
    id monotone_id (fun _ hx => Ioo_subset_Icc_self hx)
  have hprod : 0 < reducedLikelihood row F :=
    (Finset.prod_pos (fun i _ => hrow i)).trans_le hcomp
  obtain ⟨ν, _, rfl⟩ := hF.1
  intro i
  have hnonneg (j : Fin n) : 0 ≤ cellMass (cdf ν) (row j) := by
    have hj := hrow j
    rcases hcell : row j with t | ⟨t,u⟩ | u
    · exact cdf_nonneg _ _
    · rw [hcell] at hj
      exact sub_nonneg.mpr (monotone_cdf ν (sub_pos.mp hj).le)
    · exact sub_nonneg.mpr (cdf_le_one _ _)
  refine lt_of_le_of_ne (hnonneg i) fun hzero => hprod.ne' ?_
  exact Finset.prod_eq_zero (Finset.mem_univ i) hzero.symm

/-- Agreement at the target follows if one maximizing fit has equal
values at two occupied tail coordinates bracketing the target. -/
theorem maximizingCDFs_agree_between_tails {n : ℕ} {row : Rows Cell n}
    (hrow : ∀ i, 0 < cellMass id (row i))
    (hend : ∀ i, (cellEndpoints (row i) : Set ℝ) ⊆ Ioo 0 1)
    {u y v : ℝ} (huy : u ≤ y) (hyv : y ≤ v)
    (hu : ∃ i, row i = .inl u ∨ row i = .inr (.inr u))
    (hv : ∃ i, row i = .inl v ∨ row i = .inr (.inr v))
    {F : ℝ → ℝ} (hF : F ∈ maximizingCDFs row) (hflat : F u = F v) :
    ∀ G ∈ maximizingCDFs row, G y = F y := by
  intro G hG
  have hmass := maximizingCDFs_agree_cellMass hF hG
    (maximizingCDFs_mass_pos hF hrow hend) (maximizingCDFs_mass_pos hG hrow hend)
  have hagree (z : ℝ) (hz : ∃ i, row i = .inl z ∨ row i = .inr (.inr z)) : F z = G z := by
    obtain ⟨i, hi | hi⟩ := hz
    · simpa [hi, cellMass] using hmass i
    · have h := hmass i
      rw [hi] at h
      change 1 - F z = 1 - G z at h
      linarith
  have hmono : ∀ H ∈ maximizingCDFs row, Monotone H := by
    intro H hH
    obtain ⟨ν, _, rfl⟩ := hH.1
    exact monotone_cdf ν
  have hdiff := GW.P2_CR_NEG.abs_sub_le_anchor_increment
    (hmono F hF) (hmono G hG) huy hyv (hagree u hu) (hagree v hv)
  rw [← hflat, sub_self, abs_nonpos_iff, sub_eq_zero] at hdiff
  exact hdiff.symm

#print axioms maximizingCDFs_agree_cellMass
#print axioms maximizingCDFs_agree_between_tails

end GW.LEANFULLB
