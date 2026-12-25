import GW.LEANFULLC.CombReturnComparison

/-! The (S10.9) bound with the three rational suprema from the paper. -/

open MeasureTheory Set

namespace GW.LEANFULLC

noncomputable section

def combReturnCut (D : CombDesign) (i : Fin 3) {ι : Type*}
    (J : Finset ι) (T U : ι → ℝ) (middle : ι → Bool) (q : ℚ) : ℝ :=
  ∑ j ∈ J, ((if middle j then (Iic (q : ℝ)).indicator (fun _ => 1) (T j) else 0) -
    (∫ x in Iic (q : ℝ), D.peakAt i x*(U j-x) ∂combCoreLaw i)/combNonLeftMass D i)

def combReturnDiscrepancy (D : CombDesign) (i : Fin 3) {ι : Type*}
    (J : Finset ι) (T U : ι → ℝ) (middle : ι → Bool) : ℝ :=
  ⨆ q : ℚ, |combReturnCut D i J T U middle q|

private theorem comb_return_cut_bound {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {ι : Type*} (J : Finset ι) (T U : ι → ℝ) (middle : ι → Bool)
    (hU : ∀ j ∈ J, U j ∈ Icc (78/100 : ℝ) (869/1000)) (q : ℚ) :
    |combReturnCut D i J T U middle q| ≤ (J.card : ℝ) := by
  letI := comb_non_left_first_probability h i
  unfold combReturnCut
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← mul_one (J.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j hj
  rw [← comb_middle_first_halfline h i (hU j hj)]
  let a : ℝ := if middle j then (Iic (q : ℝ)).indicator (fun _ => 1) (T j) else 0
  have ha : a ∈ Icc 0 1 := by
    dsimp [a]
    split_ifs with hm
    · by_cases hq : T j ∈ Iic (q : ℝ) <;> simp [hq]
    · simp
  have ht : combMiddleFirst D i (U j) (Iic (q : ℝ)) ≤ 1 :=
    ((comb_middle_first_le h i (hU j hj)) _).trans (by
      simpa using (measure_mono (μ := combNonLeftFirst D i) (subset_univ (Iic (q : ℝ)))))
  have hb : (combMiddleFirst D i (U j)).real (Iic (q : ℝ)) ≤ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) ht
  have hz : 0 ≤ (combMiddleFirst D i (U j)).real (Iic (q : ℝ)) := measureReal_nonneg
  change |a - (combMiddleFirst D i (U j)).real (Iic (q : ℝ))| ≤ 1
  exact abs_le.2 ⟨by linarith only [ha.1, hb], by linarith only [ha.2, hz]⟩

/-- The deterministic estimate (S10.9) at a uniform first-level
error radius (e₀). Taking the paper's radius gives the stated
quadratic error term. -/
theorem comb_return_score_comparison {D : CombDesign} (h : D.allowed)
    {ι : Type*} (J : Finset ι) (label : ι → Fin 3)
    (T U : ι → ℝ) (middle : ι → Bool) (F : ℝ → ℝ) (hF : Monotone F)
    {y e₀ B : ℝ} (hy : y ∈ Icc (79/100 : ℝ) (87/100))
    (he₀ : 0 ≤ e₀) (he₁ : e₀ ≤ 1/1000) (he₂ : e₀ ≤ D.peakWidth)
    (herr : ∀ i x, x ∈ combPeakInterval D i → |F x-x| ≤ e₀)
    (hT : ∀ j ∈ J, T j ∈ combPeakInterval D (label j))
    (hU : ∀ j ∈ J, U j ∈ Icc (78/100 : ℝ) (869/1000)) (hB : 0 ≤ B)
    (hforcing : ∀ j ∈ J,
      |∫ x, (F x-x)*combReturnForcing D (label j) (U j) y x ∂combCoreLaw (label j)| ≤ B) :
    |∑ j ∈ J, (combReturnScore (middle j) y (F (T j)) -
      combReturnScore (middle j) y (T j))| ≤ (J.card : ℝ)*(3*B+80*e₀^2) +
        500*D.peakWidth*(∑ i : Fin 3,
          combReturnDiscrepancy D i (J.filter (fun j => label j = i)) T U middle) := by
  let s (j : ι) := combReturnScore (middle j) y (F (T j)) - combReturnScore (middle j) y (T j)
  let S (i : Fin 3) := J.filter (fun j => label j = i)
  let R (i : Fin 3) := combReturnDiscrepancy D i (S i) T U middle
  have hmem {i : Fin 3} {j : ι} (hj : j ∈ S i) : j ∈ J ∧ label j = i :=
    Finset.mem_filter.1 hj
  have hupper (i : Fin 3) : BddAbove (range fun q => |combReturnCut D i (S i) T U middle q|) :=
    ⟨((S i).card : ℝ), fun _ ⟨q, hq⟩ => hq ▸
      comb_return_cut_bound h i (S i) T U middle (fun j hj => hU j (hmem hj).1) q⟩
  have hR (i : Fin 3) (q : ℚ) : |combReturnCut D i (S i) T U middle q| ≤ R i :=
    le_ciSup (hupper i) q
  have hD (i : Fin 3) : |∑ j ∈ S i, s j| ≤ ((S i).card : ℝ)*(3*B+80*e₀^2) +
      500*D.peakWidth*R i := by
    refine comb_return_score_comparison_label h i (S i) T U middle F hF hy he₀ he₁ he₂
      (herr i) ?_ (fun j hj => hU j (hmem hj).1) hB
      ((abs_nonneg _).trans (hR i 0)) ?_ (hR i)
    · intro j hj
      simpa only [← (hmem hj).2] using hT j (hmem hj).1
    · intro j hj
      simpa only [← (hmem hj).2] using hforcing j (hmem hj).1
  have hcard : (∑ i : Fin 3, ((S i).card : ℝ)) = (J.card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s := J) (t := Finset.univ)
      (f := label) (fun _ _ => Finset.mem_univ _)).symm
  change |∑ j ∈ J, s j| ≤ (J.card : ℝ)*(3*B+80*e₀^2)+500*D.peakWidth*(∑ i, R i)
  rw [← Finset.sum_fiberwise J label s]
  calc
    _ ≤ ∑ i : Fin 3, |∑ j ∈ S i, s j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, (((S i).card : ℝ)*(3*B+80*e₀^2)+500*D.peakWidth*R i) :=
      Finset.sum_le_sum fun i _ => hD i
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hcard]

#print axioms comb_return_score_comparison

end

end GW.LEANFULLC
