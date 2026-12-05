import GW.LEANH3.GridLaw

/-! Characteristic functions of disjoint blocks of dyadic cells. -/

open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace GW.LEANH3

open GW.LEANG5

theorem weighted_product_char {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {v : ι → ℝ≥0}
    (hm : ∀ i, Measurable (X i))
    (hLaw : P.map (fun ω i => X i ω) = Measure.pi (fun i => gaussianReal 0 (v i)))
    (b : ι → ℝ) :
    charFun (P.map (fun ω => ∑ i, b i * X i ω)) 1 =
      Complex.exp (-(↑(∑ i, b i ^ 2 * (v i : ℝ)) : ℂ) / 2) := by
  let F (x : ι → ℝ) := ∑ i, b i * x i
  have hF : Measurable F :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _
  change charFun (P.map (F ∘ fun ω i => X i ω)) 1 = _
  rw [← Measure.map_map hF (measurable_pi_lambda _ hm), hLaw]
  have hphase : Continuous (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (by fun_prop)
  simp only [charFun_apply_real, Complex.ofReal_one, one_mul,
    integral_map hF.aemeasurable hphase.measurable.aestronglyMeasurable]
  simp only [F, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, Complex.ofReal_mul]
  let m (i : ι) : MeasureSpace ℝ := ⟨gaussianReal 0 (v i)⟩
  have hp := @integral_fintype_prod_eq_prod ℂ _ ι _ (fun _ => ℝ)
    (fun i (x : ℝ) => Complex.exp ((b i : ℂ) * x * Complex.I)) m
    (fun i => inferInstanceAs (SigmaFinite (gaussianReal 0 (v i))))
  change (∫ x : ι → ℝ, ∏ i, Complex.exp ((b i : ℂ) * x i * Complex.I)
      ∂Measure.pi (fun i => gaussianReal 0 (v i))) =
    ∏ i, ∫ x : ℝ, Complex.exp ((b i : ℂ) * x * Complex.I) ∂gaussianReal 0 (v i) at hp
  rw [hp]
  simp only [← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.sum_div, ← Finset.sum_neg_distrib, mul_comm, neg_div]

private theorem sum_block {a b M : ℕ} (hab : a ≤ b) (hbM : b ≤ M) (f : ℕ → ℝ) :
    (∑ j : Fin M, if a ≤ (j : ℕ) ∧ (j : ℕ) < b then f j else 0) =
      (∑ j ∈ Finset.range b, f j) - ∑ j ∈ Finset.range a, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if a ≤ j ∧ j < b then f j else 0),
    ← Finset.sum_filter, ← Finset.sum_Ico_eq_sub f hab]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

private theorem block_unique {r : ℕ} (t : Fin (r + 1) → ℕ) (ht : Monotone t)
    {i j : Fin r} {k : ℕ}
    (hi : t i.castSucc ≤ k ∧ k < t i.succ) (hj : t j.castSucc ≤ k ∧ k < t j.succ) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact not_lt_of_ge ((ht (show i.succ ≤ j.castSucc from h)).trans hj.1) hi.2
  · exact not_lt_of_ge ((ht (show j.succ ≤ i.castSucc from h)).trans hi.1) hj.2

/-- Weighted joint characteristic function of all increments of a dyadic chain.
Repeated vertices and empty blocks are permitted. -/
theorem dyadic_block_char (n r : ℕ) (t : Fin (r + 1) → ℕ) (ht : Monotone t)
    (a : Fin r → ℝ) :
    charFun (dyadicNoiseMeasure.map (fun ω =>
      ∑ i, a i * (dyadicValue n (t i.succ) ω - dyadicValue n (t i.castSucc) ω))) 1 =
      Complex.exp (-(↑(∑ i, a i ^ 2 * ((t i.succ : ℝ) - t i.castSucc) *
        (gridVariance n : ℝ)) : ℂ) / 2) := by
  classical
  let M := t (Fin.last r)
  let inside (i : Fin r) (j : ℕ) := t i.castSucc ≤ j ∧ j < t i.succ
  have htb (i : Fin r) : t i.succ ≤ M := ht (Fin.le_last _)
  have hta (i : Fin r) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  let w (j : Fin M) := ∑ i, if inside i j then a i else 0
  have hsum (ω : DyadicNoise) :
      (∑ i, a i * (dyadicValue n (t i.succ) ω - dyadicValue n (t i.castSucc) ω)) =
        ∑ j : Fin M, w j * dyadicIncrement n j ω := by
    simp only [dyadicValue, ← sum_block (hta _) (htb _)]
    simp only [w, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : inside i j <;> simp [inside, hh, mul_comm] at *
  rw [show (fun ω => ∑ i, a i * (dyadicValue n (t i.succ) ω -
      dyadicValue n (t i.castSucc) ω)) = (fun ω => ∑ j : Fin M, w j * dyadicIncrement n j ω)
      from funext hsum]
  rw [weighted_product_char (fun j : Fin M => dyadicIncrement_measurable n j)
    (dyadic_prefix_law n M)]
  congr 4
  have hsquare (j : Fin M) : w j ^ 2 = ∑ i, if inside i j then a i ^ 2 else 0 := by
    by_cases hj : ∃ i : Fin r, inside i j
    · obtain ⟨i, hi⟩ := hj
      have hout : ∀ u : Fin r, u ≠ i → ¬ inside u j :=
        fun u hu h => hu (block_unique t ht h hi)
      unfold w
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun u _ hu => if_neg (hout u hu)),
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun u _ hu => if_neg (hout u hu))]
      simp [hi]
    · have hh (i : Fin r) : ¬ inside i j := fun h => hj ⟨i, h⟩
      simp [w, hh]
  simp only [hsquare, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, zero_mul]
  change (∑ j : Fin M, if t i.castSucc ≤ (j : ℕ) ∧ (j : ℕ) < t i.succ then
      (fun _ : ℕ => a i ^ 2 * (gridVariance n : ℝ)) j else 0) = _
  rw [sum_block (M := M) (hta i) (htb i) (fun _ => a i ^ 2 * (gridVariance n : ℝ))]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

#print axioms dyadic_block_char

end GW.LEANH3
