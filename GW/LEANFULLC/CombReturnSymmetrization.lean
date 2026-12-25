import GW.LEANFULLC.CombReturnSignedCuts
import GW.LEANFULLC.CombReturnBoundedDifferences

/-! Independent copies and the sign swap for the terminal discrepancy. -/

open MeasureTheory Set
open scoped BigOperators

namespace GW.LEANFULLC

open private integrable_of_envelope integral_abs_bound from GW.LEANFULLC.CombReturnBoundedDifferences

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Swap the two observations in any chosen subset of pairs of rows.
The rows may have different laws and the two copies of each row share its law. -/
theorem comb_return_pair_swap (ν : Fin n → Measure Ω) [∀ j, IsProbabilityMeasure (ν j)]
    (s : Fin n → Bool) :
    MeasurePreserving (fun (z : (Fin n → Ω) × (Fin n → Ω)) =>
        (fun j => if s j then z.1 j else z.2 j, fun j => if s j then z.2 j else z.1 j))
      ((Measure.pi ν).prod (Measure.pi ν)) ((Measure.pi ν).prod (Measure.pi ν)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Ω Ω (Fin n)
  let T (j : Fin n) (z : Ω × Ω) := if s j then z else z.swap
  have he := measurePreserving_arrowProdEquivProdArrow Ω Ω (Fin n) ν ν
  have hT (j : Fin n) : MeasurePreserving (T j) ((ν j).prod (ν j)) ((ν j).prod (ν j)) := by
    cases h : s j
    · simpa only [T, h, Bool.false_eq_true, ↓reduceIte] using
        (Measure.measurePreserving_swap (μ := ν j) (ν := ν j))
    · simpa only [T, h, ↓reduceIte] using (MeasurePreserving.id ((ν j).prod (ν j)))
  convert he.comp ((measurePreserving_pi _ _ hT).comp (he.symm e)) using 1
  funext z
  apply Prod.ext
  · funext j
    change (if s j then z.1 j else z.2 j) = (T j (z.1 j, z.2 j)).1
    cases h : s j <;> simp [T, h]
  · funext j
    change (if s j then z.2 j else z.1 j) = (T j (z.1 j, z.2 j)).2
    cases h : s j <;> simp [T, h]

private theorem projection_map (ν : Fin n → Measure Ω) [∀ j, IsProbabilityMeasure (ν j)]
    (j : Fin n) : (Measure.pi ν).map (fun w => w j) = ν j := by
  classical
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply j) hA]
  let S (k : Fin n) := if k = j then A else univ
  have he : (fun w : Fin n → Ω => w j) ⁻¹' A = univ.pi S := by
    ext w
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro hw k
      by_cases hk : k = j
      · subst k; simpa [S]
      · simp [S, hk]
    · intro hw
      simpa [S] using hw j
  rw [he, Measure.pi_pi, Finset.prod_eq_single j]
  · simp [S]
  · intro k _ hk
    simp [S, hk]
  · simp

/-- The pointwise Jensen step. Each signed centered sum is the expectation
of its difference with an independent copy, before taking the supremum. -/
theorem comb_return_copy_jensen {I : Type*} [Nonempty I] [Countable I]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : I → α → ℝ) (hf : ∀ q, Measurable (f q)) {B : ℝ}
    (hb : ∀ q x, |f q x| ≤ B) (x : α) :
    (⨆ q, |f q x - ∫ y, f q y ∂μ|) ≤
      ∫ y, ⨆ q, |f q x-f q y| ∂μ := by
  let G (y : α) := ⨆ q, |f q x-f q y|
  have hb' (y : α) (q : I) : |f q x-f q y| ≤ 2*B := by
    calc
      _ ≤ |f q x| + |f q y| := abs_sub _ _
      _ ≤ _ := by linarith only [hb q x, hb q y]
  have hG : Measurable G := Measurable.iSup fun q => (measurable_const.sub (hf q)).abs
  have hG0 (y : α) : 0 ≤ G y :=
    (abs_nonneg _).trans (le_ciSup ⟨2*B, fun _ ⟨q, hq⟩ => hq ▸ hb' y q⟩
      (Classical.choice ‹Nonempty I›))
  have hiG : Integrable G μ := integrable_of_envelope hG fun y => by
    rw [abs_of_nonneg (hG0 y)]
    exact ciSup_le (hb' y)
  apply ciSup_le
  intro q
  have hdiff : Integrable (fun y => f q x-f q y) μ :=
    integrable_of_envelope (measurable_const.sub (hf q)) (fun y => hb' y q)
  calc
    _ = |∫ y, f q x-f q y ∂μ| := by
      rw [integral_sub (integrable_const _) (integrable_of_envelope (hf q) (hb q))]
      simp
    _ ≤ ∫ y, |f q x-f q y| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := integral_mono hdiff.abs hiG fun y =>
      le_ciSup ⟨2*B, fun _ ⟨r, hr⟩ => hr ▸ hb' y r⟩ q

private theorem supremum_abs_bound {I : Type*} [Nonempty I] {f : I → ℝ} {B : ℝ}
    (h : ∀ q, |f q| ≤ B) : |(⨆ q, |f q|)| ≤ B := by
  rw [abs_of_nonneg]
  · exact ciSup_le h
  · exact (abs_nonneg _).trans (le_ciSup (⟨B, fun _ ⟨q, hq⟩ => hq ▸ h q⟩ :
      BddAbove (range fun q => |f q|)) (Classical.choice ‹Nonempty I›))

private theorem sum_abs_bound {a : Fin n → ℝ} {b : ℝ} (hb : ∀ j, |a j| ≤ b) :
    |∑ j, a j| ≤ (n : ℝ)*b := by
  calc
    _ ≤ ∑ j, |a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, b := Finset.sum_le_sum fun j _ => hb j
    _ = _ := by simp

/-- Symmetrization for independent rows and a countable family of bounded
tests. The signs are independent of the two copies of the whole sample. -/
theorem comb_return_symmetrized_mean (ν : Fin n → Measure Ω)
    [∀ j, IsProbabilityMeasure (ν j)] {I : Type*} [Nonempty I] [Countable I]
    (X : I → Fin n → Ω → ℝ) (hX : ∀ q j, Measurable (X q j))
    (hb : ∀ q j x, |X q j x| ≤ 1) {C : ℝ}
    (hC : ∀ w : Fin n → Ω, (∫ s,
      ⨆ q, |∑ j, combReturnSign (s j) * X q j (w j)|
        ∂Measure.pi (fun _ : Fin n => combReturnCoin)) ≤ C) :
    (∫ w, ⨆ q, |∑ j, (X q j (w j) - ∫ y, X q j y ∂ν j)| ∂Measure.pi ν) ≤ 2*C := by
  let μ := Measure.pi ν
  let σ := Measure.pi (fun _ : Fin n => combReturnCoin)
  let f (q : I) (w : Fin n → Ω) := ∑ j, X q j (w j)
  let D (w : Fin n → Ω) := ⨆ q, |f q w - ∫ y, f q y ∂μ|
  let U (z : (Fin n → Ω) × (Fin n → Ω)) := ⨆ q, |f q z.1 - f q z.2|
  let G (s : Fin n → Bool) (z : (Fin n → Ω) × (Fin n → Ω)) :=
    ⨆ q, |∑ j, combReturnSign (s j) * (X q j (z.1 j) - X q j (z.2 j))|
  let A (s : Fin n → Bool) (w : Fin n → Ω) := ⨆ q, |∑ j, combReturnSign (s j)*X q j (w j)|
  have hf (q : I) : Measurable (f q) := Finset.measurable_sum _ fun j _ =>
    (hX q j).comp (measurable_pi_apply j)
  have hbf (q : I) (w : Fin n → Ω) : |f q w| ≤ n := by
    simpa only [mul_one] using sum_abs_bound (fun j => hb q j (w j))
  have hD : Measurable D := Measurable.iSup fun q => ((hf q).sub_const _).abs
  have hU : Measurable U := Measurable.iSup fun q =>
    (((hf q).comp measurable_fst).sub ((hf q).comp measurable_snd)).abs
  have hG : Measurable (Function.uncurry G) := by
    apply Measurable.iSup
    intro q
    apply Measurable.abs
    apply Finset.measurable_sum
    intro j _
    let Ω' := (Fin n → Bool) × ((Fin n → Ω) × (Fin n → Ω))
    have hsign : Measurable (fun p : Ω' => combReturnSign (p.1 j)) :=
      (show Measurable combReturnSign from Measurable.of_discrete).comp
        ((measurable_pi_apply j).comp measurable_fst)
    have h₁ : Measurable (fun p : Ω' => p.2.1 j) :=
      (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    have h₂ : Measurable (fun p : Ω' => p.2.2 j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
    exact hsign.mul (((hX q j).comp h₁).sub ((hX q j).comp h₂))
  have hA (w : Fin n → Ω) : Measurable (fun s => A s w) := Measurable.of_discrete
  have hDb (w : Fin n → Ω) : |D w| ≤ 2*n := by
    apply supremum_abs_bound
    intro q
    exact (abs_sub _ _).trans (by
      linarith only [hbf q w, integral_abs_bound (μ := μ) (hf q) (hbf q)])
  have hUb (z : (Fin n → Ω) × (Fin n → Ω)) : |U z| ≤ 2*n := by
    apply supremum_abs_bound
    intro q
    exact (abs_sub _ _).trans (by linarith only [hbf q z.1, hbf q z.2])
  have hGb (s : Fin n → Bool) (z : (Fin n → Ω) × (Fin n → Ω)) : |G s z| ≤ 2*n := by
    apply supremum_abs_bound
    rw [mul_comm]
    intro q
    apply sum_abs_bound
    intro j
    simp only [abs_mul, comb_return_sign_abs, one_mul]
    exact (abs_sub _ _).trans (by linarith only [hb q j (z.1 j), hb q j (z.2 j)])
  have hAb (s : Fin n → Bool) (w : Fin n → Ω) : |A s w| ≤ n := by
    apply supremum_abs_bound
    intro q
    rw [← mul_one (n : ℝ)]
    apply sum_abs_bound
    intro j
    simpa only [abs_mul, comb_return_sign_abs, one_mul] using hb q j (w j)
  have hiU : Integrable U (μ.prod μ) := integrable_of_envelope hU hUb
  have hswap (s : Fin n → Bool) : (∫ z, G s z ∂μ.prod μ) = ∫ z, U z ∂μ.prod μ := by
    let T (z : (Fin n → Ω) × (Fin n → Ω)) :=
      (fun j => if s j then z.1 j else z.2 j, fun j => if s j then z.2 j else z.1 j)
    have hp := comb_return_pair_swap ν s
    have hGT (z : (Fin n → Ω) × (Fin n → Ω)) : G s z = U (T z) := by
      simp only [G, U, f]
      congr 1
      funext q
      rw [← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      cases h : s j <;> simp [T, combReturnSign, h, neg_sub]
    simp only [hGT]
    rw [← integral_map hp.measurable.aemeasurable hU.aestronglyMeasurable, hp.map_eq]
  have hsplit (s : Fin n → Bool) (z : (Fin n → Ω) × (Fin n → Ω)) :
      G s z ≤ A s z.1 + A s z.2 := by
    apply ciSup_le
    intro q
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hAq (w : Fin n → Ω) : |∑ j, combReturnSign (s j)*X q j (w j)| ≤ A s w := by
      apply le_ciSup (f := fun r => |∑ j, combReturnSign (s j)*X r j (w j)|) _ q
      refine ⟨n, fun _ ⟨r, hr⟩ => hr ▸ ?_⟩
      rw [← mul_one (n : ℝ)]
      apply sum_abs_bound
      intro j
      simpa only [abs_mul, comb_return_sign_abs, one_mul] using hb r j (w j)
    exact (abs_sub _ _).trans (add_le_add (hAq z.1) (hAq z.2))
  have hterm (q : I) : (∫ w, f q w ∂μ) = ∑ j, ∫ y, X q j y ∂ν j := by
    unfold f
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [← integral_map (measurable_pi_apply j).aemeasurable (hX q j).aestronglyMeasurable,
        projection_map ν j]
    · intro j _
      exact integrable_of_envelope ((hX q j).comp (measurable_pi_apply j)) (fun w => hb q j (w j))
  change (∫ w, ⨆ q, |∑ j, (X q j (w j) - ∫ y, X q j y ∂ν j)| ∂μ) ≤ _
  simp_rw [Finset.sum_sub_distrib, ← hterm]
  change (∫ w, D w ∂μ) ≤ _
  calc
    _ ≤ ∫ w, ∫ v, U (w,v) ∂μ ∂μ := by
      refine integral_mono (integrable_of_envelope hD hDb) hiU.integral_prod_left ?_
      exact fun w => comb_return_copy_jensen μ f hf hbf w
    _ = ∫ z, U z ∂μ.prod μ := (integral_prod U hiU).symm
    _ = ∫ s, ∫ z, G s z ∂μ.prod μ ∂σ := by simp_rw [hswap, integral_const, measureReal_univ_eq_one, one_smul]
    _ = ∫ z, ∫ s, G s z ∂σ ∂μ.prod μ :=
      integral_integral_swap (integrable_of_envelope hG (fun p => hGb p.1 p.2))
    _ ≤ ∫ _z, (2*C) ∂μ.prod μ := by
      have hi : Integrable (fun z => ∫ s, G s z ∂σ) (μ.prod μ) :=
        (integrable_of_envelope hG (fun p => hGb p.1 p.2) :
          Integrable (Function.uncurry G) (σ.prod (μ.prod μ))).integral_prod_right
      refine integral_mono hi (integrable_const _) fun z => ?_
      have hiA (w : Fin n → Ω) : Integrable (fun s => A s w) σ :=
        integrable_of_envelope (hA w) fun s => hAb s w
      have hiG : Integrable (fun s => G s z) σ :=
        integrable_of_envelope Measurable.of_discrete fun s => hGb s z
      calc
        _ ≤ ∫ s, A s z.1+A s z.2 ∂σ := integral_mono hiG ((hiA z.1).add (hiA z.2)) (fun s => hsplit s z)
        _ ≤ _ := by rw [integral_add (hiA z.1) (hiA z.2)]; linarith only [hC z.1, hC z.2]
    _ = _ := by simp

/-- The terminal mean for any of the three discrepancies in (S10.10).
It follows from the sorted signed cuts under the conditional product. -/
theorem comb_return_discrepancy_mean {D : CombDesign} (h : D.allowed)
    (i : Fin 3) (label : Fin n → Fin 3) (u : Fin n → ℝ) {H : ℝ}
    (hH : (n : ℝ) ≤ H) (hH0 : 0 < H) :
    (∫ w, combReturnPrefixDiscrepancy D i label u n w
      ∂Measure.pi (fun j => combReturnRowKernel D (label j) (u j))) ≤ 6*Real.sqrt H := by
  letI (j : Fin n) := comb_return_row_markov h (label j)
  let ν (j : Fin n) := combReturnRowKernel D (label j) (u j)
  let X (q : ℚ) (j : Fin n) (z : ℝ × Bool) :=
    if label j = i then combReturnMiddleIndicator q z else 0
  have hX (q : ℚ) (j : Fin n) : Measurable (X q j) := by
    unfold X
    split_ifs
    · exact measurable_combReturnMiddleIndicator q
    · exact measurable_const
  have hb (q : ℚ) (j : Fin n) (z : ℝ × Bool) : |X q j z| ≤ 1 := by
    by_cases hl : label j = i <;>
      by_cases hz : z ∈ Iic (q : ℝ) ×ˢ ({true} : Set Bool) <;>
      simp [X, combReturnMiddleIndicator, hl, hz]
  have hcut (q : ℚ) (j : Fin n) (z : ℝ × Bool) :
      X q j z - ∫ y, X q j y ∂ν j = combReturnCenteredCut D i label u q j z := by
    unfold X combReturnCenteredCut
    split_ifs
    · congr 1
      have hs : MeasurableSet (Iic (q : ℝ) ×ˢ ({true} : Set Bool)) :=
        measurableSet_Iic.prod (measurableSet_singleton _)
      simp [combReturnMiddleIndicator, integral_indicator hs, integral_const, ν]
    · simp
  have hmean (w : Fin n → ℝ × Bool) :
      (∫ s, ⨆ q, |∑ j, combReturnSign (s j)*X q j (w j)|
        ∂Measure.pi (fun _ : Fin n => combReturnCoin)) ≤ 3*Real.sqrt H := by
    let c (j : Fin n) : ℝ := if label j = i ∧ (w j).2 = true then 1 else 0
    have hc (j : Fin n) : |c j| ≤ 1 := by unfold c; split_ifs <;> norm_num
    have hef (s : Fin n → Bool) :
        (⨆ q, |∑ j, combReturnSign (s j)*X q j (w j)|) =
          combReturnSignedCuts (fun j => (w j).1) c s := by
      unfold combReturnSignedCuts
      congr 1
      funext q
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hl : label j = i <;> by_cases ht : (w j).2 = true <;>
        by_cases hq : (w j).1 ≤ (q : ℝ) <;>
        simp [X, c, combReturnMiddleIndicator, Set.indicator, hl, ht, hq]
    simp_rw [hef]
    exact comb_return_signed_cuts_mean _ c hc hH hH0
  have hm := comb_return_symmetrized_mean ν X hX hb hmean
  simp only [hcut] at hm
  unfold combReturnPrefixDiscrepancy combReturnPrefix
  simp only [Fin.is_lt, ↓reduceIte]
  calc
    _ ≤ 2*(3*Real.sqrt H) := hm
    _ = _ := by ring

#print axioms comb_return_discrepancy_mean

#print axioms comb_return_symmetrized_mean

#print axioms comb_return_pair_swap
#print axioms comb_return_copy_jensen

end

end GW.LEANFULLC
