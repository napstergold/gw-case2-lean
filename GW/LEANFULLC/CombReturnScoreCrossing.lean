import GW.LEANFULLC.CombReturnScoreMGF
import GW.LEANFULLC.CombReturnSampleKernel

/-! The oracle-score prefix bound in (S10.10). -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace GW.LEANFULLC

noncomputable section

/-- Sum of the first `m` rows in the selected order. -/
def combReturnPrefix {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    (m : ℕ) (w : Fin n → Ω) : ℝ :=
  ∑ j : Fin n, if j.val < m then X j (w j) else 0

theorem measurable_combReturnPrefix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (m : ℕ) :
    Measurable (combReturnPrefix X m) := by
  apply Finset.measurable_sum
  intro j _
  split_ifs
  · exact (hX j).comp (measurable_pi_apply j)
  · exact measurable_const

private theorem prefix_succ {Ω : Type*} {n m : ℕ} (X : Fin (n+1) → Ω → ℝ)
    (x : Ω) (w : Fin n → Ω) :
    combReturnPrefix X (m+1) (Fin.cons x w) =
      X 0 x + combReturnPrefix (fun j => X j.succ) m w := by
  simp [combReturnPrefix, Fin.sum_univ_succ]

private def crossing {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (v : ℝ) :
    Set (Fin n → Ω) := {w | ∃ m : Fin (n+1), v ≤ combReturnPrefix X m w}

private theorem measurable_crossing {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (v : ℝ) :
    MeasurableSet (crossing X v) := by
  rw [show crossing X v = ⋃ m : Fin (n+1), {w | v ≤ combReturnPrefix X m w} by
    ext w; simp [crossing]]
  exact MeasurableSet.iUnion fun m =>
    measurableSet_le measurable_const (measurable_combReturnPrefix hX m)

private theorem crossing_exp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ν : Fin n → Measure Ω) [∀ j, IsProbabilityMeasure (ν j)]
    (X : Fin n → Ω → ℝ) (hX : ∀ j, Measurable (X j))
    (hE : ∀ j, (∫⁻ x, ENNReal.ofReal (Real.exp (X j x)) ∂ν j) ≤ 1) (v : ℝ) :
    Measure.pi ν (crossing X v) ≤ ENNReal.ofReal (Real.exp (-v)) := by
  induction n generalizing v with
  | zero =>
    by_cases hv : v ≤ 0
    · exact (prob_le_one).trans (by simpa using Real.one_le_exp (neg_nonneg.mpr hv))
    · have hz : crossing X v = ∅ := by
        ext w
        simp [crossing, combReturnPrefix, hv]
      simp [hz]
  | succ n ih =>
    by_cases hv : v ≤ 0
    · exact (prob_le_one).trans (by simpa using Real.one_le_exp (neg_nonneg.mpr hv))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Ω) 0
    let ν' : Fin n → Measure Ω := fun j => ν j.succ
    have he : MeasurePreserving e (Measure.pi ν) ((ν 0).prod (Measure.pi ν')) := by
      simpa only [ν', Fin.succAbove_zero] using measurePreserving_piFinSuccAbove ν 0
    have hs : MeasurableSet (e.symm ⁻¹' crossing X v) :=
      e.symm.measurable (measurable_crossing hX v)
    have hsection (x : Ω) : Prod.mk x ⁻¹' (e.symm ⁻¹' crossing X v) =
        crossing (fun j => X j.succ) (v-X 0 x) := by
      have hcons (w : Fin n → Ω) : e.symm (x,w) = Fin.cons x w := by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]
      ext w
      simp only [mem_preimage, hcons, crossing, mem_setOf_eq]
      constructor
      · rintro ⟨m, hm⟩
        refine Fin.cases ?_ (fun j hj => ⟨j, ?_⟩) m hm
        · simp [combReturnPrefix, hv]
        · rw [Fin.val_succ, prefix_succ] at hj
          linarith
      · rintro ⟨m, hm⟩
        refine ⟨m.succ, ?_⟩
        rw [Fin.val_succ, prefix_succ]
        linarith
    calc
      _ = ((ν 0).prod (Measure.pi ν')) (e.symm ⁻¹' crossing X v) := by
        rw [← (he.symm e).map_eq, e.symm.map_apply]
      _ = ∫⁻ x, Measure.pi ν' (crossing (fun j => X j.succ) (v-X 0 x)) ∂ν 0 := by
        simp only [Measure.prod_apply hs, hsection]
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-(v-X 0 x))) ∂ν 0 :=
        lintegral_mono fun x => ih ν' _ (fun j => hX j.succ) (fun j => hE j.succ) _
      _ = ENNReal.ofReal (Real.exp (-v)) *
          (∫⁻ x, ENNReal.ofReal (Real.exp (X 0 x)) ∂ν 0) := by
        simp_rw [neg_sub, sub_eq_add_neg, add_comm (X 0 _) (-v), Real.exp_add,
          ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact lintegral_const_mul _ (Real.measurable_exp.comp (hX 0)).ennreal_ofReal
      _ ≤ _ := by simpa using mul_le_mul_left' (hE 0) (ENNReal.ofReal (Real.exp (-v)))

private theorem prefix_affine {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    (m : Fin (n+1)) (w : Fin n → Ω) (a b : ℝ) :
    combReturnPrefix (fun j x => a*X j x-b) m w =
      a*combReturnPrefix X m w - (m.val : ℝ)*b := by
  let s := Finset.univ.filter (fun j : Fin n => j.val < m.val)
  have hc : s.card = m.val := by
    let f : Fin m.val ↪ Fin n := Fin.castLEEmb (Nat.le_of_lt_succ m.isLt)
    have he : s = Finset.univ.map f := by
      ext j
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h => ⟨⟨j.val, h⟩, rfl⟩,
        fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
    rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  simp only [combReturnPrefix, ← Finset.sum_filter]
  change (∑ j ∈ s, (a*X j (w j)-b)) = a*(∑ j ∈ s, X j (w j)) - (m.val : ℝ)*b
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hc, nsmul_eq_mul]

private theorem one_sided {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ν : Fin n → Measure Ω) [∀ j, IsProbabilityMeasure (ν j)]
    {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    {c : ℝ≥0} (hC : 0 < c) (hE : ∀ j, HasSubgaussianMGF (X j) c (ν j))
    {H v : ℝ} (hH : (n : ℝ) ≤ H) (hH0 : 0 < H) (hv : 0 ≤ v) :
    Measure.pi ν (crossing X v) ≤ ENNReal.ofReal (Real.exp (-(v^2/(2*c*H)))) := by
  let a := v / (c*H)
  let b := (c : ℝ)*a^2/2
  let Y (j : Fin n) (x : Ω) := a*X j x-b
  have hc : 0 < (c : ℝ) := by exact_mod_cast hC
  have ha : 0 ≤ a := div_nonneg hv (mul_nonneg hc.le hH0.le)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hy (j : Fin n) : Measurable (Y j) :=
    (measurable_const.mul (hX j)).sub_const _
  have hI (j : Fin n) : (∫⁻ x, ENNReal.ofReal (Real.exp (Y j x)) ∂ν j) ≤ 1 := by
    have hi : Integrable (fun x => Real.exp (Y j x)) (ν j) := by
      simpa only [Y, sub_eq_add_neg, Real.exp_add, mul_comm _ (Real.exp (-b))] using
        ((hE j).integrable_exp_mul a).const_mul (Real.exp (-b))
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_one.2
    simp_rw [Y, sub_eq_add_neg, add_comm (a*X j _) (-b), Real.exp_add, integral_const_mul]
    change Real.exp (-b) * mgf (X j) (ν j) a ≤ 1
    calc
      _ ≤ Real.exp (-b) * Real.exp b :=
        mul_le_mul_of_nonneg_left ((hE j).mgf_le a) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsub : crossing X v ⊆ crossing Y (a*v-H*b) := by
    rintro w ⟨m, hm⟩
    refine ⟨m, ?_⟩
    change a*v-H*b ≤ combReturnPrefix (fun j x => a * X j x - b) m w
    rw [prefix_affine]
    have hmH : (m.val : ℝ) ≤ H :=
      (by exact_mod_cast Nat.le_of_lt_succ m.isLt : (m.val : ℝ) ≤ n).trans hH
    exact sub_le_sub (mul_le_mul_of_nonneg_left hm ha) (mul_le_mul_of_nonneg_right hmH hb)
  have hopt : a*v-H*b = v^2/(2*c*H) := by
    dsimp [a, b]
    field_simp
    ring
  exact (measure_mono hsub).trans (hopt ▸ crossing_exp ν Y hy hI (a*v-H*b))

/-- The two-sided oracle maximal inequality for independent rows. The
number of rows can be smaller than the chosen horizon. -/
theorem comb_return_score_crossing {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ν : Fin n → Measure Ω) [∀ j, IsProbabilityMeasure (ν j)]
    {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    {c : ℝ≥0} (hC : 0 < c) (hE : ∀ j, HasSubgaussianMGF (X j) c (ν j))
    {H v : ℝ} (hH : (n : ℝ) ≤ H) (hH0 : 0 < H) (hv : 0 ≤ v) :
    Measure.pi ν {w | ∃ m : Fin (n+1), v ≤ |combReturnPrefix X m w|} ≤
      2 * ENNReal.ofReal (Real.exp (-(v^2/(2*c*H)))) := by
  let X' (j : Fin n) (x : Ω) := -X j x
  have hneg (m : ℕ) (w : Fin n → Ω) :
      combReturnPrefix X' m w = -combReturnPrefix X m w := by
    simp only [combReturnPrefix, ← Finset.sum_filter, X', Finset.sum_neg_distrib]
  have hs : {w | ∃ m : Fin (n+1), v ≤ |combReturnPrefix X m w|} ⊆
      crossing X v ∪ crossing X' v := by
    rintro w ⟨m, hm⟩
    by_cases h : 0 ≤ combReturnPrefix X m w
    · rw [abs_of_nonneg h] at hm
      exact Or.inl ⟨m, hm⟩
    · rw [abs_of_neg (lt_of_not_ge h)] at hm
      exact Or.inr ⟨m, by rwa [hneg]⟩
  have hE' (j : Fin n) : HasSubgaussianMGF (X' j) c (ν j) := by
    constructor
    · intro a
      simpa only [X', mul_neg, neg_mul] using (hE j).integrable_exp_mul (-a)
    · intro a
      simpa only [X', mgf, mul_neg, neg_mul, neg_sq] using (hE j).mgf_le (-a)
  calc
    _ ≤ Measure.pi ν (crossing X v ∪ crossing X' v) := measure_mono hs
    _ ≤ Measure.pi ν (crossing X v) + Measure.pi ν (crossing X' v) := measure_union_le _ _
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (one_sided ν hX hC hE hH hH0 hv)
        (one_sided ν (fun j => (hX j).neg) hC hE' hH hH0 hv)

/-- The first inequality of (S10.10) for the oracle score under the
sorted product of retained row kernels, with its sharper score constants. -/
theorem comb_return_conditional_score_crossing {D : CombDesign} (h : D.allowed)
    {n : ℕ} (label : Fin n → Fin 3) (u : Fin n → ℝ)
    (hu : ∀ j, u j ∈ combCheckpointBand) {H v : ℝ}
    (hH : (n : ℝ) ≤ H) (hH0 : 0 < H) (hv : 0 ≤ v) :
    Measure.pi (fun j => combReturnRowKernel D (label j) (u j))
      {w | ∃ m : Fin (n+1), v ≤ |combReturnPrefix
        (fun j z => combReturnScore z.2 (u j) z.1) m w|} ≤
      2 * ENNReal.ofReal (Real.exp (-(v^2/(392*H)))) := by
  letI (j : Fin n) := comb_return_row_markov h (label j)
  convert comb_return_score_crossing _ (fun j => measurable_combReturnScore (u j))
    (by norm_num : (0 : ℝ≥0) < 14^2)
    (fun j => comb_return_row_score_subgaussian h (label j) (hu j)) hH hH0 hv using 1
  norm_num

#print axioms comb_return_score_crossing
#print axioms comb_return_conditional_score_crossing

end

end GW.LEANFULLC
