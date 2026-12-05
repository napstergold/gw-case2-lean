import GW.LEANBM2.Increments
import Mathlib.Data.Fin.Rev

/-! The product-space paste has the usual two-sided increment laws. -/

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace GW.LEANBM2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- The standard finite-chain form of independent increments. -/
def FiniteIndependentIncrements {T Ω : Type*} [Preorder T] [MeasurableSpace Ω]
    (B : T → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (t : Fin (n + 1) → T), Monotone t →
    iIndepFun (fun i : Fin n => fun ω => B (t i.succ) ω - B (t i.castSucc) ω) P

theorem independentIncrements_of_finite {T : Type*} [Preorder T] {W : T → Ω → ℝ}
    (h : FiniteIndependentIncrements W P) : IndependentIncrements W P := by
  intro t ht
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s A hA => ?_
  let n := s.sup id + 1
  let D (i : ℕ) (ω : Ω) := W (t (i + 1)) ω - W (t i) ω
  let A' (i : ℕ) := if i ∈ s then A i else Set.univ
  have hs (i : ℕ) (hi : i ∈ s) : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hfinite := (h n (fun i => t i.val) (fun _ _ hij => ht hij))
  have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hfinite) Finset.univ
    (sets := fun i => A' i.val) (fun i _ => by
      by_cases hi : i.val ∈ s
      · simpa [A', hi] using hA i.val hi
      · simp [A', hi])
  change P (⋂ i : Fin n, ⋂ _ : i ∈ (Finset.univ : Finset (Fin n)), D i.val ⁻¹' A' i.val) =
    ∏ i : Fin n, P (D i.val ⁻¹' A' i.val) at h
  rw [Fin.prod_univ_eq_prod_range (fun i => P (D i ⁻¹' A' i)) n] at h
  have hset : (⋂ i : Fin n, ⋂ _ : i ∈ (Finset.univ : Finset (Fin n)), D i.val ⁻¹' A' i.val) =
      ⋂ i ∈ s, D i ⁻¹' A i := by
    ext ω
    simp only [Finset.mem_univ, iInter_true, mem_iInter, mem_preimage]
    constructor
    · intro hw i hi
      simpa [A', hi] using hw ⟨i, hs i hi⟩
    · intro hw i
      by_cases hi : i.val ∈ s
      · simpa [A', hi] using hw _ hi
      · simp [A', hi]
  rw [hset] at h
  change P (⋂ i ∈ s, D i ⁻¹' A i) = ∏ i ∈ s, P (D i ⁻¹' A i)
  calc
    _ = ∏ i ∈ Finset.range n, P (D i ⁻¹' A' i) := h
    _ = ∏ i ∈ s, P (D i ⁻¹' A' i) :=
      (Finset.prod_subset (fun i hi => Finset.mem_range.mpr (hs i hi))
        (fun i _ hi => by simp [A', hi])).symm
    _ = _ := Finset.prod_congr rfl fun i hi => by simp [A', hi]

private theorem independent_prod_pairs {ι : Type*} [Fintype ι] {X Y : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hx : iIndepFun X P) (hy : iIndepFun Y P) :
    iIndepFun (fun i (ω : Ω × Ω) => (X i ω.1, Y i ω.2)) (P.prod P) := by
  have hXF : Measurable (fun ω i => X i ω) := measurable_pi_lambda _ hX
  have hYF : Measurable (fun ω i => Y i ω) := measurable_pi_lambda _ hY
  have hxmap := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).mp hx
  have hymap := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hY i).aemeasurable)).mp hy
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  have hpres := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun i => P.map (X i)) (fun i => P.map (Y i))).symm
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
    (((hX i).comp measurable_fst).prodMk ((hY i).comp measurable_snd)).aemeasurable)).mpr ?_
  change (P.prod P).map (e.symm ∘ Prod.map (fun ω i => X i ω) (fun ω i => Y i ω)) = _
  rw [← Measure.map_map e.symm.measurable (hXF.prodMap hYF),
    ← Measure.map_prod_map P P hXF hYF, hxmap, hymap]
  refine hpres.map_eq.trans ?_
  congr 1
  funext i
  exact Measure.map_prod_map P P (hX i) (hY i)

theorem independentIncrements_twoSided
    (hB : ∀ t, Measurable (B t)) (hind : FiniteIndependentIncrements B P) :
    IndependentIncrements (LEANBM.twoSided B) (P.prod P) := by
  apply independentIncrements_of_finite
  intro n t ht
  let u (i : Fin (n + 1)) := Real.toNNReal (t i)
  let v (i : Fin (n + 1)) := Real.toNNReal (-t i)
  have hu : Monotone u := fun _ _ hij => Real.toNNReal_mono (ht hij)
  have hv : Monotone (fun i : Fin (n + 1) => v i.rev) :=
    fun _ _ hij => Real.toNNReal_mono (neg_le_neg (ht (Fin.rev_le_rev.mpr hij)))
  let X (i : Fin n) (ω : Ω) := B (u i.succ) ω - B (u i.castSucc) ω
  let Y (i : Fin n) (ω : Ω) := B (v i.succ) ω - B (v i.castSucc) ω
  have hX : iIndepFun X P := hind n u hu
  have hY : iIndepFun Y P := by
    have h := (hind n (fun i : Fin (n + 1) => v i.rev) hv).precomp Fin.rev_injective
    have hneg := h.comp (fun _ (x : ℝ) => -x) (fun _ => measurable_neg)
    simpa [Y, Function.comp_def, Fin.rev_succ, Fin.rev_castSucc, neg_sub] using hneg
  have h := independent_prod_pairs (fun i => (hB _).sub (hB _))
    (fun i => (hB _).sub (hB _)) hX hY
  have hadd := h.comp (fun _ (p : ℝ × ℝ) => p.1 + p.2)
    (fun _ => measurable_fst.add measurable_snd)
  convert hadd using 2
  funext ω
  simp only [LEANBM.twoSided, X, Y, u, v, Function.comp_apply]
  ring

private theorem map_add_prod_gaussian {X Y : Ω → ℝ} {v₁ v₂ : ℝ≥0}
    (hX : Measurable X) (hY : Measurable Y)
    (hx : P.map X = gaussianReal 0 v₁) (hy : P.map Y = gaussianReal 0 v₂) :
    (P.prod P).map (fun ω => X ω.1 + Y ω.2) = gaussianReal 0 (v₁ + v₂) := by
  have hZ : Measurable (fun ω : Ω × Ω => X ω.1 + Y ω.2) :=
    (hX.comp measurable_fst).add (hY.comp measurable_snd)
  letI := isProbabilityMeasure_map hZ.aemeasurable (μ := P.prod P)
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_mul_I hZ.aemeasurable, charFun_gaussianReal, complexMGF]
  simp_rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [integral_prod_mul (fun ω => Complex.exp ((t : ℂ) * Complex.I * (X ω : ℂ)))
    (fun ω => Complex.exp ((t : ℂ) * Complex.I * (Y ω : ℂ)))]
  change complexMGF X P _ * complexMGF Y P _ = _
  rw [complexMGF_gaussianReal hx, complexMGF_gaussianReal hy, ← Complex.exp_add]
  push_cast
  rw [mul_pow, Complex.I_sq]
  congr 1
  ring

theorem map_twoSided_sub
    (hB : ∀ t, Measurable (B t))
    (hlaw : ∀ s t : ℝ≥0, s ≤ t →
      P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    {a b : ℝ} (hab : a ≤ b) :
    (P.prod P).map (fun ω => LEANBM.twoSided B b ω - LEANBM.twoSided B a ω) =
      gaussianReal 0 (Real.toNNReal (b - a)) := by
  let au := Real.toNNReal a
  let bu := Real.toNNReal b
  let av := Real.toNNReal (-a)
  let bv := Real.toNNReal (-b)
  have hu : au ≤ bu := Real.toNNReal_mono hab
  have hv : bv ≤ av := Real.toNNReal_mono (neg_le_neg hab)
  have hneg : P.map (fun ω => B bv ω - B av ω) = gaussianReal 0 (av - bv) := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := av - bv) (-1)
    have hone : (⟨(-1 : ℝ)^2, sq_nonneg _⟩ : ℝ≥0) = 1 := by
      apply NNReal.eq
      norm_num
    rw [← hlaw bv av hv, Measure.map_map (show Measurable (fun x : ℝ => -1 * x) from measurable_id.const_mul _)
      ((hB av).sub (hB bv))] at h
    simpa only [hone, one_mul, mul_zero, Function.comp_def, id_eq, neg_one_mul, neg_sub] using h
  have h := map_add_prod_gaussian ((hB bu).sub (hB au)) ((hB bv).sub (hB av))
    (hlaw au bu hu) hneg
  have hvsum : bu - au + (av - bv) = Real.toNNReal (b - a) := by
    apply NNReal.eq
    push_cast [NNReal.coe_sub hu, NNReal.coe_sub hv, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    dsimp [au, bu, av, bv]
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
      simp [max_eq_left, max_eq_right, ha, hb, neg_nonneg, neg_nonpos] <;> linarith
  rw [← hvsum, ← h]
  congr 1
  funext ω
  dsimp [LEANBM.twoSided, au, bu, av, bv]
  ring

#print axioms independentIncrements_of_finite
#print axioms independentIncrements_twoSided
#print axioms map_twoSided_sub

end GW.LEANBM2
