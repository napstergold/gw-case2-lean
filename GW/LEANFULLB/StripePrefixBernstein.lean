import GW.LEANFULLB.StripePrefixRounding
import GW.BT3L_GAUSS.Gaussian
import GW.LEANEMP.Bernstein
import Mathlib.Probability.Variance

/-! Fixed-sample concentration on the grid for a bounded nonnegative prefix weight. -/

open Classical MeasureTheory ProbabilityTheory Set Finset

namespace GW.LEANFULLB

noncomputable section

open BT3L_GAUSS (map_eval_pi iIndepFun_eval_pi)

variable {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]

private theorem stripe_iid_weight_bernstein {w : α → ℝ} (hw : Measurable w)
    {B V u : ℝ} (hB : 0 < B) (hV : 0 ≤ V) (hu : 0 < u)
    (hcap : ∀ᵐ o ∂P, w o ∈ Icc 0 B) (hsq : (∫ o, w o ^ 2 ∂P) ≤ V)
    (n : ℕ) :
    (Measure.pi (fun _ : Fin n => P)).real {row |
      2*Real.sqrt ((n : ℝ)*V*u)+2*B*u ≤ |(∑ i, w (row i)) - n*(∫ o, w o ∂P)|} ≤
        2*Real.exp (-u) := by
  let Q := Measure.pi (fun _ : Fin n => P)
  let m := ∫ o, w o ∂P
  let X (i : Fin n) (row : Fin n → α) := w (row i) - m
  have hX (i : Fin n) : Measurable (X i) := (hw.comp (measurable_pi_apply i)).sub_const _
  have hind : iIndepFun X Q := (iIndepFun_eval_pi (fun _ : Fin n => P)).comp
    (g := fun _ x => w x - m) (fun _ => hw.sub_const _)
  have hLp : MemLp w 2 P := memLp_of_bounded hcap hw.aestronglyMeasurable 2
  have hm₀ : 0 ≤ m := integral_nonneg_of_ae (hcap.mono fun _ ho => ho.1)
  have hm₁ : m ≤ B := calc
    _ ≤ ∫ _ : α, B ∂P := integral_mono_ae (hLp.integrable (by norm_num)) (integrable_const _)
      (hcap.mono fun _ ho => ho.2)
    _ = B := by simp
  have hcap' (i : Fin n) : ∀ᵐ row ∂Q, w (row i) ∈ Icc 0 B := by
    have hmap : Q.map (fun row => row i) = P := map_eval_pi _ i
    have hs : MeasurableSet {o | w o ∈ Icc (0 : ℝ) B} := hw measurableSet_Icc
    refine (ae_map_iff (μ := Q) (f := fun row : Fin n → α => row i)
      (p := fun o : α => w o ∈ Icc 0 B) (measurable_pi_apply i).aemeasurable hs).mp ?_
    rwa [hmap]
  have hbound (i : Fin n) : ∀ᵐ row ∂Q, |X i row| ≤ B :=
    (hcap' i).mono fun row ho => abs_le.mpr ⟨by dsimp [X]; linarith [ho.1],
      by dsimp [X]; linarith [ho.2]⟩
  have hInt (i : Fin n) (f : α → ℝ) (hf : Measurable f) :
      (∫ row, f (row i) ∂Q) = ∫ o, f o ∂P := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,
      show Q.map (fun row => row i) = P from map_eval_pi _ i]
  have hmean (i : Fin n) : (∫ row, X i row ∂Q) = 0 := by
    change (∫ row, (fun o => w o-m) (row i) ∂Q) = 0
    rw [hInt _ _ (hw.sub_const _), integral_sub (hLp.integrable (by norm_num)) (integrable_const _)]
    simp [m]
  have hvar (i : Fin n) : (∫ row, X i row ^ 2 ∂Q) ≤ V := by
    change (∫ row, (fun o => (w o-m)^2) (row i) ∂Q) ≤ V
    rw [hInt _ _ ((hw.sub_const _).pow_const 2), ← variance_eq_integral hw.aemeasurable, variance_def' hLp]
    exact (sub_le_self _ (sq_nonneg _)).trans hsq
  have h := LEANEMP.bernstein_sqrt Finset.univ hX hind hB hu (fun _ => V)
    (fun _ _ => hV) (fun i _ => hbound i) (fun i _ => hmean i) (fun i _ => hvar i)
  simpa only [X, m, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using h

/-- A single Bernstein bound controls all prefixes of a nonnegative weight.
The term `B` accounts for at most one expected observation between grid points. -/
theorem stripe_prefix_bernstein {e w : α → ℝ} (he : Measurable e) (hw : Measurable w)
    [NoAtoms (P.map e)] (hunit : ∀ o, e o ∈ Ioo (0 : ℝ) 1)
    (hw₀ : ∀ o, 0 ≤ w o) {B V u : ℝ} (hB : 0 < B) (hV : 0 ≤ V) (hu : 0 < u)
    (hcap : ∀ᵐ o ∂P, w o ≤ B) (hsq : (∫ o, w o ^ 2 ∂P) ≤ V)
    {n : ℕ} (hn : 0 < n) :
    (Measure.pi (fun _ : Fin n => P)).real {row | ∃ t ∈ Icc (0 : ℝ) 1,
      2*Real.sqrt ((n : ℝ)*V*u)+2*B*u+B <
        |(∑ i, stripePrefixWeight e w t (row i)) -
          n*(∫ o, stripePrefixWeight e w t o ∂P)|} ≤
      ((n+1 : ℕ) : ℝ)*(2*Real.exp (-u)) := by
  let Q := Measure.pi (fun _ : Fin n => P)
  let F := stripePrefixWeight e w
  let R := 2*Real.sqrt ((n : ℝ)*V*u)+2*B*u
  letI : IsProbabilityMeasure (P.map e) := isProbabilityMeasure_map he.aemeasurable
  have hμ : ∀ᵐ t ∂P.map e, t ∈ Ioo (0 : ℝ) 1 :=
    (ae_map_iff he.aemeasurable measurableSet_Ioo).mpr (ae_of_all _ hunit)
  obtain ⟨g, hg⟩ := exists_stripe_prefix_grid hμ hn
  let D (k : Fin (n+1)) : Set (Fin n → α) := {row | R ≤
    |(∑ i, F (g k) (row i)) - n*(∫ o, F (g k) o ∂P)|}
  have hD (k : Fin (n+1)) : Q.real (D k) ≤ 2*Real.exp (-u) := by
    have hW := measurable_stripePrefixWeight he hw (g k)
    have hcap' : ∀ᵐ o ∂P, F (g k) o ∈ Icc 0 B := hcap.mono fun o ho => by
      by_cases h : e o ≤ g k <;> simp [F, stripePrefixWeight, h, hw₀, ho, hB.le]
    have hI : Integrable (fun o => w o ^ 2) P := Integrable.of_mem_Icc 0 (B^2)
      (hw.pow_const 2).aemeasurable (hcap.mono fun o ho =>
        ⟨sq_nonneg _, pow_le_pow_left₀ (hw₀ o) ho 2⟩)
    have hsq' : (∫ o, F (g k) o ^ 2 ∂P) ≤ V :=
      (integral_mono_of_nonneg (ae_of_all _ fun o => sq_nonneg (F (g k) o)) hI
        (ae_of_all _ fun o => by
          by_cases h : e o ≤ g k <;> simp [F, stripePrefixWeight, h, sq_nonneg])).trans hsq
    exact stripe_iid_weight_bernstein hW hB hV hu hcap' hsq' n
  have hcover : {row | ∃ t ∈ Icc (0 : ℝ) 1, R+B <
      |(∑ i, F t (row i)) - n*(∫ o, F t o ∂P)|} ⊆ ⋃ k, D k := by
    rintro row ⟨t, ht, hbad⟩
    by_contra hc
    have hgood (k : Fin (n+1)) :
        |(∑ i, F (g k) (row i)) - n*(∫ o, F (g k) o ∂P)| ≤ R :=
      (lt_of_not_ge fun hk => hc (mem_iUnion.mpr ⟨k, hk⟩)).le
    obtain ⟨i, j, hi, hj, hij⟩ := hg t ht
    have hround := stripe_prefix_rounding he hw hB.le (hcap.mono fun o ho => ⟨hw₀ o, ho⟩)
      row (fun k => hw₀ (row k)) hi hj (hgood i) (hgood j)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hgap : (n : ℝ)*(B*(P.map e).real (Ioc (g i) (g j))) ≤ B := calc
      _ ≤ (n : ℝ)*(B*(1/(n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hij hB.le) hnR.le
      _ = B := by field_simp
    exact (not_lt_of_ge (hround.trans (add_le_add_left hgap R))) hbad
  exact (measureReal_mono hcover).trans ((measureReal_iUnion_fintype_le D).trans
    (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin (n+1)))) => hD k))

/-- Both signs use the same grid and the same bound on the full second moment. -/
theorem stripe_signed_prefix_bernstein {e w : α → ℝ} (he : Measurable e) (hw : Measurable w)
    [NoAtoms (P.map e)] (hunit : ∀ o, e o ∈ Ioo (0 : ℝ) 1)
    {B V u : ℝ} (hB : 0 < B) (hV : 0 ≤ V) (hu : 0 < u)
    (hcap : ∀ᵐ o ∂P, |w o| ≤ B) (hsq : (∫ o, w o ^ 2 ∂P) ≤ V)
    {n : ℕ} (hn : 0 < n) :
    (Measure.pi (fun _ : Fin n => P)).real {row | ∃ t ∈ Icc (0 : ℝ) 1,
      2*(2*Real.sqrt ((n : ℝ)*V*u)+2*B*u+B) <
        |(∑ i, stripePrefixWeight e w t (row i)) -
          n*(∫ o, stripePrefixWeight e w t o ∂P)|} ≤
      4*((n+1 : ℕ) : ℝ)*Real.exp (-u) := by
  let Q := Measure.pi (fun _ : Fin n => P)
  let R := 2*Real.sqrt ((n : ℝ)*V*u)+2*B*u+B
  let p (o : α) := max (w o) 0
  let q (o : α) := max (-w o) 0
  have hp : Measurable p := hw.max measurable_const
  have hq : Measurable q := hw.neg.max measurable_const
  have hp₀ (o : α) : 0 ≤ p o := le_max_right _ _
  have hq₀ (o : α) : 0 ≤ q o := le_max_right _ _
  have hpa (o : α) : p o ≤ |w o| := max_le (le_abs_self _) (abs_nonneg _)
  have hqa (o : α) : q o ≤ |w o| := max_le (neg_le_abs _) (abs_nonneg _)
  have hI : Integrable (fun o => w o ^ 2) P := by
    apply Integrable.of_mem_Icc 0 (B^2) (hw.pow_const 2).aemeasurable
    filter_upwards [hcap] with o ho
    exact ⟨sq_nonneg _, (sq_abs (w o)).ge.trans
      (pow_le_pow_left₀ (abs_nonneg _) ho 2)⟩
  have hsq' {f : α → ℝ} (hf : ∀ o, 0 ≤ f o) (ha : ∀ o, f o ≤ |w o|) :
      (∫ o, f o ^ 2 ∂P) ≤ V := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun o => sq_nonneg (f o)) hI
      (ae_of_all _ fun o => ?_)).trans hsq
    exact (pow_le_pow_left₀ (hf o) (ha o) 2).trans_eq (sq_abs (w o))
  have hpart {f : α → ℝ} (hf : Measurable f) (hf₀ : ∀ o, 0 ≤ f o)
      (ha : ∀ o, f o ≤ |w o|) (t : ℝ) : Integrable (stripePrefixWeight e f t) P := by
    apply Integrable.of_mem_Icc 0 B (measurable_stripePrefixWeight he hf t).aemeasurable
    filter_upwards [hcap] with o ho
    by_cases h : e o ≤ t <;> simp [stripePrefixWeight, h, hf₀, (ha o).trans ho, hB.le]
  let C (w : α → ℝ) (t : ℝ) (row : Fin n → α) :=
    (∑ i, stripePrefixWeight e w t (row i)) - n*(∫ o, stripePrefixWeight e w t o ∂P)
  have hsplit (t : ℝ) (row : Fin n → α) : C w t row = C p t row - C q t row := by
    have heq (o : α) : stripePrefixWeight e w t o =
        stripePrefixWeight e p t o - stripePrefixWeight e q t o := by
      by_cases h : e o ≤ t
      · by_cases ho : 0 ≤ w o
        · simp [stripePrefixWeight, h, p, q, max_eq_left ho, max_eq_right (neg_nonpos.mpr ho)]
        · have hneg := le_of_not_ge ho
          simp [stripePrefixWeight, h, p, q, max_eq_right hneg, max_eq_left (neg_nonneg.mpr hneg)]
      · simp [stripePrefixWeight, h]
    unfold C
    simp_rw [heq]
    rw [Finset.sum_sub_distrib, integral_sub (hpart hp hp₀ hpa t) (hpart hq hq₀ hqa t)]
    ring
  let D (f : α → ℝ) : Set (Fin n → α) := {row | ∃ t ∈ Icc (0 : ℝ) 1, R < |C f t row|}
  have hfail {f : α → ℝ} (hf : Measurable f) (hf₀ : ∀ o, 0 ≤ f o)
      (ha : ∀ o, f o ≤ |w o|) : Q.real (D f) ≤ ((n+1 : ℕ) : ℝ)*(2*Real.exp (-u)) :=
    stripe_prefix_bernstein he hf hunit hf₀ hB hV hu
      (hcap.mono fun o ho => (ha o).trans ho) (hsq' hf₀ ha) hn
  have hsub : {row | ∃ t ∈ Icc (0 : ℝ) 1, 2*R < |C w t row|} ⊆ D p ∪ D q := by
    rintro row ⟨t, ht, hb⟩
    by_contra h
    have h₁ : |C p t row| ≤ R := le_of_not_gt fun h' => h (Or.inl ⟨t, ht, h'⟩)
    have h₂ : |C q t row| ≤ R := le_of_not_gt fun h' => h (Or.inr ⟨t, ht, h'⟩)
    rw [hsplit] at hb
    linarith [abs_sub (C p t row) (C q t row)]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (by linarith [hfail hp hp₀ hpa, hfail hq hq₀ hqa]))

#print axioms stripe_prefix_bernstein
#print axioms stripe_signed_prefix_bernstein

end
end GW.LEANFULLB
