import GW.LEANJ4C.Boundary
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Every positive weight superlevel in a finite marked row is an exact prefix. -/

open Set MeasureTheory
open scoped BigOperators

namespace GW.LEANJ4C

/-- Integrate over weight levels. Inserting the evaluation coordinate in
each finite superlevel guarantees a valid prefix even with no visit there.
A maximum coordinate includes every tied jump at once. -/
theorem weighted_prefix_of_antitone {ι : Type*} [Fintype ι]
    (t b : ι → ℝ) (q : ℝ → ℝ) (e u D : ℝ) (heu : e ≤ u) (htu : ∀ i, t i ≤ u)
    (hq : Antitone q) (hq₀ : ∀ i, 0 ≤ q (t i)) (hqcap : ∀ i, q (t i) ≤ q e)
    (hqe : 0 ≤ q e)
    (hprefix : ∀ c ∈ Icc e u, D ≤ ∑ i, if t i ≤ c then b i else 0) :
    q e * D ≤ ∑ i, q (t i) * b i := by
  classical
  let A := Ioc 0 (q e)
  let K (i : ι) : Set ℝ := Ioc 0 (q (t i))
  let g (i : ι) := (K i).indicator (fun _ : ℝ => b i)
  have hKA (i : ι) : K i ⊆ A := Ioc_subset_Ioc_right (hqcap i)
  have hgi (i : ι) : IntegrableOn (g i) A := by
    apply Integrable.integrableOn
    exact (integrableOn_const.2 (Or.inr (by simp [K]))).integrable_indicator
      measurableSet_Ioc
  have hIg (i : ι) : (∫ v in A, g i v) = q (t i) * b i := by
    rw [show g i = (K i).indicator (fun _ : ℝ => b i) from rfl, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (hKA i), setIntegral_const]
    simp [measureReal_def, K, Real.volume_Ioc, ENNReal.toReal_ofReal (hq₀ i)]
  have hpt (v : ℝ) (hv : v ∈ A) : D ≤ ∑ i, g i v := by
    let cuts := insert e ((Finset.univ.filter fun i => v ≤ q (t i)).image t)
    have hne : cuts.Nonempty := ⟨e, Finset.mem_insert_self ..⟩
    let c := cuts.max' hne
    have hc : c ∈ cuts := Finset.max'_mem cuts hne
    have hce : e ≤ c := Finset.le_max' _ _ (Finset.mem_insert_self ..)
    have hcu : c ≤ u := by
      rcases Finset.mem_insert.mp hc with h | h
      · exact h.trans_le heu
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        exact hi ▸ htu i
    have hcv : v ≤ q c := by
      rcases Finset.mem_insert.mp hc with h | h
      · exact h ▸ hv.2
      · obtain ⟨i, hi, hit⟩ := Finset.mem_image.mp h
        exact hit ▸ (Finset.mem_filter.mp hi).2
    refine (hprefix c ⟨hce,hcu⟩).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have hi : t i ≤ c ↔ v ≤ q (t i) := ⟨fun h => hcv.trans (hq h), fun h =>
      Finset.le_max' _ _ (Finset.mem_insert_of_mem <| Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)⟩
    have hi' : v ∈ K i ↔ t i ≤ c := and_iff_right hv.1 |>.trans hi.symm
    simp [g, indicator, hi']
  calc
    q e * D = ∫ _ in A, D := by
      rw [setIntegral_const]
      simp [measureReal_def, A, Real.volume_Ioc, ENNReal.toReal_ofReal hqe]
    _ ≤ ∫ v in A, ∑ i, g i v := by
      apply setIntegral_mono_on (integrableOn_const.2 (Or.inr (by simp [A])))
        (integrable_finset_sum _ fun i _ => hgi i) measurableSet_Ioc hpt
    _ = ∑ i, q (t i) * b i := by
      rw [integral_finset_sum _ fun i _ => hgi i]
      exact Finset.sum_congr rfl fun i _ => hIg i

open LEANG1 LEANMIX LeanHalv LEANSW

/-- Unscaled retained prefix with one (1/r) subtraction per discarded lower visit. -/
noncomputable def boundaryPrefix {n : ℕ} (s : Sample n) (F w : ℝ → ℝ)
    (W B : Set ℝ) (r c : ℝ) : ℝ := by
  classical
  exact ∑ i, (((boundaryMark F W B (reduce (s i))).map fun (t,m) =>
    if t ≤ c then m.score (w t) else 0).getD 0 -
    ((boundaryShort W B (reduce (s i))).map fun t =>
      if t ≤ c then 1 / r else 0).getD 0)

/-- Terminal damping plus the clipped part of the short-mark penalty. -/
noncomputable def boundaryPenalty {n : ℕ} (s : Sample n) (F w : ℝ → ℝ)
    (W B : Set ℝ) (H : Fin n → ℝ → ℝ) (x r η : ℝ) : ℝ :=
  ∑ i, (((boundaryMark F W B (reduce (s i))).map fun (t,_) =>
    r * H i t * Real.exp (-(w t - x) / r)).getD 0 +
    ((boundaryShort W B (reduce (s i))).map fun _ => η / r).getD 0)

/-- The finite directional implication of Proposition 11 on the actual
fit fibre. The deterministic evaluation point can lie between visits. -/
theorem strict_right_of_sample_prefix {n : ℕ} {s : Sample n} {F : ℝ → ℝ}
    (hF : F ∈ fits s) {l e u x r η D : ℝ} (heu : e ≤ u) (hr : 0 < r)
    (hη₁ : η ≤ 1) (hone : psi x r η 1 = 0)
    (hstop : psi x r η (F u) = 0) {B : Set ℝ} (hWB : Ico l u ⊆ B)
    (w : ℝ → ℝ) (H : Fin n → ℝ → ℝ)
    (hret : ∀ i t m, boundaryMark F (Ico l u) B (reduce (s i)) = some (t,m) →
      psi x r η (F t) * m.score (w t) -
        r * H i t * Real.exp (-(w t - x) / r) ≤ psi x r η (F t) * m.score (F t))
    (hprefix : ∀ c ∈ Icc e u, D ≤ boundaryPrefix s F w (Ico l u) B r c)
    (hpen : boundaryPenalty s F w (Ico l u) B H x r η < (1-η) * D) :
    x < F e := by
  classical
  by_contra! he
  let q (t : ℝ) := psi x r η (F t)
  have hq : Antitone q := (psi_antitone hr).comp_monotone hF.1.1
  have hqe : q e = 1-η := psi_plateau he hη₁
  have hq₀ (t : ℝ) : 0 ≤ q t := psi_nonneg ..
  have hqcap (t : ℝ) : q t ≤ q e := by
    rw [hqe]
    unfold q psi damping
    have he : Real.exp (-(max (F t - x) 0) / r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right ..)) hr.le)
    exact max_le (sub_le_sub_right he η) (sub_nonneg.mpr hη₁)
  let W := Ico l u
  let A (i : Fin n) := boundaryMark F W B (reduce (s i))
  let C (i : Fin n) := boundaryShort W B (reduce (s i))
  have ha (i : Fin n) (v : ℝ) (m : Mark) (h : A i = some (v,m)) : v ∈ W := by
    change boundaryMark F W B (reduce (s i)) = some (v,m) at h
    generalize reduce (s i) = cell at h
    rcases cell with a | (⟨a,b⟩ | b)
    · by_cases ha : a ∈ W <;> simp_all [boundaryMark]
    · by_cases ha : a ∈ W ∧ b ∉ B <;> by_cases hb : b ∈ W ∧ a ∉ B <;>
        simp_all [boundaryMark]
    · by_cases hb : b ∈ W <;> simp_all [boundaryMark]
  have hc (i : Fin n) (v : ℝ) (h : C i = some v) : v ∈ W := by
    change boundaryShort W B (reduce (s i)) = some v at h
    generalize reduce (s i) = cell at h
    rcases cell with a | (⟨a,b⟩ | b)
    · simp [boundaryShort] at h
    · by_cases ha : a ∈ W ∧ b ∈ B <;> simp_all [boundaryShort]
    · simp [boundaryShort] at h
  let t : Fin n ⊕ Fin n → ℝ := Sum.elim
    (fun i => ((A i).map Prod.fst).getD e) (fun i => (C i).getD e)
  let b : Fin n ⊕ Fin n → ℝ := Sum.elim
    (fun i => ((A i).map fun (t,m) => m.score (w t)).getD 0)
    (fun i => ((C i).map fun _ => -(1/r)).getD 0)
  have ht (i) : t i ≤ u := by
    rcases i with i | i
    · cases h : A i with
      | none => simpa [t,h] using heu
      | some tm => simpa [t,h] using (ha i tm.1 tm.2 (by simpa using h)).2.le
    · cases h : C i with
      | none => simpa [t,h] using heu
      | some v => simpa [t,h] using (hc i v h).2.le
  have hprefix' (c : ℝ) (hcu : c ∈ Icc e u) : D ≤ ∑ i, if t i ≤ c then b i else 0 := by
    have heq : (∑ i, if t i ≤ c then b i else 0) = boundaryPrefix s F w W B r c := by
      rw [Fintype.sum_sum_type]
      unfold boundaryPrefix
      rw [Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        cases h : A i with
        | none => simp [t,b,A,h, show boundaryMark F W B (reduce (s i)) = none from h]
        | some tm =>
          obtain ⟨v,m⟩ := tm
          change A i = some (v,m) at h
          simp [t,b,h, show boundaryMark F W B (reduce (s i)) = some (v,m) from h]
      · apply Finset.sum_congr rfl
        intro i _
        change (if t (.inr i) ≤ c then b (.inr i) else 0) = _
        cases h : C i with
        | none => simp [t,b,h, show boundaryShort W B (reduce (s i)) = none from h]
        | some v => by_cases hv : v ≤ c <;>
          simp [t,b,h,hv, show boundaryShort W B (reduce (s i)) = some v from h]
    rw [heq]
    exact hprefix c hcu
  have hmargin := weighted_prefix_of_antitone t b q e u D heu ht hq
    (fun _ => hq₀ _) (fun _ => hqcap _) (hq₀ e) hprefix'
  have hop := fit_retained_direction hF hr hone hstop hWB w H hret
  have heq :
      (∑ i, q (t i) * b i) - boundaryPenalty s F w W B H x r η =
        ∑ i, (((A i).map fun (t,m) =>
          q t * m.score (w t) - r * H i t * Real.exp (-(w t - x) / r)).getD 0 -
          ((C i).map fun t => (q t + η) / r).getD 0) := by
    rw [Fintype.sum_sum_type]
    unfold boundaryPenalty
    change (∑ i, q (t (.inl i)) * b (.inl i)) + (∑ i, q (t (.inr i)) * b (.inr i)) -
      (∑ i, (((A i).map _).getD 0 + ((C i).map _).getD 0)) = _
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases ha' : A i with
    | none =>
      cases hc' : C i <;> simp [t,b,ha',hc',add_div,div_eq_mul_inv]
      all_goals ring
    | some tm =>
      obtain ⟨v,m⟩ := tm
      cases hc' : C i <;> simp [t,b,ha',hc',add_div,div_eq_mul_inv]
      all_goals ring
  rw [hqe] at hmargin
  have hnonpos : (∑ i, q (t i) * b i) - boundaryPenalty s F w W B H x r η ≤ 0 := by
    rw [heq]
    exact hop
  linarith

#print axioms weighted_prefix_of_antitone
#print axioms strict_right_of_sample_prefix

end GW.LEANJ4C
