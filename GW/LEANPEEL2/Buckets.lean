import GW.LEANPEEL2.Assembly
import Mathlib.Data.Finset.Sort

/-! Ordered buckets for the finite one-sided likelihood comparison. -/

open Set
open scoped BigOperators

namespace GW.LEANPEEL2

open LEANG1 LEANMIX LEANJ4C LeanHalv LEANP11

noncomputable section

/-- Sort the distinct marked coordinates together with the evaluation point.
Tied marks are summed in one increment, so every tested prefix is an actual
real-coordinate prefix, even if the evaluation point has no mark. -/
theorem directionalBuckets_of_marks {ι : Type*} [Fintype ι]
    (t B : ι → ℝ) {F score : ℝ → ℝ} (hF : Monotone F)
    {l e u x r η a P penalty derivative : ℝ}
    (hr : 0 < r) (htu : ∀ i, t i ≤ u) (heu : e ≤ u)
    (hea : a ≤ (e-l)/r) (huP : (u-l)/r ≤ P)
    (hscore : ∀ c ∈ Icc e u, score ((c-l)/r) = ∑ i, if t i ≤ c then B i else 0)
    (hdir : (∑ i, psi x r η (F (t i)) * B i) - penalty ≤ derivative)
    (hopt : derivative ≤ 0) :
    Nonempty (DirectionalBuckets score (F e) x r η a P penalty) := by
  classical
  let C := insert e (Finset.univ.image t)
  let m := C.card
  let iso := C.orderIsoOfFin (rfl : C.card = m)
  have he : e ∈ C := Finset.mem_insert_self ..
  have ht (i : ι) : t i ∈ C :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  let ie := iso.symm ⟨e, he⟩
  let ix (i : ι) := iso.symm ⟨t i, ht i⟩
  let k := ie.val + 1
  have hk : 0 < k := Nat.succ_pos _
  have hkm : k ≤ m := ie.isLt
  let index (j : ℕ) : Fin m := ⟨min j (m-1), by have := ie.isLt; omega⟩
  let c (j : ℕ) : ℝ := (iso (index j)).val
  have hindex {j : ℕ} (hj : j < m) : (index j).val = j := by
    change min j (m-1) = j
    exact min_eq_left (by omega)
  have hc : Monotone c := fun i j hij =>
    iso.monotone (show index i ≤ index j from min_le_min_right _ hij)
  have hce : c (k-1) = e := by
    have hidx : index (k-1) = ie := Fin.ext (by rw [hindex (by omega)]; simp [k])
    simp [c, hidx, ie]
  have hct (i : ι) : c (ix i).val = t i := by
    have hidx : index (ix i).val = ix i := Fin.ext (hindex (ix i).isLt)
    simp [c, hidx, ix]
  have hcu (j : ℕ) : c j ≤ u := by
    rcases Finset.mem_insert.mp (iso (index j)).property with hj | hj
    · exact hj.trans_le heu
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
      change (iso (index j)).val ≤ u
      rw [← hi]
      exact htu i
  let inc (j : ℕ) := ∑ i, if (ix i).val = j then B i else 0
  have hsum (g : ℕ → ℝ) (j : ℕ) :
      (∑ v ∈ Finset.range j, g v * inc v) =
        ∑ i, if (ix i).val < j then g (ix i).val * B i else 0 := by
    calc
      _ = ∑ i, ∑ v ∈ Finset.range j, if (ix i).val = v then g v * B i else 0 := by
        simp only [inc, Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : (ix i).val < j
        · rw [if_pos hi, Finset.sum_eq_single_of_mem (ix i).val (Finset.mem_range.mpr hi)]
          · simp
          · intro v _ hv
            simp [Ne.symm hv]
        · rw [if_neg hi]
          apply Finset.sum_eq_zero
          intro v hv
          have hne : (ix i).val ≠ v := fun heq => hi (heq.symm ▸ Finset.mem_range.mp hv)
          simp [hne]
  refine ⟨{
    m := m
    k := k
    level := F ∘ c
    increment := inc
    length := fun j => (c (j-1)-l)/r
    derivative := derivative
    k_pos := hk
    k_le := hkm
    level_mono := hF.comp hc
    point_value := congrArg F hce
    length_mem := ?_
    prefix_eq := ?_
    direction_le := ?_
    optimality := hopt }⟩
  · intro j hj _
    have hle : e ≤ c (j-1) := by
      rw [← hce]
      exact hc (by omega : k-1 ≤ j-1)
    exact ⟨hea.trans (div_le_div_of_nonneg_right (sub_le_sub_right hle _) hr.le),
      (div_le_div_of_nonneg_right (sub_le_sub_right (hcu _) _) hr.le).trans huP⟩
  · intro j hj hjm
    have hj₀ : 0 < j := hk.trans_le hj
    have hj' : j-1 < m := by omega
    have hle : e ≤ c (j-1) := by
      rw [← hce]
      exact hc (by omega : k-1 ≤ j-1)
    rw [hscore _ ⟨hle, hcu _⟩]
    unfold LeanHalv.prefix
    have h := hsum (fun _ => 1) j
    simp only [one_mul] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    have hi : t i ≤ c (j-1) ↔ (ix i).val < j := by
      rw [← hct i]
      change (iso (index (ix i).val)).val ≤ (iso (index (j-1))).val ↔ _
      change iso (index (ix i).val) ≤ iso (index (j-1)) ↔ _
      rw [iso.le_iff_le]
      change (index (ix i).val).val ≤ (index (j-1)).val ↔ _
      rw [hindex (ix i).isLt, hindex hj']
      omega
    simp only [hi]
  · simp only [Function.comp_apply]
    rw [hsum]
    have hlt (i : ι) : (ix i).val < m := (ix i).isLt
    simpa only [if_pos (hlt _), hct] using hdir

/-- The terminal penalty is unchanged when the fitted partner values are
replaced by the identity. The retained coordinate and discarded indicator
depend solely on the observed row. -/
theorem boundaryPenalty_eq_oracle {n : ℕ} (s : Sample n) (F w : ℝ → ℝ)
    (W B : Set ℝ) (H : Fin n → ℝ → ℝ) (x r η : ℝ) :
    boundaryPenalty s F w W B H x r η = boundaryPenalty s id w W B H x r η := by
  classical
  unfold boundaryPenalty
  apply Finset.sum_congr rfl
  intro i _
  generalize reduce (s i) = cell
  rcases cell with a | (⟨a,b⟩ | b)
  · by_cases h : a ∈ W <;> simp [boundaryMark, h]
  · by_cases ha : a ∈ W ∧ b ∉ B <;> by_cases hb : b ∈ W ∧ a ∉ B <;>
      simp [boundaryMark, ha, hb]
  · by_cases h : b ∈ W <;> simp [boundaryMark, h]

private theorem boundaryMark_mem {F : ℝ → ℝ} {W B : Set ℝ} {c : Cell}
    {t : ℝ} {m : LEANSW.Mark} (h : boundaryMark F W B c = some (t,m)) : t ∈ W := by
  classical
  rcases c with a | (⟨a,b⟩ | b)
  · by_cases ha : a ∈ W <;> simp_all [boundaryMark]
  · by_cases ha : a ∈ W ∧ b ∉ B <;> by_cases hb : b ∈ W ∧ a ∉ B <;>
      simp_all [boundaryMark]
  · by_cases hb : b ∈ W <;> simp_all [boundaryMark]

private theorem boundaryShort_mem {W B : Set ℝ} {c : Cell} {t : ℝ}
    (h : boundaryShort W B c = some t) : t ∈ W := by
  classical
  rcases c with a | (⟨a,b⟩ | b)
  · simp [boundaryShort] at h
  · by_cases ha : a ∈ W ∧ b ∈ B <;> simp_all [boundaryShort]
  · simp [boundaryShort] at h

/-- Construct the exact buckets used by the dyadic crossing theorem,
including its scaled penalty. The deterministic comparison of each
retained score to its fitted derivative is the supplied row gap bound. -/
theorem directionalBuckets_of_sample {n : ℕ} {s : Sample n}
    {F : ℝ → ℝ} (hF : F ∈ fits s) {l e u x r η a P : ℝ}
    (hr : 0 < r) (heu : e ≤ u) (hea : a ≤ (e-l)/r) (huP : (u-l)/r ≤ P)
    (hone : psi x r η 1 = 0) (hstop : psi x r η (F u) = 0)
    {C : Set ℝ} (hWC : Ico l u ⊆ C)
    (w : ℝ → ℝ) (H : Fin n → ℝ → ℝ)
    (hret : ∀ i t m, boundaryMark F (Ico l u) C (reduce (s i)) = some (t,m) →
      psi x r η (F t) * m.score (w t) -
        r * H i t * Real.exp (-(w t - x) / r) ≤ psi x r η (F t) * m.score (F t)) :
    Nonempty (DirectionalBuckets
      (fun p => r * boundaryPrefix s F w (Ico l u) C r (l+r*p))
      (F e) x r η a P (r * boundaryPenalty s id w (Ico l u) C H x r η)) := by
  classical
  let W := Ico l u
  let A (i : Fin n) := boundaryMark F W C (reduce (s i))
  let D (i : Fin n) := boundaryShort W C (reduce (s i))
  let t : Fin n ⊕ Fin n → ℝ := Sum.elim
    (fun i => ((A i).map Prod.fst).getD e) (fun i => (D i).getD e)
  let B : Fin n ⊕ Fin n → ℝ := Sum.elim
    (fun i => r * ((A i).map fun (v,m) => m.score (w v)).getD 0)
    (fun i => ((D i).map fun _ => (-1 : ℝ)).getD 0)
  have htu (i : Fin n ⊕ Fin n) : t i ≤ u := by
    rcases i with i | i
    · cases h : A i with
      | none => simpa [t,h] using heu
      | some tm =>
        have hm : tm.1 ∈ W := boundaryMark_mem h
        simpa [t,h] using hm.2.le
    · cases h : D i with
      | none => simpa [t,h] using heu
      | some v =>
        have hm : v ∈ W := boundaryShort_mem h
        simpa [t,h] using hm.2.le
  refine directionalBuckets_of_marks t B hF.1.1 hr htu heu hea huP
    (derivative := 0) ?_ ?_ le_rfl
  · intro c _
    rw [show l + r*((c-l)/r) = c by field_simp [hr.ne'],
      scaled_boundaryPrefix_eq s F w W C hr.ne', Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases ha : A i with
    | none =>
      cases hd : D i with
      | none => simp [fittedRow, shortRow, t, B, show boundaryMark F W C (reduce (s i)) = _ from ha,
          show boundaryShort W C (reduce (s i)) = _ from hd, ha, hd]
      | some v =>
        by_cases hv : v ≤ c <;> simp [fittedRow, shortRow, t, B, show boundaryMark F W C (reduce (s i)) = _ from ha,
          show boundaryShort W C (reduce (s i)) = _ from hd, ha, hd, hv]
    | some tm =>
      obtain ⟨v,m⟩ := tm
      change A i = some (v,m) at ha
      cases hd : D i with
      | none =>
        by_cases hv : v ≤ c <;> simp [fittedRow, shortRow, t, B, show boundaryMark F W C (reduce (s i)) = _ from ha,
          show boundaryShort W C (reduce (s i)) = _ from hd, ha, hd, hv]
      | some d =>
        by_cases hv : v ≤ c <;> by_cases hd' : d ≤ c <;>
          simp [fittedRow, shortRow, t, B, show boundaryMark F W C (reduce (s i)) = _ from ha,
          show boundaryShort W C (reduce (s i)) = _ from hd, ha, hd, hv, hd', sub_eq_add_neg]
  · rw [← boundaryPenalty_eq_oracle s F w W C H x r η, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    have h := mul_nonpos_of_nonneg_of_nonpos hr.le
      (fit_retained_direction hF hr hone hstop hWC w H hret)
    rw [Finset.mul_sum] at h
    refine le_trans ?_ h
    rw [boundaryPenalty, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply le_of_eq
    cases ha : A i with
    | none =>
      cases hd : D i <;>
        simp [t, B, W, show boundaryMark F (Ico l u) C (reduce (s i)) = _ from ha,
          show boundaryShort (Ico l u) C (reduce (s i)) = _ from hd, ha, hd, hr.ne']
      all_goals try field_simp [hr.ne']
      all_goals ring
    | some tm =>
      obtain ⟨v,m⟩ := tm
      change A i = some (v,m) at ha
      cases hd : D i <;>
        simp [t, B, W, show boundaryMark F (Ico l u) C (reduce (s i)) = _ from ha,
          show boundaryShort (Ico l u) C (reduce (s i)) = _ from hd, ha, hd, hr.ne']
      all_goals try field_simp [hr.ne']
      all_goals ring

#print axioms directionalBuckets_of_marks
#print axioms boundaryPenalty_eq_oracle
#print axioms directionalBuckets_of_sample

end
end GW.LEANPEEL2
