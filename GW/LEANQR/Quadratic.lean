import GW.LEANBRK2.Compact
import GW.LEANJ4C.Quadratic
import GW.LEANP13.Majorant

/-! The actual reciprocal remainder on the disjoint retained cells. -/

open MeasureTheory Set Finset Filter
open scoped ENNReal Topology

namespace GW.LEANQR

open LEANMIX LEANG1 LEANINT2 LEANBRK LEANBRK2 LEANJ4B

noncomputable section

/-- The exact signed middle-score difference on the same retained cells
and cut as the decoded linear term. The test level may vary with the
local visit. -/
def retainedDifference {N : ℕ} (B : Fin N → RetainedBand)
    (a ℓ s t : ℝ) (F w : ℝ → ℝ) (o : Observation) : ℝ :=
  ∑ j, (retainedCell B a ℓ j ∩ (fun x => (visits (B j).upper x).1) ⁻¹' Ioc s t).indicator
    (fun x =>
      let u := (visits (B j).upper x).1
      let v := (visits (B j).upper x).2
      (w u - F v)⁻¹ - (w u - v)⁻¹) o

/-- The signed linear term centered by `compact_retained_centered`. -/
def retainedLinear {N : ℕ} (B : Fin N → RetainedBand)
    (a ℓ s t y : ℝ) (F : ℝ → ℝ) (o : Observation) : ℝ :=
  ∑ j, (retainedCell B a ℓ j).indicator
    (fun x => (B j).amplitude * (B j).score a ℓ s t y F x) o

/-- Geometric buffering alone puts the fitted and oracle gaps on the same
side of zero, even for discontinuous fitted representatives. -/
theorem same_side_of_buffer {x v f y b m H : ℝ} (hb : 0 < b) (hH : 4 * H ≤ b)
    (hx : |x-y| + m ≤ H) (hf : |f-v| ≤ m) (hv : b ≤ |v-y|) :
    (v < x ∧ f < x) ∨ (x < v ∧ x < f) := by
  have hm := (abs_nonneg _).trans hf
  have hx' := abs_le.mp (show |x-y| ≤ H-m by linarith)
  have hf' := abs_le.mp hf
  rcases le_total v y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hv
    exact Or.inl ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hv
    exact Or.inr ⟨by linarith, by linarith⟩

/-- The same data-only majorant is used in the pathwise bound, its
expectation and the Markov exception. -/
def quadraticEnvelope {n : ℕ} (l u y b r m H : ℝ) (K : ℕ) (row : Sample n) : ℝ≥0∞ :=
  let d (k : ℕ) := b * (2:ℝ)^k
  ENNReal.ofReal r * ∑ k ∈ range K, ENNReal.ofReal (6*m*H / d k^3) *
    (shortCount (Ioo l u) (Icc (y+d k) (y+2*d k)) row +
     shortCount (Ioo l u) (Icc (y-2*d k) (y-d k)) row)

theorem quadraticEnvelope_measurable (n : ℕ) (l u y b r m H : ℝ) (K : ℕ) :
    Measurable (quadraticEnvelope (n := n) l u y b r m H K) := by
  have hcount (S : Set ℝ) (hS : MeasurableSet S) :
      Measurable (shortCount (n := n) (Ioo l u) S) := by
    have hW : MeasurableSet (Ioo l u) := measurableSet_Ioo
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_const.indicator
        (LEANH1.measurableSet_marked ((hW.prod hS).union (hS.prod hW)))).comp
        (measurable_pi_apply i)
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ =>
    measurable_const.mul ((hcount _ measurableSet_Icc).add (hcount _ measurableSet_Icc)))

/-- One data-only envelope dominates the quadratic error for every fitting
representative and every cut in the open parent, using the same weights
as the actual-law expectation in LEANJ4C. -/
theorem retained_quadratic {n N : ℕ} (row : Sample n) (B : Fin N → RetainedBand)
    (a ℓ s t y l u r : ℝ) (F w : ℝ → ℝ) (K : ℕ) {b m H : ℝ}
    (hr : 0 ≤ r) (hb : 0 < b) (hm : 0 ≤ m) (hH : 4 * H ≤ b)
    (hcut : Ioc s t ⊆ Ioo l u) (hw : ∀ x ∈ Ioc s t, |w x-y| + m ≤ H)
    (hfit : ∀ j v, v ∈ (B j).interval → |F v-v| ≤ m)
    (hpartner : ∀ j v, v ∈ (B j).interval →
      b ≤ |v-y| ∧ ∃ k ∈ range K, b * (2:ℝ)^k ≤ |v-y| ∧ |v-y| ≤ 2*(b*(2:ℝ)^k)) :
    ENNReal.ofReal (r * |∑ i, (retainedDifference B a ℓ s t F w (row i) -
      retainedLinear B a ℓ s t y F (row i))|) ≤ quadraticEnvelope l u y b r m H K row := by
  classical
  unfold quadraticEnvelope
  let d (k : ℕ) := b * (2:ℝ)^k
  let U := Ioo l u
  let P k := Icc (y+d k) (y+2*d k)
  let Q k := Icc (y-2*d k) (y-d k)
  let C (V : Set ℝ) := LEANH1.marked 1 ((U ×ˢ V) ∪ (V ×ˢ U))
  let weight (k : ℕ) := ENNReal.ofReal (6*m*H / d k^3)
  let p (o : Observation) :=
    retainedDifference B a ℓ s t F w o - retainedLinear B a ℓ s t y F o
  have hpoint (o : Observation) :
      ENNReal.ofReal |p o| ≤
        ∑ k ∈ range K, weight k * ((C (P k)).indicator (fun _ => 1) o +
          (C (Q k)).indicator (fun _ => 1) o) := by
    by_cases h : ∃ j, o ∈ retainedCell B a ℓ j
    · obtain ⟨j, hj⟩ := h
      have hne (k : Fin N) (hkj : k ≠ j) : o ∉ retainedCell B a ℓ k :=
        fun hk => Set.disjoint_left.mp (disjoint_retainedCell B a ℓ hkj) hk hj
      have hj' : o ∈ (B j).rows a ℓ := hj.1
      let u' := (visits (B j).upper o).1
      let v := (visits (B j).upper o).2
      have hv : v ∈ (B j).interval := hj'.2.2
      have hzero (k : Fin N) (hkj : k ≠ j) :
          o ∉ retainedCell B a ℓ k ∩ (fun x => (visits (B k).upper x).1) ⁻¹' Ioc s t :=
        fun hk => hne k hkj hk.1
      have hdiff : retainedDifference B a ℓ s t F w o =
          if u' ∈ Ioc s t then (w u' - F v)⁻¹ - (w u' - v)⁻¹ else 0 := by
        unfold retainedDifference
        rw [Finset.sum_eq_single j (fun k _ hkj => indicator_of_not_mem (hzero k hkj) _)
          (fun h => (h (mem_univ j)).elim)]
        by_cases ht : u' ∈ Ioc s t <;> simp [u', v, ht, hj]
      have hlin : retainedLinear B a ℓ s t y F o =
          if u' ∈ Ioc s t then (F v-v)/|v-y|^2 else 0 := by
        unfold retainedLinear
        rw [Finset.sum_eq_single j (fun k _ hkj => indicator_of_not_mem (hne k hkj) _)
          (fun h => (h (mem_univ j)).elim), indicator_of_mem hj]
        by_cases ht : u' ∈ Ioc s t
        · simpa only [if_pos ht] using retained_score_eq (B j) hj' ht
        · have hex : o ∉ eligible (B j).upper (Icc a (a+ℓ)) (B j).interval ∩
              (fun o => (visits (B j).upper o).1) ⁻¹' Ioc s t := fun h => ht h.2
          simp [RetainedBand.score, bandScore, indicator_of_not_mem hex, ht]
      by_cases ht : u' ∈ Ioc s t
      · obtain ⟨hbv, k, hk, hlo, hhi⟩ := hpartner j v hv
        have hlevel := hw _ ht
        have hH₀ : 0 ≤ H := (add_nonneg (abs_nonneg _) hm).trans hlevel
        have herror := hfit j v hv
        have hside := same_side_of_buffer hb hH hlevel herror hbv
        have he := LEANP13.linearization_error hm herror hlevel (hb.trans_le hbv) (hH.trans hbv)
        rw [← LEANP13.reciprocal_score_difference hside] at he
        have hd : 0 < d k := by dsimp [d]; positivity
        change d k ≤ |v-y| at hlo
        change |v-y| ≤ 2*d k at hhi
        have hwhere : o ∈ C (P k) ∨ o ∈ C (Q k) := by
          have hv' : v ∈ P k ∨ v ∈ Q k := by
            rcases le_total y v with h | h
            · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hlo hhi
              exact Or.inl ⟨by linarith, by linarith⟩
            · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hlo hhi
              exact Or.inr ⟨by linarith, by linarith⟩
          have hmem (A : Set ℝ) (hA : v ∈ A) : o ∈ C A := by
            refine ⟨hj'.1, ?_⟩
            have ht' := hcut ht
            rcases e : (B j).upper with _ | _
            · exact Or.inl ⟨by simpa [u', visits, orient, e] using ht',
                by simpa [v, visits, orient, e] using hA⟩
            · exact Or.inr ⟨by simpa [v, visits, orient, e] using hA,
                by simpa [u', visits, orient, e] using ht'⟩
          exact hv'.imp (hmem _) (hmem _)
        have hone : (1 : ℝ≥0∞) ≤ (C (P k)).indicator (fun _ => 1) o +
            (C (Q k)).indicator (fun _ => 1) o := by
          rcases hwhere with hp | hq
          · rw [indicator_of_mem hp]; exact le_self_add
          · rw [indicator_of_mem hq]; exact le_add_self
        dsimp only [p]
        rw [hdiff, hlin, if_pos ht, if_pos ht]
        calc
          _ ≤ weight k := ENNReal.ofReal_le_ofReal (he.trans
            (div_le_div_of_nonneg_left (by positivity) (pow_pos hd 3)
              (pow_le_pow_left₀ hd.le hlo 3)))
          _ ≤ _ := (le_mul_of_one_le_right' hone).trans
            (Finset.single_le_sum (f := fun j => weight j *
              ((C (P j)).indicator (fun _ => 1) o + (C (Q j)).indicator (fun _ => 1) o))
              (fun _ _ => zero_le _) hk)
      · simp [p, hdiff, hlin, ht]
    · push_neg at h
      simp [p, retainedDifference, retainedLinear, h]
  change ENNReal.ofReal (r * |∑ i, p (row i)|) ≤ _
  rw [ENNReal.ofReal_mul hr]
  apply mul_le_mul_left'
  refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  refine (Finset.sum_le_sum (fun i _ => hpoint (row i))).trans_eq ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rfl

/-- The scaled quadratic majorant has vanishing expectation on any fixed
Chernoff-window parent, with the manuscript fitting and cutoff scales. -/
theorem quadratic_rate {n K : ℕ} (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {l u y r L q M A B α : ℝ} (hlu : l ≤ u) (hr : 0 < r) (hL : 0 < L)
    (hq : 0 ≤ q) (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hscale : (n:ℝ) * r^3 * L = 1) (hlen : u-l ≤ q*r)
    (hcap : ∀ p, J p ≤ M)
    (hlocal : ∀ t ∈ Ioo l u, |t-y| ≤ r * L^α) :
    let b := r * L^α
    let h := r * L^(1/3 : ℝ)
    (∫⁻ row, quadraticEnvelope l u y b r (A*h) (B*h) K row ∂sampleLaw μ id n) ≤
      ENNReal.ofReal (144 * M * A * B * q * L^(-(1/3+α))) := by
  intro b h
  have hb : 0 < b := mul_pos hr (Real.rpow_pos_of_pos hL _)
  have hh : 0 ≤ h := mul_nonneg hr.le (Real.rpow_nonneg hL.le _)
  have hmeas := quadraticEnvelope_measurable n l u y b 1 (A*h) (B*h) K
  unfold quadraticEnvelope at hmeas ⊢
  simp only [ENNReal.ofReal_one, one_mul] at hmeas
  rw [lintegral_const_mul _ hmeas]
  refine (mul_le_mul_left' (LEANJ4C.dyadic_quadratic_mean μ hJ hμ n K hlu hb
    (mul_nonneg hA hh) (mul_nonneg hB hh) hM hlocal hcap) _).trans ?_
  rw [← ENNReal.ofReal_mul hr.le]
  apply ENNReal.ofReal_le_ofReal
  have hs := (LEANP13.exterior_rate_scaling hr hL hq hscale (α := α)).1
  change (n : ℝ) * r * (q*r) * h^2 / b = _ at hs
  calc
    _ = (144 * M * A * B * ((n:ℝ) * r * h^2 / b)) * (u-l) := by ring
    _ ≤ (144 * M * A * B * ((n:ℝ) * r * h^2 / b)) * (q*r) :=
      mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = (144 * M * A * B) * ((n:ℝ) * r * (q*r) * h^2 / b) := by ring
    _ = _ := by rw [hs]; ring

/-- On one measurable event the count majorant is small, independently of
the fits, levels and cuts to which `retained_quadratic` is applied. -/
theorem quadratic_exception (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (n K : ℕ) {l u y r L q M A B α η : ℝ} (hlu : l ≤ u) (hr : 0 < r) (hL : 0 < L)
    (hq : 0 ≤ q) (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) (hη : 0 < η)
    (hscale : (n:ℝ) * r^3 * L = 1) (hlen : u-l ≤ q*r)
    (hcap : ∀ p, J p ≤ M)
    (hlocal : ∀ t ∈ Ioo l u, |t-y| ≤ r * L^α) :
    let b := r * L^α
    let h := r * L^(1/3 : ℝ)
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal (144 * M * A * B * q * L^(-(1/3+α))) / ENNReal.ofReal η)
      (fun row => quadraticEnvelope l u y b r (A*h) (B*h) K row < ENNReal.ofReal η) := by
  intro b h
  have hE := quadraticEnvelope_measurable n l u y b r (A*h) (B*h) K
  apply LEANG3.Except.of_outer
  simp only [not_lt]
  exact (meas_ge_le_lintegral_div hE.aemeasurable (ENNReal.ofReal_ne_zero_iff.mpr hη)
    ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right
      (quadratic_rate μ hJ hμ (n := n) (K := K) hlu hr hL hq hM hA hB hscale hlen hcap hlocal) _)

#print axioms same_side_of_buffer
#print axioms quadraticEnvelope_measurable
#print axioms retained_quadratic
#print axioms quadratic_rate
#print axioms quadratic_exception

end
end GW.LEANQR
