import GW.LEANFULLA.ExteriorBandGeometry

/-! Expected nonlinear remainders on the same oriented exterior parents. -/

open Function MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)

private theorem mixed_parent_count (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) {A : Set Cell} (hA : MeasurableSet A) :
    let N (s : CellSample n) := ∑ j, A.indicator (1 : Cell → ℝ) (s j)
    Measurable N ∧ Integrable N (cellSampleLaw μ n) ∧
      (∫ s, N s ∂cellSampleLaw μ n) = n * (cellLaw μ).real A := by
  intro N
  let P := cellSampleLaw μ n
  have hf (j : Fin n) : Measurable (fun s : CellSample n => A.indicator (1 : Cell → ℝ) (s j)) :=
    (measurable_const.indicator hA).comp (measurable_pi_apply j)
  have hI (j : Fin n) : Integrable (fun s : CellSample n => A.indicator (1 : Cell → ℝ) (s j)) P := by
    refine (integrable_const (1 : ℝ)).mono' (hf j).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    by_cases h : s j ∈ A <;> simp [h]
  refine ⟨Finset.measurable_sum _ (fun j _ => hf j), integrable_finset_sum _ (fun j _ => hI j), ?_⟩
  have hmean (j : Fin n) : (∫ s : CellSample n, A.indicator (1 : Cell → ℝ) (s j) ∂P) =
      (cellLaw μ).real A := by
    calc
      _ = ∫ c, A.indicator (1 : Cell → ℝ) c ∂P.map (fun s : CellSample n => s j) :=
        (integral_map (μ := P) (φ := fun s : CellSample n => s j)
          (measurable_pi_apply j).aemeasurable
          (f := A.indicator (1 : Cell → ℝ)) (measurable_const.indicator hA).aestronglyMeasurable).symm
      _ = _ := by rw [(cell_sample_iid μ n).2 j, integral_indicator_one hA]
  dsimp only [N]
  rw [integral_finset_sum _ (fun j _ => hI j)]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

def exteriorTaylorRemainder (F w : ℝ → ℝ) (y t v : ℝ) : ℝ :=
  (w t - F v)⁻¹ - (w t - v)⁻¹ - (F v - v) / |v-y|^2

/-- One full parent count controls the nonlinear error for all of its
prefixes and all fits and levels satisfying the reciprocal-gap buffer. -/
theorem mixed_quadratic_clipped_band_expectation (μ : Design)
    [IsProbabilityMeasure (cellLaw μ)] (n : ℕ)
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (upper : Bool) {l u a b y m d G : ℝ} (hlu : l ≤ u) (hab : a ≤ b)
    (hm : 0 ≤ m) (hd : 0 < d) (hG : 0 ≤ G) (hbuffer : 4*G ≤ d) (hwidth : b-a ≤ d)
    (hl : y-d ≤ l) (hu : u ≤ y+d)
    (hside : (y+d ≤ a ∧ b ≤ y+2*d) ∨ (y-2*d ≤ a ∧ b ≤ y-d))
    {B : Set ℝ} (hB : MeasurableSet B) (hBsub : B ⊆ Icc a b) :
    ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
      (∀ s, 0 ≤ V s) ∧
      (∀ s (S : Set ℝ) (F w : ℝ → ℝ),
        (∀ v ∈ B, |F v-v| ≤ m) → (∀ t ∈ Icc l u, |w t-y|+m ≤ G) →
        |∑ j, (exteriorMiddleRegion upper (Icc l u ∩ S) B).indicator
          (fun c => exteriorTaylorRemainder F w y
            (exteriorLocalVisit upper c) (exteriorPartnerVisit upper c)) (s j)| ≤ V s) ∧
      (∫ s, V s ∂cellSampleLaw μ n) ≤ 18*n*M*(u-l)*m*G/d := by
  classical
  let A := exteriorMiddleRegion upper (Icc l u) B
  let N (s : CellSample n) := ∑ j, A.indicator (1 : Cell → ℝ) (s j)
  let k := 6*m*G/d^3
  have hA : MeasurableSet A := measurableSet_exteriorMiddleRegion upper measurableSet_Icc hB
  obtain ⟨hN, hNI, hMean⟩ := mixed_parent_count μ n hA
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hlu' := sub_nonneg.mpr hlu
  have hdist v (hv : v ∈ Icc a b) : d ≤ |v-y| ∧ |v-y| ≤ 2*d := by
    rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_nonneg (show 0 ≤ v-y by linarith [hv.1])]
      constructor <;> linarith [hv.1, hv.2]
    · rw [abs_of_nonpos (show v-y ≤ 0 by linarith [hv.2])]
      constructor <;> linarith [hv.1, hv.2]
  have hmass : (cellLaw μ).real A ≤ M*(3*d)*(u-l)*d := by
    refine (measureReal_mono (μ := cellLaw μ) (s₂ :=
      exteriorMiddleRegion upper (Icc l u) (Icc a b)) (fun _ hc =>
        ⟨hc.1, hBsub hc.2⟩)).trans ?_
    refine (mixed_exterior_middle_box_mass μ hJ hbase hM hcap upper hlu hab
      (show 0 ≤ 3*d by positivity) (fun t ht v hv => ?_)).trans
      (mul_le_mul_of_nonneg_left hwidth (by positivity))
    have ht' : |y-t| ≤ d := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact (abs_sub_le v y t).trans (by linarith [(hdist v hv).2])
  have hN₀ s : 0 ≤ N s :=
    Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  refine ⟨fun s => k*N s, measurable_const.mul hN, hNI.const_mul k,
    (fun s => mul_nonneg hk (hN₀ s)), ?_, ?_⟩
  · intro s S F w hF hw
    let R := exteriorMiddleRegion upper (Icc l u ∩ S) B
    let X := exteriorLocalVisit upper
    let Y := exteriorPartnerVisit upper
    let err (c : Cell) := exteriorTaylorRemainder F w y (X c) (Y c)
    change |∑ j, R.indicator err (s j)| ≤ k * ∑ j, A.indicator (1 : Cell → ℝ) (s j)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : s j ∈ R
    · let t := X (s j)
      let v := Y (s j)
      have ht : t ∈ Icc l u := h.1.2.1
      have hv : v ∈ B := h.2
      have hAj : s j ∈ A := ⟨⟨h.1.1,ht⟩,hv⟩
      have hs := (hdist v (hBsub hv)).1
      have hF' := abs_le.mp (hF v hv)
      have hw' := abs_le.mp (show |w t-y| ≤ G-m by linarith [hw t ht])
      have hor : (v < w t ∧ F v < w t) ∨ (w t < v ∧ w t < F v) := by
        have hbv := hBsub hv
        rcases hside with ⟨ha, _⟩ | ⟨_, hb⟩
        · right
          have hlow := ha.trans hbv.1
          constructor <;> linarith [hw'.2, hF'.1]
        · left
          have hhigh := hbv.2.trans hb
          constructor <;> linarith [hw'.1, hF'.2]
      simp only [Set.indicator_of_mem h, Set.indicator_of_mem hAj, Pi.one_apply, mul_one]
      change |exteriorTaylorRemainder F w y t v| ≤ k
      rw [exteriorTaylorRemainder, LEANP13.reciprocal_score_difference hor]
      exact (LEANP13.linearization_error hm (hF v hv) (hw t ht) (hd.trans_le hs)
        (hbuffer.trans hs)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
    · rw [Set.indicator_of_not_mem h, abs_zero]
      refine mul_nonneg hk ?_
      by_cases hj : s j ∈ A <;> simp [hj]
  · rw [integral_const_mul, hMean]
    calc
      _ ≤ k * (n * (M*(3*d)*(u-l)*d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg n)) hk
      _ = _ := by dsimp [k]; field_simp [hd.ne']; ring

#print axioms mixed_parent_count
#print axioms mixed_quadratic_clipped_band_expectation

/-- The full-parent counts for the nonlinear error sum with the inverse
first power of the initial cutoff, uniformly in the number of bands. -/
theorem mixed_quadratic_dyadic_expectation (μ : Design)
    [IsProbabilityMeasure (cellLaw μ)] (n : ℕ)
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (upper : Bool) {l u y m d G : ℝ} (hlu : l ≤ u) (hm : 0 ≤ m) (hd : 0 < d)
    (hG : 0 ≤ G) (hbuffer : 4*G ≤ d) (hl : y-d ≤ l) (hu : u ≤ y+d)
    (K : ℕ) (B : ℕ → Set ℝ) (hB : ∀ i < K, MeasurableSet (B i))
    (hside : ∀ i < K, let e := d*(2:ℝ)^i
      B i ⊆ if upper then Icc (y-2*e) (y-e) else Icc (y+e) (y+2*e)) :
    ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
      (∀ s, 0 ≤ V s) ∧
      (∀ s (S : Set ℝ) (F w : ℝ → ℝ),
        (∀ i < K, ∀ v ∈ B i, |F v-v| ≤ m) → (∀ t ∈ Icc l u, |w t-y|+m ≤ G) →
        ∑ i ∈ Finset.range K,
          |∑ j, (exteriorMiddleRegion upper (Icc l u ∩ S) (B i)).indicator
            (fun c => exteriorTaylorRemainder F w y
              (exteriorLocalVisit upper c) (exteriorPartnerVisit upper c)) (s j)| ≤ V s) ∧
      (∫ s, V s ∂cellSampleLaw μ n) ≤ 36*n*M*(u-l)*m*G/d := by
  classical
  let P := cellSampleLaw μ n
  let A := 18*(n:ℝ)*M*(u-l)*m*G
  let e (i : ℕ) := d*(2:ℝ)^i
  let err (i : ℕ) (s : CellSample n) (S : Set ℝ) (F w : ℝ → ℝ) :=
    |∑ j, (exteriorMiddleRegion upper (Icc l u ∩ S) (B i)).indicator
      (fun c => exteriorTaylorRemainder F w y
        (exteriorLocalVisit upper c) (exteriorPartnerVisit upper c)) (s j)|
  have he i : d ≤ e i := le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))
  have hlu' := sub_nonneg.mpr hlu
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hband i (hi : i < K) : ∃ W : CellSample n → ℝ, Measurable W ∧ Integrable W P ∧
      (∀ s, 0 ≤ W s) ∧
      (∀ s (S : Set ℝ) (F w : ℝ → ℝ), (∀ v ∈ B i, |F v-v| ≤ m) →
        (∀ t ∈ Icc l u, |w t-y|+m ≤ G) → err i s S F w ≤ W s) ∧
      (∫ s, W s ∂P) ≤ A/e i := by
    have he₀ := hd.trans_le (he i)
    have hl' : y-e i ≤ l := by linarith [he i]
    have hu' : u ≤ y+e i := by linarith [he i]
    have h := hside i hi
    change B i ⊆ (if upper then Icc (y-2*e i) (y-e i) else Icc (y+e i) (y+2*e i)) at h
    cases upper
    · exact mixed_quadratic_clipped_band_expectation μ n hJ hbase hM hcap false hlu
        (by linarith) hm he₀ hG (hbuffer.trans (he i)) (by linarith) hl' hu'
        (Or.inl ⟨le_rfl,le_rfl⟩) (hB i hi) h
    · exact mixed_quadratic_clipped_band_expectation μ n hJ hbase hM hcap true hlu
        (by linarith) hm he₀ hG (hbuffer.trans (he i)) (by linarith) hl' hu'
        (Or.inr ⟨le_rfl,le_rfl⟩) (hB i hi) h
  choose W hWm hWI hW₀ hWdom hWmean using hband
  let U (i : ℕ) := if hi : i < K then W i hi else fun _ => 0
  have hU i hi : U i = W i hi := dif_pos hi
  have hUI i (hi : i ∈ Finset.range K) : Integrable (U i) P :=
    hU i (Finset.mem_range.mp hi) ▸ hWI i (Finset.mem_range.mp hi)
  refine ⟨fun s => ∑ i ∈ Finset.range K, U i s,
    Finset.measurable_sum _ (fun i hi => hU i (Finset.mem_range.mp hi) ▸
      hWm i (Finset.mem_range.mp hi)), integrable_finset_sum _ hUI, ?_, ?_, ?_⟩
  · intro s
    exact Finset.sum_nonneg fun i hi =>
      hU i (Finset.mem_range.mp hi) ▸ hW₀ i (Finset.mem_range.mp hi) s
  · intro s S F w hF hw
    apply Finset.sum_le_sum
    intro i hi
    rw [hU i (Finset.mem_range.mp hi)]
    exact hWdom i (Finset.mem_range.mp hi) s S F w (hF i (Finset.mem_range.mp hi)) hw
  · rw [integral_finset_sum _ hUI]
    refine (LEANP13.dyadic_band_cost hd (by norm_num : (0:ℝ) < 1) hA K
      (fun i => ∫ s, U i s ∂P) (fun i hi => ?_)).trans_eq ?_
    · change (∫ s, U i s ∂P) ≤ A * (e i) ^ (-1 : ℝ)
      rw [hU i hi, Real.rpow_neg_one, ← div_eq_mul_inv]
      exact hWmean i hi
    · rw [Real.rpow_neg_one, Real.rpow_neg_one]
      norm_num [A]
      ring

#print axioms mixed_quadratic_dyadic_expectation

end GW.LEANFULLA
