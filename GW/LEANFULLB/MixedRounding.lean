import GW.LEANFULLB.WindowVisitCounts
import GW.LEANFBALL2.Rounding

/-! Rounding a retained prefix only counts the observed endpoints of each
occupied cell. The auxiliary visit in a tail representation never enters
the score or its rounding bound. -/

open MeasureTheory Set

namespace GW.LEANFULLB

open LEANG1 LEANMIX LEANFBALL LEANFBALL2
open LEANFULLA (taggedCell cellLaw legalCells RectangleCounts tailDensity)
open private movingOracle_union from GW.LEANFBALL2.Rounding

/-- A cut can move the contribution of an occupied cell only if an
observed endpoint belongs to the strip between the two cuts. -/
theorem retained_prefix_rounding_occupied {n : ℕ} (s : Sample n)
    {y Δ b c₀ c₁ : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (hby : b ≤ y) (hby' : b ≤ 1-y) (hc : c₀ ≤ c₁) :
    let z := taggedCell ∘ reduce ∘ s
    let I := Ioc c₀ c₁
    |retainedPrefixScore s id y Δ b c₁ - retainedPrefixScore s id y Δ b c₀| ≤
      (2/b) * ∑ i, (I.indicator (fun _ => (1 : ℝ)) (z i).2.1 +
        I.indicator (fun _ => 1) (z i).2.2) := by
  classical
  dsimp only
  let U := preliminaryPrefix y Δ c₀
  let V := comparisonWindow y Δ ∩ Ioc c₀ c₁
  let w := comparisonLevel y Δ
  have hb₀ : 0 < b := by linarith
  have huv : Disjoint U V :=
    disjoint_left.mpr fun _ hu hv => (not_lt_of_ge hu.2) hv.2.1
  have hcut : U ∪ V = preliminaryPrefix y Δ c₁ := by
    ext t
    constructor
    · rintro (hu | hv)
      · exact ⟨hu.1, hu.2.trans hc⟩
      · exact ⟨hv.1, hv.2.2⟩
    · intro ht
      by_cases h : t ≤ c₀
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨ht.1, lt_of_not_ge h, ht.2⟩
  have hdiff : retainedPrefixScore s id y Δ b c₁ - retainedPrefixScore s id y Δ b c₀ =
      ∑ i, movingOracle y b V w (visitPair (s i).1) (s i).2 := by
    rw [retainedPrefixScore_id s hΔ hb, retainedPrefixScore_id s hΔ hb, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hcut, movingOracle_union huv (fun t ht => by
      have ht' : t < y+3*Δ := (ht.elim And.left And.left).2
      linarith)]
    ring
  have hvisit (t : ℝ) (ht : t ∈ V) : |w t-y| ≤ b/2 := by
    have ht' : y-Δ/8 ≤ t ∧ t < y+3*Δ := ht.1
    unfold w comparisonLevel
    exact abs_le.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  rw [hdiff, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  let p := visitPair (s i).1
  let j := (s i).2
  let z := (taggedCell (reduce (s i))).2
  let I := Ioc c₀ c₁
  have hbound := abs_movingOracle_le hb₀ hby hby' hvisit p j
  have hzero (o : Observation) (h₁ : (taggedCell (reduce o)).2.1 ∉ I)
      (h₂ : (taggedCell (reduce o)).2.2 ∉ I) :
      movingOracle y b V w (visitPair o.1) o.2 = 0 := by
    obtain ⟨v, k⟩ := o
    change (taggedCell (occupied v k)).2.1 ∉ I at h₁
    change (taggedCell (occupied v k)).2.2 ∉ I at h₂
    fin_cases k
    · change (taggedCell (occupied v 0)).2.1 ∉ I at h₁
      rw [occupied_zero] at h₁
      have h : (visitPair v).1 ∉ V := fun ht => h₁ ht.2
      simp [movingOracle, h]
    · change (taggedCell (occupied v 1)).2.1 ∉ I at h₁
      change (taggedCell (occupied v 1)).2.2 ∉ I at h₂
      rw [show occupied v (1 : Fin 3) = .inr (.inl (visitPair v)) from occupied_middle v 0]
        at h₁ h₂
      have hp₁ : (visitPair v).1 ∉ V := fun ht => h₁ ht.2
      have hp₂ : (visitPair v).2 ∉ V := fun ht => h₂ ht.2
      simp [movingOracle, hp₁, hp₂]
    · change (taggedCell (occupied v 2)).2.2 ∉ I at h₂
      rw [show occupied v (2 : Fin 3) = .inr (.inr (visitPair v).2) from occupied_last v] at h₂
      have h : (visitPair v).2 ∉ V := fun ht => h₂ ht.2
      simp [movingOracle, h]
  change |movingOracle y b V w p j| ≤ (2/b) *
    (I.indicator (fun _ => (1 : ℝ)) z.1 + I.indicator (fun _ => 1) z.2)
  by_cases h₁ : z.1 ∈ I <;> by_cases h₂ : z.2 ∈ I
  · simpa only [indicator_of_mem h₁, indicator_of_mem h₂] using
      hbound.trans (le_mul_of_one_le_right (by positivity : 0 ≤ 2/b)
        (by norm_num : (1 : ℝ) ≤ 1+1))
  · simpa [indicator_of_mem h₁, indicator_of_not_mem h₂] using hbound
  · simpa [indicator_of_not_mem h₁, indicator_of_mem h₂] using hbound
  · have hz : movingOracle y b V w p j = 0 := hzero (s i) h₁ h₂
    simp [hz, indicator_of_not_mem h₁, indicator_of_not_mem h₂]

#print axioms retained_prefix_rounding_occupied

/-- The mixed rectangle event bounds the rounding cost using the strip
width and the intensities of the three observed marks. -/
theorem mixed_retained_prefix_rounding_on_rectangles
    {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} [IsProbabilityMeasure (cellLaw μ)]
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun t => Sum.inr (Sum.inr t)))
    {M : ℝ} (hM : 0 ≤ M) (hm₀ : ∀ t ∈ Ioo 0 1, s₀ t ≤ M)
    (hm₁ : ∀ t ∈ Ioo 0 1, s₁ t ≤ M) (hmJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} {row : Rows Cell n} {s : Sample n} (hs : reduce ∘ s = row)
    (hrow : ∀ i, row i ∈ legalCells) (hrect : RectangleCounts μ row)
    {y Δ b c₀ c₁ : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (hby : b ≤ y) (hby' : b ≤ 1-y)
    (hc₀ : c₀ ∈ Icc 0 1) (hc₁ : c₁ ∈ Icc 0 1) (hc : c₀ ≤ c₁) :
    let p := (3*M)*(c₁-c₀)
    let u := 20*Real.log ((n : ℝ)+1)
    |retainedPrefixScore s id y Δ b c₁ - retainedPrefixScore s id y Δ b c₀| ≤
      (2/b)*(12*n*p + 36*u) := by
  dsimp only
  let p := (3*M)*(c₁-c₀)
  let u := 20*Real.log ((n : ℝ)+1)
  have hround := retained_prefix_rounding_occupied s hΔ hb hby hby' hc
  dsimp only at hround
  rw [hs] at hround
  have hcount := mixed_window_visit_counts hbase hM hm₀ hm₁ hmJ hrow hrect hc₀ hc₁ hc
  dsimp only at hcount
  have hp : 0 ≤ (n : ℝ)*p :=
    mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (by positivity) (sub_nonneg.mpr hc))
  have hu : 0 ≤ u :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hsqrt : 2*Real.sqrt ((n : ℝ)*p*u) ≤ (n : ℝ)*p+u := by
    simpa only [mul_comm u, one_mul, div_one, add_comm u] using
      FG_GWC4.two_sqrt_le hu hp (show (0 : ℝ) < 1 by norm_num)
  refine hround.trans (mul_le_mul_of_nonneg_left hcount ?_) |>.trans ?_
  · exact div_nonneg (by norm_num) (by linarith)
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (by linarith))
    change 6*((n : ℝ)*p + (2*Real.sqrt ((n : ℝ)*p*u) + 5*u)) ≤ 12*(n : ℝ)*p + 36*u
    linarith only [hsqrt]

#print axioms mixed_retained_prefix_rounding_on_rectangles

end GW.LEANFULLB
