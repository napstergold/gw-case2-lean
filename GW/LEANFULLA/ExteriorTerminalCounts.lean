import GW.LEANFULLA.ExteriorBands
import GW.LEANTERM.Counts

/-! The middle-mark energy in the preliminary terminal likelihood penalty. -/

open MeasureTheory Set Finset
open scoped ENNReal BigOperators

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANH1 LEANJ6 LEANBRK FG_GWC4
open private count_upper ofReal_count from GW.LEANTERM.Counts

private theorem mixed_terminal_partner_count {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {n : ℕ} {s : LEANG1.Sample n} {U M l u y b d v₀ v₁ : ℝ} (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) (hlu : l ≤ u)
    (hb : 0 ≤ b) (hbd : b ≤ d) (h₀ : v₀ ≤ v₁) (hwidth : v₁-v₀ = d)
    (hA : Set.Icc l u ⊆ Set.Icc (y-b) (y+b))
    (hV : Set.Icc v₀ v₁ ⊆ Set.Icc (y-2*d) (y+2*d))
    (hrect : EligibleCounts (exteriorLaw μ) s U) :
    LEANJ4B.shortCount (Set.Ioo l u) (Set.Icc v₀ v₁) s ≤
      ENNReal.ofReal (12*n*M*(u-l)*d^2 + 12*U) := by
  let P := exteriorLaw μ
  let A := Set.Ioo l u
  let V := Set.Icc v₀ v₁
  have hd := hb.trans hbd
  have hw := sub_nonneg.mpr hlu
  have hmass (side : Bool) : P.real (eligible side A V) ≤ 3*M*(u-l)*d^2 := by
    have h := mixed_eligible_mass_le μ hJ hbase hM hJM side hlu h₀
      (D := 3*d) (by positivity) Ioo_subset_Icc_self (Set.Subset.rfl)
      (fun t ht v hv => abs_le.mpr
        ⟨by linarith [(hA ht).2,(hV hv).1], by linarith [(hA ht).1,(hV hv).2]⟩)
    rw [hwidth] at h
    convert h using 1; ring
  have hc (side : Bool) :
      (∑ i, (eligible side A V).indicator (fun _ => (1 : ℝ≥0∞)) (s i)) ≤
        ENNReal.ofReal (6*n*M*(u-l)*d^2+6*U) := by
    rw [← ofReal_count]
    refine (ENNReal.ofReal_le_ofReal (count_upper (Nat.cast_nonneg n)
      (measureReal_nonneg (μ := P)) hU (hrect side A V ordConnected_Ioo ordConnected_Icc))).trans ?_
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_le_mul_of_nonneg_left (hmass side) (show 0 ≤ 2*(n:ℝ) by positivity)]
  unfold LEANJ4B.shortCount
  refine (sum_le_sum (g := fun i => (eligible false A V).indicator (fun _ => 1) (s i) +
    (eligible true A V).indicator (fun _ => 1) (s i)) ?_).trans ?_
  · intro i _
    change (marked 1 ((A ×ˢ V) ∪ (V ×ˢ A))).indicator (fun _ => 1) (s i) ≤
      (eligible false A V).indicator (fun _ => 1) (s i) +
        (eligible true A V).indicator (fun _ => 1) (s i)
    by_cases he : s i ∈ marked 1 ((A ×ˢ V) ∪ (V ×ˢ A))
    · rw [indicator_of_mem he]
      rcases he with ⟨htag, hpair | hpair⟩
      · have hm : s i ∈ eligible false A V := ⟨htag,hpair⟩
        rw [indicator_of_mem hm]
        exact le_self_add
      · have hm : s i ∈ eligible true A V := ⟨htag,hpair.2,hpair.1⟩
        rw [indicator_of_mem hm]
        exact le_add_self
    · rw [indicator_of_not_mem he]
      exact zero_le _
  · rw [sum_add_distrib]
    refine (add_le_add (hc false) (hc true)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

/-- The inverse-square shell weighting leaves a logarithmic number of
mean terms and a geometric series for the entire rectangle error. -/
theorem mixed_terminal_partner_energy {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {n : ℕ} (K : ℕ) {cells : CellSample n} {s : LEANG1.Sample n} (hs : reduce ∘ s = cells)
    {M l u y b : ℝ} (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (hlu : l ≤ u) (hb : 0 < b) (hA : Set.Icc l u ⊆ Set.Icc (y-b) (y+b))
    (hrect : RectangleCounts μ cells) :
    let U := 20 * Real.log ((n:ℝ)+1)
    partnerEnergy K l u y b s ≤ ENNReal.ofReal (24*K*n*M*(u-l)+48*U/b^2) := by
  intro U
  have hU : 0 ≤ U := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hcounts := mixed_exterior_eligible_counts hrect hs
  let d (k : ℕ) := b*(2:ℝ)^k
  let C : ℝ := 24*n*M*(u-l)
  let E : ℝ := 24*U/b^2
  have hw := sub_nonneg.mpr hlu
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hband (k : ℕ) :
      ENNReal.ofReal (1 / d k^2) *
        (LEANJ4B.shortCount (Set.Ioo l u) (Set.Icc (y+d k) (y+2*d k)) s +
          LEANJ4B.shortCount (Set.Ioo l u) (Set.Icc (y-2*d k) (y-d k)) s) ≤
        ENNReal.ofReal (C+E*(1/2)^k) := by
    have hd : 0 < d k := by dsimp [d]; positivity
    have hbd : b ≤ d k := le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num))
    have hp := mixed_terminal_partner_count hJ hbase hU hM hJM hlu hb.le hbd
      (v₀ := y+d k) (v₁ := y+2*d k) (by linarith) (by ring) hA
      (fun _ hv => ⟨by linarith [hv.1],hv.2⟩) hcounts
    have hn := mixed_terminal_partner_count hJ hbase hU hM hJM hlu hb.le hbd
      (v₀ := y-2*d k) (v₁ := y-d k) (by linarith) (by ring) hA
      (fun _ hv => ⟨hv.1, by linarith [hv.2]⟩) hcounts
    refine (mul_le_mul_left' (add_le_add hp hn) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hexact : 1 / d k^2 *
        ((12*n*M*(u-l)*(d k)^2+12*U) + (12*n*M*(u-l)*(d k)^2+12*U)) =
          C + E*((1/2:ℝ)^k)^2 := by
      dsimp [C,E,d]
      rw [div_pow, one_pow]
      field_simp [hb.ne']
      ring
    rw [hexact]
    have ho : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hn : 0 ≤ (1/2:ℝ)^k := by positivity
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hn (sub_nonneg.mpr ho)]) hE) _
  unfold partnerEnergy
  refine (sum_le_sum (fun k _ => hband k)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (∑ k ∈ range K, (C + E*(1/2:ℝ)^k)) = K*C + E*(∑ k ∈ range K, (1/2:ℝ)^k) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
    _ ≤ K*C + E*2 := add_le_add_left (mul_le_mul_of_nonneg_left (geom_sum_half K) hE) _
    _ = _ := by dsimp [C,E]; ring

private theorem tail_mark_iff (upper : Bool) (l u : ℝ) (o : LEANG1.Observation) :
    let i : Fin 3 := if upper then 2 else 0
    let A := Set.Ioo l u ∩ Set.Icc (0:ℝ) 1
    let V := Set.Icc (0:ℝ) 1
    o ∈ LEANH1.marked i (if upper then Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo l u else Set.Ioo l u ×ˢ Set.Ioo 0 1) ↔
      taggedCell (reduce o) ∈ {i} ×ˢ (A ×ˢ V) := by
  obtain ⟨s,j⟩ := o
  have ht := s.property.2 0
  have hv := s.property.2 1
  have ht' := Ioo_subset_Icc_self ht
  have hv' := Ioo_subset_Icc_self hv
  have hmid : occupied s (1 : Fin 3) = Sum.inr (Sum.inl (visitPair s)) := occupied_middle s 0
  have hlast : occupied s (2 : Fin 3) = Sum.inr (Sum.inr (s.val 1)) := occupied_last s
  cases upper <;> fin_cases j <;>
    simp [LEANH1.marked, visitPair, reduce, occupied_zero, hmid, hlast, taggedCell,
      ht, hv, ht', hv', ht.1, ht.2, hv.1, hv.2, ht'.1, ht'.2, hv'.1, hv'.2]

/-- Both actual tail intensities supply the strip budget for the terminal
score. The additional visit in a compact representative is irrelevant. -/
theorem mixed_terminal_tail_energy {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hs₀ : ∀ x ∈ Set.Ioo 0 1, s₀ x ≤ M)
    (hs₁ : ∀ x ∈ Set.Ioo 0 1, s₁ x ≤ M) (hJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} {cells : CellSample n} {s : LEANG1.Sample n} (hs : reduce ∘ s = cells)
    {l u : ℝ} (hlu : l ≤ u) (hrect : RectangleCounts μ cells) :
    let U := 20 * Real.log ((n:ℝ)+1)
    tailEnergy l u s ≤ ENNReal.ofReal (12*n*M*(u-l)+12*U) := by
  classical
  intro U
  let P := (cellLaw μ).map taggedCell
  let V := Set.Icc (0:ℝ) 1
  let A := Set.Ioo l u ∩ V
  letI : IsProbabilityMeasure P := isProbabilityMeasure_map measurable_taggedCell.aemeasurable
  have hU : 0 ≤ U := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hwidth := sub_nonneg.mpr hlu
  have hcount (upper : Bool) :
      let i : Fin 3 := if upper then 2 else 0
      let Q := if upper then Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo l u else Set.Ioo l u ×ˢ Set.Ioo 0 1
      (∑ j, (LEANH1.marked i Q).indicator (fun _ => (1 : ℝ≥0∞)) (s j)) ≤
        ENNReal.ofReal (6*n*M*(u-l)+6*U) := by
    intro i Q
    obtain ⟨R,hR⟩ := exists_taggedRectangle (ordConnected_Ioo.inter ordConnected_Icc)
      ordConnected_Icc (inter_subset_right : A ⊆ V) (Set.Subset.rfl : V ⊆ V) i
    have hmass : P.real R.event ≤ (3*M)*(u-l) := by
      rw [hR]
      exact (measureReal_mono (μ := P)
        (Set.prod_mono Set.Subset.rfl (Set.prod_mono
          (inter_subset_left.trans Ioo_subset_Icc_self) (subset_univ V)))).trans
        (mixed_marked_strip μ hbase hM hs₀ hs₁ hJ i hlu).1
    have hsum : (∑ j, R.event.indicator (fun _ => (1:ℝ)) (taggedCell (cells j))) =
        ∑ j, (LEANH1.marked i Q).indicator (fun _ => (1:ℝ)) (s j) := by
      apply Finset.sum_congr rfl
      intro j _
      have hj : s j ∈ LEANH1.marked i Q ↔ taggedCell (cells j) ∈ R.event := by
        rw [hR, ← hs]
        exact tail_mark_iff upper l u (s j)
      by_cases hm : s j ∈ LEANH1.marked i Q
      · simp [hm, hj.mp hm]
      · simp [hm, mt hj.mpr hm]
    have hc := hrect R
    rw [hsum] at hc
    rw [← ofReal_count]
    apply ENNReal.ofReal_le_ofReal
    have hk := count_upper (Nat.cast_nonneg n) (measureReal_nonneg (μ := P)) hU hc
    nlinarith only [hk, mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2*(n:ℝ) by positivity)]
  unfold tailEnergy
  rw [sum_add_distrib]
  refine (add_le_add (hcount false) (hcount true)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

#print axioms mixed_terminal_partner_energy
#print axioms mixed_terminal_tail_energy

end GW.LEANFULLA
