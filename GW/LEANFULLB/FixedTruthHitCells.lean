import GW.LEANFULLB.FixedTruthSpanConcentration

/-! The expected fraction of mesh cells hit by a jump in S15.4. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design visitMeasure)
open LEANG3 (Except)

noncomputable section

/-- The first cell, with index one, ends at the target. -/
def precedingCellHit (y : ℝ) (n i : ℕ) : Set (Rows Cell n) :=
  {row | ∃ x ∈ precedingCell y n i, leastOccupiedJump row x}

theorem measurableSet_precedingCellHit (y : ℝ) (n i : ℕ) :
    MeasurableSet (precedingCellHit y n i) :=
  measurableSet_leastOccupiedJump_hit measurableSet_Ioc

/-- Both endpoints pass the close-score test on the record-count event. -/
def precedingClosePair (y : ℝ) (n : ℕ) (c C H : ℝ) (i k : ℕ) :
    Set (Rows Cell n) :=
  let W := Ioc (y-precedingWindowWidth n) y
  let D := precedingGapCutoff n
  {row | fixedTruthRecordCountEvent y n c C (fixedTruthRecord W ∘ row) ∧
    |fixedTruthRecordedPrefix row W D (precedingEndpoint y n i) -
      fixedTruthRecordedPrefix row W D (precedingEndpoint y n (i+k+1))| ≤ H}

private theorem measurableSet_precedingClosePair (y : ℝ) (n : ℕ)
    (c C H : ℝ) (i k : ℕ) : MeasurableSet (precedingClosePair y n c C H i k) := by
  let W := Ioc (y-precedingWindowWidth n) y
  let D := precedingGapCutoff n
  have hW : MeasurableSet W := measurableSet_Ioc
  have hR := measurable_fixedTruthRecord hW
  have hP (x : ℝ) : Measurable (fun row : Rows Cell n => fixedTruthRecordedPrefix row W D x) := by
    unfold fixedTruthRecordedPrefix
    apply Finset.measurable_sum
    intro l _
    have hS : MeasurableSet ((fixedTruthRecord W) ⁻¹' (Sum.inl '' Iic x)) :=
      hR (measurableSet_inl_image.mpr measurableSet_Iic)
    have hp : Measurable (fixedTruthRecordedPart W D (Iic x)) := by
      simpa only [fixedTruthRecordedPart, indicator_apply, mem_preimage] using
        (measurable_fixedTruthRecordedScore hW D).indicator hS
    exact hp.comp (measurable_pi_apply l)
  exact (measurable_pi_lambda _ (fun l => hR.comp (measurable_pi_apply l))
    (measurableSet_fixedTruthRecordCountEvent y n c C)).inter
      (measurableSet_le ((hP _).sub (hP _)).abs measurable_const)

/-- The two possible orders of each pair of hit cells account for
the factor two in the second moment bound. -/
theorem hitCell_sq_count_le_pairs (m : ℕ) (hit : ℕ → Prop)
    (close : ℕ → ℕ → Prop) [DecidablePred hit] [∀ i, DecidablePred (close i)]
    (hclose : ∀ i k, i < m → k < m-i → hit i → hit (i+k+1) → close i k) :
    let count := ((Finset.range (m+1)).filter hit).card
    count^2 ≤ count + 2 * ∑ i ∈ Finset.range m, ((Finset.range (m-i)).filter (close i)).card := by
  let s := (Finset.range (m+1)).filter hit
  let t (i : ℕ) := (Finset.range (m-i)).filter (close i)
  let encode (p : ℕ × ℕ) : Bool × (Σ _ : ℕ, ℕ) :=
    if p.1 < p.2 then (true, ⟨p.1,p.2-p.1-1⟩) else (false, ⟨p.2,p.1-p.2-1⟩)
  let decode (q : Bool × (Σ _ : ℕ, ℕ)) : ℕ × ℕ :=
    if q.1 then (q.2.1,q.2.1+q.2.2+1) else (q.2.1+q.2.2+1,q.2.1)
  have hmem {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) :
      (⟨i, j-i-1⟩ : Σ _ : ℕ, ℕ) ∈ (Finset.range m).sigma t := by
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hi' : i < m := by omega
    have hk : j-i-1 < m-i := by omega
    have he : i+(j-i-1)+1 = j := by omega
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hi', Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hk, hclose i _ hi' hk
        (Finset.mem_filter.mp hi).2 (he.symm ▸ (Finset.mem_filter.mp hj).2)⟩⟩
  have himage (a : ℕ × ℕ) (ha : a ∈ s.offDiag) :
      encode a ∈ Finset.univ ×ˢ (Finset.range m).sigma t := by
    obtain ⟨h₁,h₂,hne⟩ := Finset.mem_offDiag.mp ha
    by_cases h : a.1 < a.2
    · simpa only [encode, if_pos h, Finset.mem_product, Finset.mem_univ, true_and] using
        hmem h₁ h₂ h
    · simpa only [encode, if_neg h, Finset.mem_product, Finset.mem_univ, true_and] using
        hmem h₂ h₁ (lt_of_le_of_ne (le_of_not_gt h) hne.symm)
  have hinv (a : ℕ × ℕ) (ha : a ∈ s.offDiag) : decode (encode a) = a := by
    have hne := (Finset.mem_offDiag.mp ha).2.2
    rcases a with ⟨i,j⟩
    by_cases h : i < j
    · simp only [encode, if_pos h, decode, ite_true, Prod.mk.injEq, true_and]
      omega
    · simp only [encode, if_neg h, decode, Bool.false_eq_true, if_false, Prod.mk.injEq, and_true]
      change i ≠ j at hne
      omega
  have h := Finset.card_le_card_of_injOn encode himage
    (fun a ha b hb hab => (hinv a ha).symm.trans ((congrArg decode hab).trans (hinv b hb)))
  rw [Finset.offDiag_card, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    Finset.card_sigma] at h
  have hs : s.card ≤ s.card*s.card := Nat.le_mul_self _
  change s.card^2 ≤ s.card + 2 * ∑ i ∈ Finset.range m, (t i).card
  rw [pow_two]
  omega

private theorem hitCell_pointwise_bound {n : ℕ} (y c C E L : ℝ) (row : Rows Cell n)
    (hc : fixedTruthRecordCountEvent y n c C
      (fixedTruthRecord (Ioc (y-precedingWindowWidth n) y) ∘ row))
    (hosc : ∀ j ≤ precedingCellCount n, 0 < j → ∀ x ∈ precedingCell y n j,
        |fixedTruthRecordedPrefixLeft row (Ioc (y-precedingWindowWidth n) y)
          (precedingGapCutoff n) x - fixedTruthRecordedPrefix row (Ioc (y-precedingWindowWidth n) y)
          (precedingGapCutoff n) (precedingEndpoint y n j)| ≤ 2*L)
    (hfit : ∀ a b : ℝ, a ∈ Ioc (y-precedingWindowWidth n) y →
        b ∈ Ioc (y-precedingWindowWidth n) y → a ≤ b →
        leastOccupiedJump row a → leastOccupiedJump row b →
        |fixedTruthRecordedPrefixLeft row (Ioc (y-precedingWindowWidth n) y) (precedingGapCutoff n) b -
          fixedTruthRecordedPrefixLeft row (Ioc (y-precedingWindowWidth n) y) (precedingGapCutoff n) a| ≤ E)
    (hn : (1 : ℝ) < n) :
    let count := ∑ i ∈ Finset.range (precedingCellCount n+1),
      (precedingCellHit y n i).indicator (fun _ => (1 : ℝ)) row
    count^2 ≤ count + 2 * ∑ i ∈ Finset.range (precedingCellCount n),
      ∑ k ∈ Finset.range (precedingCellCount n-i), (precedingClosePair y n c C (E+4*L) i k).indicator
        (fun _ => (1 : ℝ)) row := by
  classical
  let hit (i : ℕ) := row ∈ precedingCellHit y n i
  let close (i k : ℕ) := row ∈ precedingClosePair y n c C (E+4*L) i k
  have hclose (i k : ℕ) (hi : i < precedingCellCount n) (hk : k < precedingCellCount n-i)
      (hti : hit i) (htj : hit (i+k+1)) : close i k := by
    obtain ⟨z, hz, hzj⟩ := hti
    obtain ⟨x, hx, hxj⟩ := htj
    have hi₀ : 0 < i := by
      by_contra h
      have he : i = 0 := by omega
      subst i
      exact (not_lt_of_ge hz.2) hz.1
    have hij : i < i+k+1 := by omega
    have hj : i+k+1 ≤ precedingCellCount n := by omega
    have hw : 0 ≤ precedingCellWidth n := by unfold precedingCellWidth; positivity
    have hsub {j : ℕ} (hj₀ : 0 < j) (hj : j ≤ precedingCellCount n) :
        precedingCell y n j ⊆ Ioc (y-precedingWindowWidth n) y :=
      (preceding_cell_span (y := y) hn (show j-1 < j by omega) hj).1
    refine ⟨hc, fixed_truth_hit_cell_endpoint_bound row _ _ y hx hz hij hw
      (hosc _ hj (by omega) _ hx) (hosc _ hi.le hi₀ _ hz) (fun hxz => ?_)⟩
    exact hfit x z (hsub (by omega) hj hx) (hsub hi₀ hi.le hz) hxz.le hxj hzj
  have hb := hitCell_sq_count_le_pairs (precedingCellCount n) hit close hclose
  dsimp only at hb
  have hb' := (Nat.cast_le (α := ℝ)).mpr hb
  push_cast at hb'
  simpa only [hit, close, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, Set.indicator_apply] using hb'

/-- A measurable exceptional set contributes at most its probability
to the expected fraction of cells hit. -/
theorem hitCell_average_le {n : ℕ} (P : Measure (Rows Cell n)) [IsProbabilityMeasure P]
    (y c C E L ε τ : ℝ) (hε : 0 ≤ ε) (hτ : 0 < τ) (hn : (1 : ℝ) < n)
    (hm : 0 < precedingCellCount n)
    (hgood : Except P (ENNReal.ofReal ε) (fun row =>
      (fixedTruthRecordCountEvent y n c C (fixedTruthRecord (Ioc (y-precedingWindowWidth n) y) ∘ row) ∧
        ∀ j ≤ precedingCellCount n, 0 < j → ∀ x ∈ precedingCell y n j,
          |fixedTruthRecordedPrefixLeft row (Ioc (y-precedingWindowWidth n) y) (precedingGapCutoff n) x -
            fixedTruthRecordedPrefix row (Ioc (y-precedingWindowWidth n) y) (precedingGapCutoff n)
              (precedingEndpoint y n j)| ≤ 2*L) ∧
        ∀ a b : ℝ, a ∈ Ioc (y-precedingWindowWidth n) y →
          b ∈ Ioc (y-precedingWindowWidth n) y → a ≤ b →
          leastOccupiedJump row a → leastOccupiedJump row b →
          |fixedTruthRecordedPrefixLeft row (Ioc (y-precedingWindowWidth n) y) (precedingGapCutoff n) b -
            fixedTruthRecordedPrefixLeft row (Ioc (y-precedingWindowWidth n) y) (precedingGapCutoff n) a| ≤ E)) :
    let m := precedingCellCount n
    (∑ i ∈ Finset.range m, P.real (precedingCellHit y n (i+1))) / m ≤
      τ + (m + 2 * ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (m-i),
        P.real (precedingClosePair y n c C (E+4*L) i k)) / (τ*(m : ℝ)^2) + ε := by
  classical
  obtain ⟨bad, hbad, hgood, hprob⟩ := hgood
  let m := precedingCellCount n
  let hit (i : ℕ) := (precedingCellHit y n i).indicator (fun _ => (1 : ℝ))
  let pair (i k : ℕ) := (precedingClosePair y n c C (E+4*L) i k).indicator (fun _ => (1 : ℝ))
  let err := bad.indicator (fun _ => (m : ℝ))
  let t := τ*(m : ℝ)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht : 0 < t := mul_pos hτ hm'
  let g (row : Rows Cell n) := ∑ i ∈ Finset.range m, hit (i+1) row
  let p (row : Rows Cell n) := ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (m-i), pair i k row
  have hi (i : ℕ) : Integrable (hit i) P :=
    (integrable_const _).indicator (measurableSet_precedingCellHit y n i)
  have hp (i k : ℕ) : Integrable (pair i k) P :=
    (integrable_const _).indicator (measurableSet_precedingClosePair y n c C (E+4*L) i k)
  have he : Integrable err P := (integrable_const _).indicator hbad
  have hzero (row : Rows Cell n) : hit 0 row = 0 := by
    simp [hit, precedingCellHit, precedingCell, indicator_apply]
  have hg (row : Rows Cell n) : g row ≤ m := by
    calc
      _ ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
      _ = _ := by simp
  have hp₀ (row : Rows Cell n) : 0 ≤ p row :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  have hpoint (row : Rows Cell n) :
      g row ≤ (t + (m : ℝ)/t) + (2/t)*p row + err row := by
    by_cases hmem : row ∈ bad
    · exact (hg row).trans (by
        rw [show err row = m from indicator_of_mem hmem _]
        have hp' := hp₀ row
        have : 0 ≤ (t + (m : ℝ)/t) + (2/t)*p row := by positivity
        linarith only [this])
    · obtain ⟨⟨hcount, hosc⟩, hfit⟩ := hgood row hmem
      have hb := hitCell_pointwise_bound y c C E L row hcount hosc hfit hn
      dsimp only at hb
      change (∑ i ∈ Finset.range (m+1), hit i row)^2 ≤
        (∑ i ∈ Finset.range (m+1), hit i row) + 2*p row at hb
      simp only [Finset.sum_range_succ', hzero, add_zero] at hb
      have hquad : (g row)^2 ≤ m + 2*p row := hb.trans (add_le_add_right (hg row) _)
      have hbound : g row ≤ t + ((m : ℝ)+2*p row)/t := by
        by_cases hgt : g row ≤ t
        · have hp' := hp₀ row
          exact hgt.trans (le_add_of_nonneg_right (by positivity))
        · have hh := mul_le_mul_of_nonneg_right (le_of_not_ge hgt) (lt_of_lt_of_le ht (le_of_not_ge hgt)).le
          have hle : g row ≤ ((m : ℝ)+2*p row)/t := by
            apply (le_div_iff₀ ht).mpr
            linarith only [hquad, show g row * t ≤ (g row)^2 by
              simpa only [mul_comm (g row) t, pow_two] using hh]
          exact hle.trans (le_add_of_nonneg_left ht.le)
      rw [show err row = 0 from indicator_of_not_mem hmem _, add_zero]
      calc
        _ ≤ t + ((m : ℝ)+2*p row)/t := hbound
        _ = _ := by ring
  have hpair : Integrable p P :=
    integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun k _ => hp i k))
  have hsum (i : ℕ) :
      (∫ row, ∑ k ∈ Finset.range (m-i), pair i k row ∂P) =
        ∑ k ∈ Finset.range (m-i), P.real (precedingClosePair y n c C (E+4*L) i k) := by
    rw [integral_finset_sum _ (fun k _ => hp i k)]
    exact Finset.sum_congr rfl fun k _ => integral_indicator_one
      (measurableSet_precedingClosePair y n c C (E+4*L) i k)
  have herr : (∫ row, err row ∂P) = (m : ℝ)*P.real bad := by
    change (∫ row, bad.indicator (fun _ => (m : ℝ)) row ∂P) = _
    rw [integral_indicator_const _ hbad, smul_eq_mul, mul_comm]
  have hh (i : ℕ) : (∫ row, hit (i+1) row ∂P) = P.real (precedingCellHit y n (i+1)) :=
    integral_indicator_one (measurableSet_precedingCellHit y n (i+1))
  have hconst : Integrable (fun _ : Rows Cell n => t + (m : ℝ)/t) P := integrable_const _
  have hscaled : Integrable (fun row => (2/t)*p row) P := hpair.const_mul _
  have h := integral_mono (integrable_finset_sum _ (fun i _ => hi (i+1)))
    ((hconst.add hscaled).add he) hpoint
  rw [integral_add' (hconst.add hscaled) he, integral_add' hconst hscaled,
    integral_const, measureReal_univ_eq_one, one_smul, herr,
    integral_const_mul, integral_finset_sum _ (fun i _ => hi (i+1))] at h
  change _ ≤ _ + (2/t)*(∫ row, ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (m-i),
    pair i k row ∂P) + _ at h
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun k _ => hp i k))] at h
  simp_rw [hsum, hh] at h
  have hprob' : P.real bad ≤ ε :=
    (ENNReal.toReal_mono (by simp) hprob).trans_eq (ENNReal.toReal_ofReal hε)
  have hdiv := div_le_div_of_nonneg_right h hm'.le
  rw [add_div, mul_div_cancel_left₀ _ hm'.ne'] at hdiv
  refine hdiv.trans (add_le_add ?_ hprob')
  change _ ≤ τ + ((m : ℝ) + 2 * _) / (τ*(m : ℝ)^2)
  apply le_of_eq
  dsimp only [t]
  field_simp [hτ.ne', hm'.ne']
  ring

#print axioms measurableSet_precedingCellHit
#print axioms hitCell_sq_count_le_pairs
#print axioms hitCell_average_le

end

end GW.LEANFULLB
