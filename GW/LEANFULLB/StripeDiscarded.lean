import GW.LEANFULLB.StripeFittedDrift

/-! Simultaneous control of the discarded middle marks in S9. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG3 (Except)
open LEANH4 (LabeledObservation labeledObservationLaw)
open private measurableSet_stripeDiscardedRows from GW.LEANFULLB.StripeMarkedPrefix
open private stripe_sum_markov from GW.LEANFULLB.StripeReplacementBudget

noncomputable section

/-- Count each discarded baseline middle observation only once, even if
both endpoints fall in the prefix. -/
def stripeDiscardedCount {n : ℕ} (W : Set ℝ) (b : ℝ)
    (row : Fin n → LabeledObservation) : ℝ :=
  ∑ i, (stripeDiscardedRows W b).indicator (fun _ => (1 : ℝ)) (row i)

private theorem stripe_discarded_count_mono {n : ℕ} {W V : Set ℝ} (hWV : W ⊆ V)
    (b : ℝ) (row : Fin n → LabeledObservation) :
    stripeDiscardedCount W b row ≤ stripeDiscardedCount V b row := by
  apply Finset.sum_le_sum
  intro i _
  apply indicator_le_indicator_of_subset (f := fun _ => (1 : ℝ)) _ (fun _ => zero_le_one)
  rintro o ⟨hk, hi, h⟩
  exact ⟨hk, hi, h.elim (fun h => Or.inl ⟨hWV h.1, h.2⟩) (fun h => Or.inr ⟨hWV h.1, h.2⟩)⟩

private theorem stripe_discarded_count_markov {n : ℕ} {s d b T : ℝ}
    (hd : 0 ≤ d) (hb : 0 < b) (hT : 0 < T)
    (hgeom : ∀ t ∈ Ioc s (s+d), |t-1/2| ≤ b/4) :
    (Measure.pi (fun _ : Fin n => labeledObservationLaw))
      {row | T ≤ stripeDiscardedCount (Ioc s (s+d)) b row} ≤
        ENNReal.ofReal ((n : ℝ)*(8*d*b^2)/T) := by
  let A := stripeDiscardedRows (Ioc s (s+d)) b
  have hA : MeasurableSet A := measurableSet_stripeDiscardedRows measurableSet_Ioc _
  refine stripe_sum_markov (f := A.indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator hA) (fun o => indicator_nonneg (fun _ _ => zero_le_one) o) hT ?_
  have he : (fun o => ENNReal.ofReal (A.indicator (fun _ => (1 : ℝ)) o)) =
      A.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext o
    by_cases ho : o ∈ A <;> simp [indicator_apply, ho]
  rw [he]
  change (∫⁻ o, A.indicator (1 : LabeledObservation → ℝ≥0∞) o ∂labeledObservationLaw) ≤ _
  rw [lintegral_indicator_one hA]
  have h := stripe_labeled_discarded_mass (le_add_of_nonneg_right (a := s) hd) hb hgeom
  rwa [add_sub_cancel_left] at h

/-- There is one exception for the discarded count on the whole prefix
family. The Markov probabilities themselves decay geometrically. -/
theorem stripe_discarded_prefix_bound {n : ℕ} (hn : 0 < n) {s a A b ρ k : ℝ}
    (ha : 0 < a) (hA : a ≤ A) (hb : 0 < b) (hρ : 0 < ρ) (hk : 0 < k)
    (hgeom : ∀ t ∈ Ioc s (s+A), |t-1/2| ≤ b/4) :
    Except (Measure.pi (fun _ : Fin n => labeledObservationLaw))
      (ENNReal.ofReal (16*b^2/(k*ρ*a^(1/10 : ℝ))/(1-((2 : ℝ)^(1/10 : ℝ))⁻¹)))
      (fun row => ∀ l ∈ Icc a A, stripeDiscardedCount (Ioc s (s+l)) b row ≤
        k*ρ*((n : ℝ)*l*l^(1/10 : ℝ))) := by
  let N : ℝ := n
  let P := Measure.pi (fun _ : Fin n => labeledObservationLaw)
  let u (j : ℕ) := a*2^j
  let d (j : ℕ) := min A (2*u j)
  let T (j : ℕ) := k*ρ*(N*u j*(u j)^(1/10 : ℝ))
  let bad (j : ℕ) := {row : Fin n → LabeledObservation | T j ≤ stripeDiscardedCount (Ioc s (s+d j)) b row}
  let C := 16*b^2/(k*ρ*a^(1/10 : ℝ))
  let q := ((2 : ℝ)^(1/10 : ℝ))⁻¹
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hu (j : ℕ) : 0 < u j := by dsimp [u]; positivity
  have hd (j : ℕ) : 0 < d j := lt_min (ha.trans_le hA) (mul_pos (by norm_num) (hu j))
  have hT (j : ℕ) : 0 < T j := by dsimp only [T]; positivity
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := by
    dsimp [q]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply Except.of_outer
  calc
    _ ≤ P (⋃ j, bad j) := by
      apply measure_mono
      intro row hrow
      push_neg at hrow
      obtain ⟨l, hl, hbad⟩ := hrow
      have hcover : ∃ j, u j ≤ l ∧ l ≤ 2*u j := by
        rcases eq_or_lt_of_le hl.1 with h | h
        · exact ⟨0, by simp [u, h], by simp [u, ← h]; linarith⟩
        · obtain ⟨j, h₁, h₂⟩ := LEANEMP.exists_dyadic_shell ha h
          exact ⟨j, h₁.le, h₂⟩
      obtain ⟨j, hj, hj'⟩ := hcover
      have hld : l ≤ d j := le_min hl.2 hj'
      have hcount := stripe_discarded_count_mono
        (show Ioc s (s+l) ⊆ Ioc s (s+d j) from Ioc_subset_Ioc_right (by linarith)) b row
      have hp := Real.rpow_le_rpow (hu j).le hj (by norm_num : (0 : ℝ) ≤ 1/10)
      have hcut : T j ≤ k*ρ*(N*l*l^(1/10 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hj hN.le)
          hp (Real.rpow_nonneg (hu j).le _) (mul_nonneg hN.le ((hu j).le.trans hj))) (by positivity)
      exact mem_iUnion.2 ⟨j, hcut.trans (hbad.le.trans hcount)⟩
    _ ≤ ∑' j, P (bad j) := measure_iUnion_le bad
    _ ≤ ∑' j, ENNReal.ofReal (C*q^j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      refine (stripe_discarded_count_markov (hd j).le hb (hT j)
        (fun t ht => hgeom t ⟨ht.1, ht.2.trans (add_le_add_left (min_le_left _ _) s)⟩)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ N*(8*(2*u j)*b^2)/T j := by
          gcongr
          exact min_le_right _ _
        _ = 16*b^2/(k*ρ*(u j)^(1/10 : ℝ)) := by
          dsimp only [T]
          field_simp [hN.ne', (hu j).ne', hk.ne', hρ.ne',
            (Real.rpow_pos_of_pos (hu j) (1/10 : ℝ)).ne']
          ring
        _ = C*q^j := by
          dsimp only [u, C, q]
          let p := ((2 : ℝ)^(1/10 : ℝ))^j
          rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_pow_comm (by norm_num),
            show k*ρ*(a^(1/10 : ℝ)*p) = (k*ρ*a^(1/10 : ℝ))*p by ring,
            div_mul_eq_div_div, div_eq_mul_inv _ p]
          simp only [p, inv_pow]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hC (pow_nonneg hq₀ j))
        ((summable_geometric_of_lt_one hq₀ hq₁).mul_left C),
        tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁, ← div_eq_mul_inv]

#print axioms stripe_discarded_prefix_bound

end
end GW.LEANFULLB
