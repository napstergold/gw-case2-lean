import GW.LEANPEEL2.Penalty
import GW.LEANPEEL2.Parents
import GW.LEANFBALL2.Margin

/-! Fit-free sampling events on the clipped dyadic parents. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace GW.LEANUNIF

open LEANG1 LEANMIX LEANPEEL LEANPEEL2 LEANBRK FG_GWC4

noncomputable section

private def shortCount {n : ℕ} (l u y b : ℝ) (row : Sample n) : ℝ :=
  ∑ i, shortRow (Ico l u) (Ioo (y-b) (y+b)) u (row i)

private theorem shortCount_measurable {n : ℕ} (l u y b : ℝ) :
    Measurable (shortCount (n := n) l u y b) := by
  unfold shortCount
  simp_rw [shortRow_eq_indicator]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator
      (measurable_eligible false (measurableSet_Ico.inter measurableSet_Iic)
        measurableSet_Ioo)).comp (measurable_pi_apply i)

private theorem shortCount_bounds {n : ℕ} (l u y b : ℝ) (s : Sample n) :
    0 ≤ shortCount l u y b s ∧ shortCount l u y b s ≤ n := by
  unfold shortCount
  simp_rw [shortRow_eq_indicator]
  constructor
  · exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  · calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ =>
        indicator_le_self' (fun _ _ => zero_le_one) _
      _ = _ := by simp

/-- Markov bounds all real prefix short counts through the same finite
clipped parents used by the weighted Bernstein estimate. Endpoint
exclusions hold almost surely for the entire deterministic family. -/
theorem growing_short_count_event (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ q ∈ orderedTriangle 0 1, J q ≤ M)
    (n : ℕ) {l y r P b ε : ℝ} (hr : 0 < r) (hP : 0 ≤ P) (hb : 0 ≤ b) (hε : 0 < ε)
    (hl : y-b ≤ l) (hu : l+r*P ≤ y+b) :
    let Q := Nat.clog 2 ⌈max P 1⌉₊ + 1
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal ((Q : ℝ) * (4*n*M*r*b^2) / ε))
      (fun s => (∀ i j, (s i).1.val j ≠ l ∧ (s i).1.val j ≠ l+r*P) ∧
        ∀ p : ℝ, 0 ≤ p → p ≤ P →
          (∑ i, shortRow (Ico l (l+r*P)) (Ioo (y-b) (y+b)) (l+r*p) (s i)) ≤
            ε * max 1 (2*p)) := by
  dsimp only
  let Q := Nat.clog 2 ⌈max P 1⌉₊ + 1
  let ν := sampleLaw μ id n
  letI : IsProbabilityMeasure ν := sampleLaw_probability μ validCDF_id n
  let len (j : Fin Q) := parentLength P j
  let parent (j : Fin Q) := l+r*len j
  let Z (j : Fin Q) (s : Sample n) := shortCount l (parent j) y b s / max 1 (len j)
  have hl₀ (j : Fin Q) : 0 ≤ len j := by
    change 0 ≤ min ((2 : ℝ)^j.val) P
    exact le_min (by positivity) hP
  have hlP (j : Fin Q) : len j ≤ P := min_le_right _ _
  have hpositive (j : Fin Q) : 0 < max 1 (len j) := zero_lt_one.trans_le (le_max_left _ _)
  have hZ (j : Fin Q) : Measurable (Z j) :=
    (shortCount_measurable l (parent j) y b).div_const _
  have hi (j : Fin Q) : Integrable (Z j) ν := by
    apply (integrable_const ((n : ℝ) / max 1 (len j))).mono' (hZ j).aestronglyMeasurable
    exact ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (shortCount_bounds ..).1 (hpositive j).le)]
      exact div_le_div_of_nonneg_right (shortCount_bounds ..).2 (hpositive j).le
  have hZ₀ (j : Fin Q) (s : Sample n) : 0 ≤ Z j s :=
    div_nonneg (shortCount_bounds ..).1 (hpositive j).le
  have hmean (j : Fin Q) : (∫ s, Z j s ∂ν) ≤ 4*n*M*r*b^2 := by
    have h := terminal_short_count_mean μ hJ hμ hM₀ hM n
      (le_add_of_nonneg_right (mul_nonneg hr.le (hl₀ j)) : l ≤ parent j)
      hb hl ((add_le_add_left (mul_le_mul_of_nonneg_left (hlP j) hr.le) l).trans hu)
    change (∫ s, shortCount l (parent j) y b s ∂ν) ≤ _ at h
    have hlen : parent j - l = r*len j := by simp only [parent, add_sub_cancel_left]
    rw [hlen] at h
    change (∫ s, shortCount l (parent j) y b s / max 1 (len j) ∂ν) ≤ _
    rw [integral_div, div_le_iff₀ (hpositive j)]
    calc
      _ ≤ 4*n*M*(r*len j)*b^2 := h
      _ = (4*n*M*r*b^2)*len j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hsum : (∫ s, ∑ j, Z j s ∂ν) ≤ (Q : ℝ) * (4*n*M*r*b^2) := by
    rw [integral_finset_sum _ fun j _ => hi j]
    calc
      _ ≤ ∑ _ : Fin Q, (4*n*M*r*b^2) := Finset.sum_le_sum fun j _ => hmean j
      _ = _ := by simp
  have hMarkov := except_lt_of_integral_le ν (Finset.measurable_sum _ fun j _ => hZ j)
    (integrable_finset_sum _ fun j _ => hi j) (fun _ => Finset.sum_nonneg fun j _ => hZ₀ j _)
    hsum hε
  have hae : ∀ᵐ s ∂ν, (∀ i j, (s i).1.val j ≠ l ∧ (s i).1.val j ≠ l+r*P) ∧
      ∀ k : Fin Q, ∀ i j, (s i).1.val j ≠ parent k := by
    filter_upwards [LEANJ4B.ae_no_endpoint μ hμ n l, LEANJ4B.ae_no_endpoint μ hμ n (l+r*P),
      ae_all_iff.mpr (fun k : Fin Q => LEANJ4B.ae_no_endpoint μ hμ n (parent k))] with s h₁ h₂ h₃
    exact ⟨fun i j => ⟨h₁ i j,h₂ i j⟩,h₃⟩
  have hends := LEANG3.Except.of_outer (le_of_eq (ae_iff.mp hae))
  refine (hMarkov.union hends).mono (by rw [add_zero]) ?_
  intro s hs
  refine ⟨hs.2.1, fun p _ hp => ?_⟩
  obtain ⟨j, h₁, h₂⟩ := dyadic_parents_cover hp
  change p ≤ len j at h₁
  change len j ≤ max 1 (2*p) at h₂
  have hj : l+r*p ≤ parent j := add_le_add_left (mul_le_mul_of_nonneg_left h₁ hr.le) l
  have hsumj := (Finset.single_le_sum (fun k _ => hZ₀ k s) (Finset.mem_univ j)).trans hs.1.le
  have hj' : shortCount l (parent j) y b s ≤ ε * max 1 (len j) :=
    (div_le_iff₀ (hpositive j)).mp hsumj
  calc
    _ ≤ shortCount l (parent j) y b s :=
      Finset.sum_le_sum fun i _ => shortRow_le_covering_parent hj (s i) (hs.2.2 j i 0)
    _ ≤ ε * max 1 (len j) := hj'
    _ ≤ _ := mul_le_mul_of_nonneg_left (max_le (le_max_left _ _) h₂) hε.le

#print axioms growing_short_count_event

/-- A single data exception provides the rectangle count, the two
exterior counts on an actual covering parent for every cut, and the
short mark count. Each family uses the same clipped parent lengths. -/
theorem growing_sampling_event (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ q ∈ orderedTriangle 0 1, J q ≤ M)
    {n : ℕ} (hn : 0 < n) (hlarge : 8*M ≤ (n : ℝ)^3) (N : ℕ)
    {l y r P a b d x ε : ℝ} (hr : 0 < r) (hP : 0 ≤ P)
    (hlo : y-a ≤ l) (hhi : l+r*P ≤ y+a) (hab : a ≤ b)
    (hb : 0 < b) (hx : 0 < x) (hε : 0 < ε) :
    let Q := Nat.clog 2 ⌈max P 1⌉₊ + 1
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal (12 / ((n : ℝ)+1)^4) +
        (2*Q : ℕ) * ENNReal.ofReal (Real.exp (-x)) +
        ENNReal.ofReal ((Q : ℝ)*(4*n*M*r*b^2)/ε))
      (fun row =>
        EligibleCounts (observationLaw μ id) row (20*Real.log ((n : ℝ)+1)) ∧
        (∀ i j, (row i).1.val j ≠ l ∧ (row i).1.val j ≠ l+r*P) ∧
        ∀ p : ℝ, 0 ≤ p → p ≤ P →
          (∑ i, shortRow (Ico l (l+r*P)) (Ioo (y-b) (y+b)) (l+r*p) (row i)) ≤
              ε * max 1 (2*p) ∧
          ∃ j : Fin Q, l+r*p ≤ l+r*parentLength P j ∧
            ∀ upper,
              innerCount upper (Ioc l (l+r*parentLength P j)) (partnerBand upper y b d) b N row ≤
                2 * (n * (3*M*(r*max 1 (2*p))) * N) + 3 * (b^2)⁻¹ * x) := by
  dsimp only
  have hp := growing_parent_event μ hJ hμ hM₀ hM hn hlarge N hr.le hP hlo hhi hab hb hx
    (d := d)
  have hshort := growing_short_count_event μ hJ hμ hM₀ hM n hr hP hb.le hε
    (show y-b ≤ l by linarith) (hhi.trans (add_le_add_left hab y))
  refine (hp.union hshort).mono le_rfl ?_
  intro s hs
  refine ⟨hs.1.1,hs.2.1,fun p hp₀ hpP => ⟨hs.2.2 p hp₀ hpP, ?_⟩⟩
  obtain ⟨j, hjp, hjlen⟩ := dyadic_parents_cover hpP
  refine ⟨j,add_le_add_left (mul_le_mul_of_nonneg_left hjp hr.le) l, fun upper => ?_⟩
  exact (hs.1.2 upper j).trans (by gcongr; exact hjlen)

#print axioms growing_sampling_event

end
end GW.LEANUNIF
