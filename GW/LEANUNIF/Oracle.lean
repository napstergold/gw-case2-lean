import GW.LEANK1.Moving

/-! Oracle moments on the actual clipped growing-window parents. -/

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace GW.LEANUNIF

open LEANG1 LEANMIX LEANK1 LEANJ5B
open private measurable_growing growing_bound from GW.LEANK1.Moving

noncomputable section

/-- The terminal endpoint is itself a parent when the dyadic scale
exceeds the available length. -/
def crossingParent (l r a P : ℝ) (j : ℕ) : ℝ :=
  l+r*min (2*(a*2^j)) P

/-- The same clipped parent covers the comparison block and stays within
twice its lower scaled length. -/
theorem crossing_parent_geometry {l r a P : ℝ} (hr : 0 < r) (ha : 1 ≤ a) (hP : 0 ≤ P)
    (j : ℕ) :
    l ≤ crossingParent l r a P j ∧ crossingParent l r a P j ≤ l+r*P ∧
    (crossingParent l r a P j-l)/r ≤ 2*(a*2^j) ∧
    ∀ p ≤ min (2*(a*2^j)) P, l+r*p ≤ crossingParent l r a P j := by
  have hlo : 0 ≤ min (2*(a*2^j)) P := le_min (by positivity) hP
  refine ⟨le_add_of_nonneg_right (mul_nonneg hr.le hlo), ?_, ?_, ?_⟩
  · exact add_le_add_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le) _
  · rw [crossingParent, add_sub_cancel_left, mul_comm r, mul_div_cancel_right₀ _ hr.ne']
    exact min_le_left _ _
  · intro p hp
    exact add_le_add_left (mul_le_mul_of_nonneg_left hp hr.le) _

/-- On the clipped dyadic parents, the moving score's fourth-moment
budget and the population drift hold with the same window endpoints
and level function as the finite right crossing. -/
theorem eventual_moving_oracle_budgets
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y α C : ℝ} (hK : ∀ q, |J q| ≤ K) (hcont : ContinuousAt J (y,y))
    (hdiag : 0 < J (y,y)) (hy : 0 < y) (hy' : y < 1) (hα : 1/3 < α) (hα' : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ a z P : ℝ, 1 ≤ a → z ≤ a/2 → 0 ≤ P →
      LEANI1.scale n * |z| ≤ C * LEANI1.cutoff (1/3) n →
      LEANI1.scale n * |a+P| ≤ C * LEANI1.cutoff (1/3) n →
      let r := LEANI1.scale n
      let b := LEANI1.cutoff α n
      let x := LEANINT.testLevel y z n
      let l := y+r*a
      let w := midpointLevel y b x
      let q := crossingParent l r a P
      let V := 16*(2*J (y,y)/3+1)
      (∀ j, q j < y+b) ∧
      (∀ j, 96 * (n * (∫ o, growingMark y b r l (q j) w o ^ 4 ∂observationLaw μ id) +
        (n * (∫ o, growingMark y b r l (q j) w o ^ 2 ∂observationLaw μ id)) ^ 2) ≤
        96 * ((2*r/b)^2*V+V^2) * (a*2^j)^2) ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ P →
        (2*J (y,y)/3)/16 * (p*(2*a+p)) ≤
          ∫ s : Sample n, ∑ i, growingMark y b r l (l+r*p) w (s i) ∂sampleLaw μ id n := by
  let width := fun n : ℕ => C * LEANI1.cutoff (1/3) n
  obtain ⟨hwidth, hratio⟩ := cube_root_strip_limits (C := C) hα
  have hα₀ : 0 < α := (by norm_num : (0 : ℝ) < 1/3).trans hα
  filter_upwards [eventual_growing_prefix_drift μ hJ hμ hK hcont hdiag hy hy' hα₀ hα' width hwidth hratio,
    eventual_center_parent_second μ hJ hμ hK hcont hdiag.le hy hy' hα₀ width hwidth hratio,
    LEANI1.eventually_cutoff_geometry (z := 0) (R := 0) hy hy' hα₀,
    hratio.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    eventually_gt_atTop (1 : ℕ)] with n hdrift hsecond ⟨hb,h₀,h₁,_,_⟩ hratio' hn
  intro a z P ha hz hP hx hP'
  dsimp only
  let r := LEANI1.scale n
  let b := LEANI1.cutoff α n
  let l := y+r*a
  let u := l+r*P
  let x := LEANINT.testLevel y z n
  let w := midpointLevel y b x
  let q := crossingParent l r a P
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos
    (mul_pos (zero_lt_one.trans hn') (Real.log_pos hn')) _)
  have hsmall : width n ≤ b/2 := by
    have h : width n ≤ (1/2 : ℝ)*b := (div_le_iff₀ hb).mp hratio'
    linarith only [h]
  have hgeo (j : ℕ) := crossing_parent_geometry (l := l) hr ha hP j
  have hL : y ≤ l := le_add_of_nonneg_right (mul_nonneg hr.le (by linarith))
  have hU : u-y ≤ width n := by
    change l+r*P-y ≤ _
    have hAP : 0 ≤ a+P := by linarith
    rw [abs_of_nonneg hAP] at hP'
    calc
      _ = r*(a+P) := by dsimp [l]; ring
      _ ≤ _ := hP'
  have hloc (t : ℝ) (ht₁ : l ≤ t) (ht₂ : t ≤ u) : |t-y| ≤ width n := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hL.trans ht₁))]
    exact (sub_le_sub_right ht₂ _).trans hU
  have hu : l ≤ u := le_add_of_nonneg_right (mul_nonneg hr.le hP)
  have hparent (j : ℕ) : q j < y+b := by
    have h := (abs_le.mp (hloc _ (hgeo j).1 (hgeo j).2.1)).2
    linarith
  have hw : Measurable w :=
    measurable_const.max (measurable_const.min ((measurable_const.add measurable_id).div_const _))
  have hlevel (t : ℝ) : |w t-y| ≤ b/2 := by
    rw [abs_le]
    unfold w midpointLevel
    constructor
    · have h := le_max_left (y-b/2) (min (y+b/2) ((x+t)/2))
      linarith
    · have h := max_le (show y-b/2 ≤ y+b/2 by linarith)
        (min_le_left (y+b/2) ((x+t)/2))
      linarith
  refine ⟨hparent, ?_, ?_⟩
  · apply dyadic_mark_energy_of_second μ n _ (fun _ => measurable_growing hw ..) ha
      (show 0 ≤ 16*(2*J (y,y)/3+1) by positivity) (fun _ => growing_bound hr.le hb h₀ h₁ hlevel)
    intro j
    have hm := growing_second_moment_le μ (l := l) (b := q j) hw hr.le hb h₀ h₁ hlevel
    have h₂ := hsecond l (q j) (hgeo j).1 (hloc l le_rfl hu)
      (hloc _ (hgeo j).1 (hgeo j).2.1)
    have h₃ := mul_le_mul_of_nonneg_left (hgeo j).2.2.1
      (show 0 ≤ 2*(2*J (y,y)/3+1) by positivity)
    have h₄ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)
    dsimp only at h₂
    nlinarith only [h₄, h₂, h₃]
  · intro p hp hpP
    have hAP : 0 ≤ a+p := by linarith
    have hp' : r*|a+p| ≤ width n := by
      rw [abs_of_nonneg hAP]
      calc
        _ ≤ r*|a+P| := by
          rw [abs_of_nonneg (show 0 ≤ a+P by linarith)]
          gcongr
        _ ≤ _ := hP'
    have h := hdrift a z p ha hz hp hx hp'
    dsimp only at h
    rw [growing_sample_mean μ n hw hr.le hb h₀ h₁ hlevel]
    simpa only [l, ← mul_add, add_assoc] using h

#print axioms crossing_parent_geometry
#print axioms eventual_moving_oracle_budgets

end
end GW.LEANUNIF
