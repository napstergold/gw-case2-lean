import GW.LEANUNIF.Oracle
import GW.LEANTERM.Growing
import GW.LEANPEEL2.Crossing

/-! The clipped oracle and the terminal damping use the same midpoint on
the comparison interval, including the two data orientations. -/

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace GW.LEANUNIF

open LEANG1 LEANMIX LEANJ4C LEANPEEL2 LEANTERM LEANK1 LEANJ5B
open private boundaryMark_mem from GW.LEANPEEL2.Buckets
open private rowGap_floor from GW.LEANTERM.Terminal

noncomputable section

/-- The terminal penalty depends on the test levels only at retained
visits in its half-open window. -/
theorem terminal_penalty_congr_on_window {n : ℕ} (s : Sample n) {W B : Set ℝ}
    (H : Observation → ℝ → ℝ) {w w' : ℝ → ℝ} {x r η u : ℝ} (hr : 0 < r)
    (hcut : W ⊆ Iic u) (hw : EqOn w w' W) :
    r * boundaryPenalty s id w W B (fun i => H (s i)) x r η =
      r * boundaryPenalty s id w' W B (fun i => H (s i)) x r η := by
  rw [scaled_terminal_penalty_eq s H w hr hcut, scaled_terminal_penalty_eq s H w' hr hcut]
  apply Finset.sum_congr rfl
  intro i _
  unfold retainedPayoff
  cases h : boundaryMark id W B (reduce (s i)) with
  | none => simp
  | some tm =>
    obtain ⟨t,m⟩ := tm
    simp [hw (boundaryMark_mem h)]

/-- LEANTERM's mean bound also applies to the globally clipped midpoint
used to obtain the oracle moment bounds. -/
theorem clipped_terminal_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (n m N : ℕ) {l u x r y b D q M η : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hD : 0 < D) (hq : 0 < q) (hη : 0 ≤ η)
    (hM : 0 ≤ M) (hJM : ∀ p, J p ≤ M) (hy : y ∈ Icc (0 : ℝ) 1)
    (hlu : l ≤ u) (hlo : y-b < l) (hhi : u ≤ y+b)
    (hm : u ≤ l+m*r) (hN : 1 < b*(2:ℝ)^N)
    (hx : |x-y| ≤ b/2) (hW : ∀ t ∈ Ico l u, |t-y| ≤ b/2) :
    let H := rowEnvelope y b D q
    let w := midpointLevel y b x
    (∫ s : Sample n, r * boundaryPenalty s id w (Ico l u) (Ioo (y-b) (y+b))
      (fun i => H (s i)) x r η ∂sampleLaw μ id n) ≤
      (4*(q^2)⁻¹ + 24*(N:ℝ)*((D/2)^2)⁻¹) * n * M * r^3 *
        Real.exp (-(l-x)/(2*r)) / (1-Real.exp (-(1/2 : ℝ))) +
        η * (4*n*M*(u-l)*b^2) := by
  dsimp only
  have heq (t : ℝ) (ht : t ∈ Ico l u) :
      midpointLevel y b x t = (x+t)/2 := midpointLevel_eq hx (hW t ht)
  have hcongr (s : Sample n) := terminal_penalty_congr_on_window s (B := Ioo (y-b) (y+b))
    (W := Ico l u) (x := x) (η := η) (rowEnvelope y b D q) hr (fun _ ht => ht.2.le)
    (show EqOn (midpointLevel y b x) (fun t => (x+t)/2) (Ico l u) from fun {_} ht => heq _ ht)
  simp_rw [hcongr]
  exact growing_terminal_mean μ hJ hμ n m N hr hb hD hq hη hM hJM hy hlu hlo hhi hm hN

#print axioms terminal_penalty_congr_on_window
#print axioms clipped_terminal_mean

/-- Finite right crossing with LEANTERM's concrete row envelope and the
clipped midpoint from the oracle. The remaining stochastic inputs are
the oracle moments and the common exterior event. -/
theorem compact_growing_crossing (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (n mSlice N : ℕ) {y b l e u x r a κ V ε η D q M A m : ℝ}
    (hr : 0 < r) (hb : 0 < b) (h₀ : b ≤ y) (h₁ : b ≤ 1-y)
    (hlu : l ≤ u) (hlo : y-b < l) (hhi : u < y+b)
    (heu : e ≤ u) (hea : a ≤ (e-l)/r) (ha : 1 ≤ a)
    (hκ : 0 < κ) (hV : 0 ≤ V) (hε : 0 ≤ ε) (hsmall : 7*ε < κ)
    (hη : 0 < η) (hη' : η ≤ 1/2)
    (hbD : b ≤ D) (hD : D ≤ 1) (hq : 0 < q) (hM : 0 ≤ M)
    (hJM : ∀ p, J p ≤ M) (hSlice : u ≤ l+mSlice*r) (hN : 1 < b*(2:ℝ)^N)
    (hx : x < l) (hxA : |x-y| ≤ A) (hm : 0 ≤ m)
    (hbuf : 2*(A+m) ≤ b) (hq₀ : q ≤ y-A) (hq₁ : y+A ≤ 1-q)
    (hW : ∀ t ∈ Icc l u, |t-y|+m ≤ A) (hstop : x-r*Real.log η ≤ u-m)
    (hone : x-r*Real.log η ≤ 1)
    (ball : Sample n → (ℝ → ℝ) → Prop)
    (hball : ∀ s F, F ∈ fits s → ball s F → ∀ t, |t-y| ≤ D → |F t-t| ≤ m)
    {β : ℝ≥0∞} :
    let w := midpointLevel y b x
    let parent := crossingParent l r a ((u-l)/r)
    (∀ j, 96 * (n * (∫ o, growingMark y b r l (parent j) w o ^ 4 ∂observationLaw μ id) +
      (n * (∫ o, growingMark y b r l (parent j) w o ^ 2 ∂observationLaw μ id)) ^ 2) ≤
      V * (a*2^j)^2) →
    (∀ p : ℝ, a ≤ p → p ≤ (u-l)/r →
      4*κ*(p*(2*a+p)) ≤ ∫ s : Sample n, ∑ i, growingMark y b r l (l+r*p) w (s i)
        ∂sampleLaw μ id n) →
    LEANG3.Except (sampleLaw μ id n) β (fun s =>
      (∀ i j, (s i).1.val j ≠ l ∧ (s i).1.val j ≠ u) ∧
      ∀ F ∈ fits s, ball s F → ∀ p : ℝ, a ≤ p → p ≤ (u-l)/r →
        |r * exteriorCorrection s F w (Ioc l (l+r*p)) y b| +
          (∑ i, shortRow (Ico l u) (Ioo (y-b) (y+b)) (l+r*p) (s i)) ≤
            ε*(p+Real.sqrt p+1)) →
    let pen := (4*(q^2)⁻¹ + 24*(N:ℝ)*((D/2)^2)⁻¹) * n * M * r^3 *
        Real.exp (-(l-x)/(2*r)) / (1-Real.exp (-(1/2 : ℝ))) +
        η * (4*n*M*(u-l)*b^2)
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal ((64/63)*V/(κ^4*a^6)) + β + ENNReal.ofReal (pen/(κ*a^2)))
      (fun s => ∀ F ∈ fits s, ball s F → x < F e) := by
  dsimp only
  intro henergy hmean hgood
  let w := midpointLevel y b x
  let H := rowEnvelope y b D q
  let Bound := r^2*(min q (D/2*b)^2)⁻¹ * Real.exp ((x-(y-b/2))/r)
  have hA : A ≤ b/2 := by linarith
  have hW' (t : ℝ) (ht : t ∈ Icc l u) : |t-y| ≤ b/2 := by linarith [hW t ht]
  have hmid (t : ℝ) (ht : t ∈ Icc l u) : w t = (x+t)/2 :=
    midpointLevel_eq (hxA.trans hA) (hW' t ht)
  have hw : Measurable w :=
    measurable_const.max (measurable_const.min ((measurable_const.add measurable_id).div_const _))
  have hlevel (t : ℝ) : |w t-y| ≤ b/2 := by
    unfold w midpointLevel
    apply abs_le.mpr
    constructor
    · linarith [le_max_left (y-b/2) (min (y+b/2) ((x+t)/2))]
    · linarith [max_le (show y-b/2 ≤ y+b/2 by linarith) (min_le_left (y+b/2) ((x+t)/2))]
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hD' : 0 < D := hb.trans_le hbD
  have hη₁ : η ≤ 1 := hη'.trans (by norm_num)
  have hgeo (j : ℕ) := crossing_parent_geometry (l := l) hr ha (div_nonneg (sub_nonneg.mpr hlu) hr.le) j
  have hparent (j : ℕ) : crossingParent l r a ((u-l)/r) j < y+b := by
    have h := (hgeo j).2.1
    rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel] at h
    exact h.trans_lt hhi
  have hpen := clipped_terminal_mean μ hJ hμ n mSlice N hr hb hD' hq hη.le hM hJM hy
    hlu hlo hhi.le hSlice hN (hxA.trans hA) (fun _ ht => hW' _ (Ico_subset_Icc_self ht))
  refine strict_right_of_growing_prefixes μ n hr hb h₀ h₁ hlo hhi heu hea ha hκ hV hε hsmall
    hη.le hη' (LeanHalv.psi_zero_of_cutoff hr hη hη₁ hone)
    w hw hlevel H (measurable_rowEnvelope y b D q) (Bound := Bound) (by positivity)
    ?_ ball ?_ ?_ (crossingParent l r a ((u-l)/r)) hparent
    (fun j p _ hp => (hgeo j).2.2.2 p hp) henergy hmean hpen hgood
  · intro o j
    have hfloor : 0 < min q (D/2*b) := lt_min hq (by positivity)
    have hg := rowGap_floor (y := y) (q := q) (b := b) hD'.le o
    have henv : H o (o.1.val j) ≤ (min q (D/2*b)^2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hfloor) (pow_le_pow_left₀ hfloor.le hg 2)
    have hExp : Real.exp (-(w (o.1.val j)-x)/r) ≤ Real.exp ((x-(y-b/2))/r) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hlevel (o.1.val j))).1]) hr.le
    exact ⟨by unfold H rowEnvelope; positivity,
      mul_le_mul (mul_le_mul_of_nonneg_left henv (sq_nonneg r)) hExp (Real.exp_pos _).le (by positivity)⟩
  · intro s F hF hf
    have hlocal := hball s F hF hf u ((hW' u ⟨hlu,le_rfl⟩).trans (by linarith))
    apply LeanHalv.psi_zero_of_cutoff hr hη hη₁
    linarith only [hstop,(abs_le.mp hlocal).1]
  · intro s F hF hf i t mark ht
    have hWb : Ico l u ⊆ Ioo (y-b) (y+b) :=
      fun _ ht' => ⟨hlo.trans_le ht'.1,ht'.2.trans hhi⟩
    have ht' := Ico_subset_Icc_self (boundaryMark_mem ht)
    have hFerror := hball s F hF hf t ((hW' t ht').trans (by linarith))
    have hwl : x < w t := by rw [hmid t ht']; linarith [ht'.1]
    have hwy : |w t-y| ≤ A := by
      rw [hmid t ht']
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hxA).1,(abs_le.mp (hW' t ht')).1,
        (abs_le.mp (show |t-y| ≤ A by linarith [hW t ht'])).1],
        by linarith [(abs_le.mp hxA).2,(abs_le.mp (show |t-y| ≤ A by linarith [hW t ht'])).2]⟩
    have hFy : |F t-y| ≤ A := by
      have hh := abs_add_le (F t-t) (t-y)
      rw [sub_add_sub_cancel] at hh
      linarith only [hh,hFerror,hW t ht']
    refine retained_direction_of_row_gap hF.1.1 hy hb hbD hD hq
      (show 2*(A+m) ≤ b from hbuf) hWb (hball s F hF hf)
      hr hη.le hwl ht ?_
    intro z hz
    change z ∈ Icc (min (w t) (F t)) (max (w t) (F t)) at hz
    have hz₀ := (le_min (by linarith [(abs_le.mp hwy).1] : y-A ≤ w t)
      (by linarith [(abs_le.mp hFy).1] : y-A ≤ F t)).trans hz.1
    have hz₁ := hz.2.trans (max_le (by linarith [(abs_le.mp hwy).2] : w t ≤ y+A)
      (by linarith [(abs_le.mp hFy).2] : F t ≤ y+A))
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩, hq₀.trans hz₀, hz₁.trans hq₁⟩

#print axioms compact_growing_crossing

end
end GW.LEANUNIF
