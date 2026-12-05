import GW.LEANFBALL.FittingBalls

/-! The geometry of the one-sided preliminary comparison. The cutoff
follows the centre and the damping scale remains freely selectable. -/

open Filter Set
open scoped BigOperators Topology

namespace GW.LEANFBALL

open LEANG1 LEANMIX LEANJ4C LEANSW LeanHalv

noncomputable def comparisonWindow (y Δ : ℝ) : Set ℝ := Ico (y - Δ / 8) (y + 3 * Δ)

noncomputable def comparisonBand (y b : ℝ) : Set ℝ := Ioo (y - b) (y + b)

noncomputable def comparisonLevel (y Δ t : ℝ) : ℝ := (t + (y - Δ / 4)) / 2

/-- The best lower bound for an affine gap on the comparison segment
is its minimum at the two endpoints. -/
theorem segment_gap_min (m : Mark) (a b : ℝ) {z : ℝ} (hz : z ∈ uIcc a b) :
    min (m.gap a) (m.gap b) ≤ m.gap z := by
  obtain ⟨hl, hu⟩ := hz
  cases m <;> simp only [Mark.gap]
  · exact hl
  · rcases le_total a b with hab | hba
    · rw [min_eq_right (by linarith : 1 - b ≤ 1 - a)]
      rw [max_eq_right hab] at hu
      linarith
    · rw [min_eq_left (by linarith : 1 - a ≤ 1 - b)]
      rw [max_eq_left hba] at hu
      linarith
  · rename_i p
    rcases le_total a b with hab | hba
    · rw [min_eq_left (by linarith : a - p ≤ b - p)]
      rw [min_eq_left hab] at hl
      linarith
    · rw [min_eq_right (by linarith : b - p ≤ a - p)]
      rw [min_eq_right hba] at hl
      linarith
  · rename_i p
    rcases le_total a b with hab | hba
    · rw [min_eq_right (by linarith : p - b ≤ p - a)]
      rw [max_eq_right hab] at hu
      linarith
    · rw [min_eq_left (by linarith : p - a ≤ p - b)]
      rw [max_eq_left hba] at hu
      linarith

/-- Retained marks have positive gaps along the entire test-to-fit segment.
For an exterior partner this only uses the fitted values at the two cutoff
endpoints. The fit can be far from the identity outside the local ball. -/
theorem comparison_retained_gap {F : ℝ → ℝ} (hF : Monotone F)
    {y Δ b : ℝ} (hΔ : 0 < Δ) (hb : 10 * Δ ≤ b)
    (hlo : 5 * Δ ≤ y) (hhi : 5 * Δ ≤ 1 - y)
    (hlocal : ∀ t ∈ Icc (y - b) (y + b), |F t - t| ≤ Δ)
    {c : Cell} (horder : ∀ a b, c = .inr (.inl (a,b)) → a ≤ b)
    {t : ℝ} {m : Mark}
    (hm : boundaryMark F (comparisonWindow y Δ) (comparisonBand y b) c = some (t,m)) :
    y - Δ / 4 < comparisonLevel y Δ t ∧
      Δ ≤ min (m.gap (comparisonLevel y Δ t)) (m.gap (F t)) := by
  have ht_bounds {v : ℝ} (hv : v ∈ comparisonWindow y Δ) :
      y - Δ / 4 < comparisonLevel y Δ v ∧
        y - Δ ≤ comparisonLevel y Δ v ∧ comparisonLevel y Δ v ≤ y + 2 * Δ ∧
        y - 2 * Δ ≤ F v ∧ F v ≤ y + 4 * Δ := by
    change y - Δ / 8 ≤ v ∧ v < y + 3 * Δ at hv
    have hf := abs_le.mp (hlocal v ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    unfold comparisonLevel
    exact ⟨by linarith [hv.1], by linarith [hv.1], by linarith [hv.2],
      by linarith [hv.1, hf.1], by linarith [hv.2, hf.2]⟩
  have hl := (abs_le.mp (hlocal (y-b) ⟨le_rfl, by linarith⟩)).2
  have hu := (abs_le.mp (hlocal (y+b) ⟨by linarith, le_rfl⟩)).1
  have hpartnerL {u v : ℝ} (hv : v ∈ comparisonWindow y Δ) (h : u ≤ v)
      (hu : u ∉ comparisonBand y b) : F u ≤ y - b + Δ := by
    have hv' : v < y + b := lt_of_lt_of_le hv.2 (by linarith)
    have hcut : u ≤ y - b := le_of_not_gt fun h' => hu ⟨h', h.trans_lt hv'⟩
    exact (hF hcut).trans (by linarith)
  have hpartnerU {u v : ℝ} (hv : v ∈ comparisonWindow y Δ) (h : v ≤ u)
      (hu' : u ∉ comparisonBand y b) : y + b - Δ ≤ F u := by
    have hv' : y - b < v := lt_of_lt_of_le (by linarith) hv.1
    have hcut : y + b ≤ u := le_of_not_gt fun h' => hu' ⟨hv'.trans_le h, h'⟩
    exact (by linarith only [hu] : y + b - Δ ≤ F (y+b)).trans (hF hcut)
  classical
  rcases c with a | (⟨a,c⟩ | c)
  · by_cases ha : a ∈ comparisonWindow y Δ
    · simp [boundaryMark, ha] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨hx, hw₀, _, hf₀, _⟩ := ht_bounds ha
      exact ⟨hx, le_min (by simp only [Mark.gap]; linarith) (by simp only [Mark.gap]; linarith)⟩
    · simp [boundaryMark, ha] at hm
  · have hac := horder a c rfl
    by_cases ha : a ∈ comparisonWindow y Δ ∧ c ∉ comparisonBand y b
    · simp [boundaryMark, ha] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨hx, _, hw₁, _, hf₁⟩ := ht_bounds ha.1
      have hp := hpartnerU ha.1 hac ha.2
      exact ⟨hx, le_min (by simp only [Mark.gap]; linarith) (by simp only [Mark.gap]; linarith)⟩
    · by_cases hc : c ∈ comparisonWindow y Δ ∧ a ∉ comparisonBand y b
      · simp [boundaryMark, ha, hc] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨hx, hw₀, _, hf₀, _⟩ := ht_bounds hc.1
        have hp := hpartnerL hc.1 hac hc.2
        exact ⟨hx, le_min (by simp only [Mark.gap]; linarith) (by simp only [Mark.gap]; linarith)⟩
      · simp [boundaryMark, ha, hc] at hm
  · by_cases hc : c ∈ comparisonWindow y Δ
    · simp [boundaryMark, hc] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨hx, _, hw₁, _, hf₁⟩ := ht_bounds hc
      exact ⟨hx, le_min (by simp only [Mark.gap]; linarith) (by simp only [Mark.gap]; linarith)⟩
    · simp [boundaryMark, hc] at hm

/-- The gap certificate is read from the two fitted denominators. -/
noncomputable def comparisonGap {n : ℕ} (row : Sample n) (F : ℝ → ℝ)
    (y Δ b : ℝ) (i : Fin n) (_ : ℝ) : ℝ :=
  ((boundaryMark F (comparisonWindow y Δ) (comparisonBand y b) (reduce (row i))).map
    fun (t,m) => min (m.gap (comparisonLevel y Δ t)) (m.gap (F t))).getD 1

/-- The preliminary geometry discharges all the non-budget fields of
the actual sample prefix certificate. Only the corrected prefix lower
bound and the damping/count inequality are required. -/
theorem preliminary_margin_of_budgets {n : ℕ} {row : Sample n} {F : ℝ → ℝ}
    (hF : F ∈ fits row) {y Δ b ρ D : ℝ} (hΔ : 0 < Δ) (hρ : 0 < ρ)
    (hb : 10 * Δ ≤ b) (hlo : 5 * Δ ≤ y) (hhi : 5 * Δ ≤ 1 - y)
    (hlocal : ∀ t ∈ Icc (y - b) (y + b), |F t - t| ≤ Δ)
    (hprefix : ∀ c ∈ Icc y (y + 3 * Δ),
      D ≤ boundaryPrefix row F (comparisonLevel y Δ)
        (comparisonWindow y Δ) (comparisonBand y b) ρ c)
    (hpen : boundaryPenalty row F (comparisonLevel y Δ) (comparisonWindow y Δ)
      (comparisonBand y b) (fun i t => (comparisonGap row F y Δ b i t ^ 2)⁻¹)
        (y - Δ / 4) ρ (Real.exp (-Δ / ρ)) < (1 - Real.exp (-Δ / ρ)) * D) :
    Nonempty (SamplePrefixMargin row F y (y - Δ / 4)) := by
  let η := Real.exp (-Δ / ρ)
  have hη₀ : 0 < η := Real.exp_pos _
  have hη₁ : η ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le)
  have hcut : (y - Δ / 4) - ρ * Real.log η = y + 3 * Δ / 4 := by
    dsimp only [η]
    rw [Real.log_exp]
    field_simp
    ring
  have hterminal := (abs_le.mp (hlocal (y + 3*Δ) ⟨by linarith, by linarith⟩)).1
  exact ⟨{
    l := y - Δ / 8
    u := y + 3 * Δ
    r := ρ
    η := η
    D := D
    B := comparisonBand y b
    w := comparisonLevel y Δ
    gap := comparisonGap row F y Δ b
    eval_le := by linarith
    radius_pos := hρ
    eta_nonneg := hη₀.le
    eta_le_one := hη₁
    stop_one := psi_zero_of_cutoff hρ hη₀ hη₁ (by rw [hcut]; linarith)
    stop_terminal := psi_zero_of_cutoff hρ hη₀ hη₁ (by rw [hcut]; linarith)
    window_subset := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    segment_gap := by
      intro i t m hm
      have horder (a c : ℝ) (h : reduce (row i) = .inr (.inl (a,c))) : a ≤ c := by
        generalize row i = o at h
        obtain ⟨v,j⟩ := o
        change occupied v j = .inr (.inl (a,c)) at h
        have hmid : occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) :=
          occupied_middle v 0
        have hlast : occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) := occupied_last v
        fin_cases j
        · simp [occupied_zero] at h
        · simp [hmid] at h
          obtain ⟨rfl, rfl⟩ := h
          exact (v.property.1 (by decide : (0 : Fin 2) < 1)).le
        · simp [hlast] at h
      have ⟨hx, hg⟩ := comparison_retained_gap hF.1.1 hΔ hb hlo hhi hlocal horder hm
      have heq : comparisonGap row F y Δ b i t =
          min (m.gap (comparisonLevel y Δ t)) (m.gap (F t)) := by
        unfold comparisonGap
        change boundaryMark F (comparisonWindow y Δ) (comparisonBand y b)
          (reduce (row i)) = some (t,m) at hm
        rw [hm]
        rfl
      exact ⟨hx, heq.symm ▸ hΔ.trans_le hg, fun z hz => heq.symm ▸ segment_gap_min m _ _ hz⟩
    prefix_lower := hprefix
    penalty_lt := hpen
  }⟩

/-- The logarithmic retention band fits inside the halving buffer uniformly
over all eligible scales, including the coarsest preliminary scale. -/
theorem eventual_comparison_band {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, ∀ Δ ∈ Ioc 0 (LEANJ4A.coarseRadius n),
      10 * Δ ≤ Δ * Real.log n ^ α ∧
        Δ * Real.log n ^ α ≤ LEANJ4A.halvingBuffer r n := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hN
  have hlog := (tendsto_rpow_atTop hα).comp hL
  have hsmall := (power_log_vanishes (by norm_num : (-1 / 5 : ℝ) < 0) (α + 1)).comp hN
  filter_upwards [eventually_gt_atTop (1 : ℕ), hlog.eventually_ge_atTop 10,
    hsmall.eventually_lt_const (show 0 < r / 32 by positivity)] with n hn hlarge hs
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hL₀ : 0 < Real.log n := Real.log_pos hn'
  intro Δ hΔ
  have hb : 0 ≤ Real.log n ^ α := Real.rpow_nonneg hL₀.le _
  refine ⟨?_, ?_⟩
  · simpa only [mul_comm Δ (10 : ℝ)] using mul_le_mul_of_nonneg_left hlarge hΔ.1.le
  ·
    have heq : LEANJ4A.coarseRadius n * Real.log n ^ α * Real.log n =
        (n : ℝ) ^ (-1 / 5 : ℝ) * Real.log n ^ (α + 1) := by
      rw [LEANJ4A.coarseRadius, Real.rpow_add hL₀, Real.rpow_one, mul_assoc]
      norm_num
    have hs' : LEANJ4A.coarseRadius n * Real.log n ^ α * Real.log n < r / 32 := by
      simpa only [heq] using hs
    rw [LEANJ4A.halvingBuffer, le_div_iff₀ (by positivity : 0 < 32 * Real.log n)]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΔ.2 hb) hL₀.le
    linarith only [h, hs', show Δ * Real.log n ^ α * (32 * Real.log n) =
      32 * (Δ * Real.log n ^ α * Real.log n) by ring]

#print axioms segment_gap_min
#print axioms comparison_retained_gap
#print axioms preliminary_margin_of_budgets
#print axioms eventual_comparison_band

end GW.LEANFBALL
