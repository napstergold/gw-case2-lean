import GW.FG_GWC2.Exterior
import GW.LEANJ4C.Transfer
import GW.LEANI2.Geometry

/-! From the measure-theoretic row sums to the raw score of the fixed window.

`LEANJ4C.raw_score_partner_sum` writes the fitted-minus-oracle raw score as `r`
times a sum over the recorded cells.  On the close-partner exclusion event
(`LEANI2.cutoff_exception`) and off a null event, every summand is the exterior
row function of `Exterior.lean` at the constant test level: the dyadic bands
and the remote band partition the partner region.  Combined with
`exterior_dyadic` this is the centered prefix transfer for the raw score. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace GW.FG_GWC2

open GW.LEANEMP (centeredCount)
open LEANG1 LEANMIX

open private observations_eq informative from GW.LEANI2.Geometry

noncomputable section

theorem dyad_zero (b : ℝ) : dyad b 0 = b := by
  unfold dyad
  simp

theorem dyad_succ (b : ℝ) (k : ℕ) : dyad b (k+1) = dyad b k + dyad b k := by
  unfold dyad
  rw [pow_succ]
  ring

theorem dyad_mono {b : ℝ} (hb : 0 ≤ b) {j k : ℕ} (h : j ≤ k) : dyad b j ≤ dyad b k := by
  unfold dyad
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hb

/-- Every `v ∈ [b, 2^N b)` lies in a dyadic band `[2^k b, 2^(k+1) b)`, `k < N`. -/
theorem dyad_band_exists {b : ℝ} (N : ℕ) {v : ℝ} (h₀ : b ≤ v) (h₁ : v < dyad b N) :
    ∃ k, k < N ∧ dyad b k ≤ v ∧ v < dyad b k + dyad b k := by
  induction N with
  | zero =>
      rw [dyad_zero] at h₁
      exact absurd h₀ (not_le.mpr h₁)
  | succ N ih =>
      by_cases h : v < dyad b N
      · obtain ⟨k, hk, hk'⟩ := ih h
        exact ⟨k, Nat.lt_succ_of_lt hk, hk'⟩
      · exact ⟨N, Nat.lt_succ_self N, not_lt.mp h, by rw [← dyad_succ]; exact h₁⟩

/-- Dyadic bands are disjoint. -/
theorem dyad_band_unique {b : ℝ} (hb : 0 ≤ b) {j k : ℕ} {v : ℝ}
    (hj : dyad b j ≤ v ∧ v < dyad b j + dyad b j)
    (hk : dyad b k ≤ v ∧ v < dyad b k + dyad b k) : j = k := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h' : dyad b (j + 1) ≤ dyad b k := dyad_mono hb h
    rw [dyad_succ] at h'
    linarith [hj.2, hk.1]
  · have h' : dyad b (k + 1) ≤ dyad b j := dyad_mono hb h
    rw [dyad_succ] at h'
    linarith [hk.2, hj.1]

theorem rowUp_of_mem {a₀ ℓ : ℝ} {ξf : ℝ → ℝ} {B : Set ℝ} {F : ℝ → ℝ} {s t : ℝ}
    {o : Observation}
    (h : o.2 = 1 ∧ (pair o).1 ∈ Ioc a₀ (a₀ + ℓ) ∧ (pair o).1 ∈ Ioc s t)
    (hB : (pair o).2 ∈ B) :
    rowUp a₀ ℓ ξf B F s t o =
      (ξf (pair o).1 - F (pair o).2)⁻¹ - (ξf (pair o).1 - (pair o).2)⁻¹ := by
  unfold rowUp
  exact indicator_of_mem (show o ∈ rows (Ioc a₀ (a₀ + ℓ)) B ∩
    (fun o => (pair o).1) ⁻¹' Ioc s t from ⟨⟨h.1, h.2.1, hB⟩, h.2.2⟩) _

theorem rowUp_of_not_mem {a₀ ℓ : ℝ} {ξf : ℝ → ℝ} {B : Set ℝ} {F : ℝ → ℝ} {s t : ℝ}
    {o : Observation}
    (h : ¬ ((o.2 = 1 ∧ (pair o).1 ∈ Ioc a₀ (a₀ + ℓ) ∧ (pair o).1 ∈ Ioc s t) ∧
      (pair o).2 ∈ B)) :
    rowUp a₀ ℓ ξf B F s t o = 0 := by
  unfold rowUp
  exact indicator_of_not_mem (fun hm => h ⟨⟨hm.1.1, hm.1.2.1, hm.2⟩, hm.1.2.2⟩) _

theorem rowDown_of_mem {a₀ ℓ : ℝ} {ξf : ℝ → ℝ} {B : Set ℝ} {F : ℝ → ℝ} {s t : ℝ}
    {o : Observation}
    (h : o.2 = 1 ∧ (pair o).2 ∈ Ioc a₀ (a₀ + ℓ) ∧ (pair o).2 ∈ Ioc s t)
    (hB : (pair o).1 ∈ B) :
    rowDown a₀ ℓ ξf B F s t o =
      (ξf (pair o).2 - F (pair o).1)⁻¹ - (ξf (pair o).2 - (pair o).1)⁻¹ := by
  unfold rowDown
  exact indicator_of_mem (show o ∈ rows B (Ioc a₀ (a₀ + ℓ)) ∩
    (fun o => (pair o).2) ⁻¹' Ioc s t from ⟨⟨h.1, hB, h.2.1⟩, h.2.2⟩) _

theorem rowDown_of_not_mem {a₀ ℓ : ℝ} {ξf : ℝ → ℝ} {B : Set ℝ} {F : ℝ → ℝ} {s t : ℝ}
    {o : Observation}
    (h : ¬ ((o.2 = 1 ∧ (pair o).2 ∈ Ioc a₀ (a₀ + ℓ) ∧ (pair o).2 ∈ Ioc s t) ∧
      (pair o).1 ∈ B)) :
    rowDown a₀ ℓ ξf B F s t o = 0 := by
  unfold rowDown
  exact indicator_of_not_mem (fun hm => h ⟨⟨hm.1.1, hm.1.2.2, hm.2⟩, hm.1.2.1⟩) _

/-- The upper dyadic bands and the upper remote band partition `[y+b, 1)`. -/
theorem upper_rows_partition {y b d₁ a₀ ℓ : ℝ} (hb : 0 < b) (hbd : b ≤ d₁)
    (hy₁ : y + d₁ < 1) {N : ℕ} (hN : d₁ ≤ dyad b N) (ξf F : ℝ → ℝ) (s t : ℝ)
    (o : Observation) :
    (∑ k : Fin N, rowUp a₀ ℓ ξf
        (Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁)) F s t o) +
      rowUp a₀ ℓ ξf (Ico (y + d₁) 1) F s t o = rowUp a₀ ℓ ξf (Ico (y + b) 1) F s t o := by
  by_cases hC : o.2 = 1 ∧ (pair o).1 ∈ Ioc a₀ (a₀ + ℓ) ∧ (pair o).1 ∈ Ioc s t
  · by_cases h1 : (pair o).2 < y + d₁
    · have hr : rowUp a₀ ℓ ξf (Ico (y + d₁) 1) F s t o = 0 :=
        rowUp_of_not_mem (fun h => absurd h.2.1 (not_le.mpr h1))
      rw [hr, add_zero]
      by_cases h0 : y + b ≤ (pair o).2
      · obtain ⟨k, hk, hk1, hk2⟩ := dyad_band_exists (b := b) N (v := (pair o).2 - y)
          (by linarith) (by linarith)
        have e1 : rowUp a₀ ℓ ξf
            (Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁)) F s t o =
            (ξf (pair o).1 - F (pair o).2)⁻¹ - (ξf (pair o).1 - (pair o).2)⁻¹ :=
          rowUp_of_mem hC ⟨⟨by linarith, by linarith⟩, h1⟩
        have e2 : rowUp a₀ ℓ ξf (Ico (y + b) 1) F s t o =
            (ξf (pair o).1 - F (pair o).2)⁻¹ - (ξf (pair o).1 - (pair o).2)⁻¹ :=
          rowUp_of_mem hC ⟨h0, by linarith⟩
        have hsum : (∑ j : Fin N, rowUp a₀ ℓ ξf
            (Ico (y + dyad b j) (y + dyad b j + dyad b j) ∩ Iio (y + d₁)) F s t o) =
            rowUp a₀ ℓ ξf
              (Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁)) F s t o := by
          refine Finset.sum_eq_single (⟨k, hk⟩ : Fin N) ?_ ?_
          · intro j _ hj
            refine rowUp_of_not_mem (fun h => hj ?_)
            have hmem := h.2
            have hu : (j : ℕ) = k := dyad_band_unique hb.le (v := (pair o).2 - y)
              ⟨by linarith [hmem.1.1], by linarith [hmem.1.2]⟩ ⟨hk1, hk2⟩
            exact Fin.ext hu
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [hsum, e1, e2]
      · have e2 : rowUp a₀ ℓ ξf (Ico (y + b) 1) F s t o = 0 :=
          rowUp_of_not_mem (fun h => h0 h.2.1)
        have hsum : (∑ j : Fin N, rowUp a₀ ℓ ξf
            (Ico (y + dyad b j) (y + dyad b j + dyad b j) ∩ Iio (y + d₁)) F s t o) = 0 := by
          refine Finset.sum_eq_zero (fun j _ => rowUp_of_not_mem (fun h => h0 ?_))
          have hj := le_dyad hb.le j
          have hmem := h.2
          linarith [hmem.1.1]
        rw [hsum, e2]
    · have h1' : y + d₁ ≤ (pair o).2 := not_lt.mp h1
      have hsum : (∑ j : Fin N, rowUp a₀ ℓ ξf
          (Ico (y + dyad b j) (y + dyad b j + dyad b j) ∩ Iio (y + d₁)) F s t o) = 0 :=
        Finset.sum_eq_zero (fun j _ => rowUp_of_not_mem (fun h => h1 h.2.2))
      rw [hsum, zero_add]
      by_cases h2 : (pair o).2 < 1
      · have e1 : rowUp a₀ ℓ ξf (Ico (y + d₁) 1) F s t o =
            (ξf (pair o).1 - F (pair o).2)⁻¹ - (ξf (pair o).1 - (pair o).2)⁻¹ :=
          rowUp_of_mem hC ⟨h1', h2⟩
        have e2 : rowUp a₀ ℓ ξf (Ico (y + b) 1) F s t o =
            (ξf (pair o).1 - F (pair o).2)⁻¹ - (ξf (pair o).1 - (pair o).2)⁻¹ :=
          rowUp_of_mem hC ⟨by linarith, h2⟩
        rw [e1, e2]
      · have e1 : rowUp a₀ ℓ ξf (Ico (y + d₁) 1) F s t o = 0 :=
          rowUp_of_not_mem (fun h => h2 h.2.2)
        have e2 : rowUp a₀ ℓ ξf (Ico (y + b) 1) F s t o = 0 :=
          rowUp_of_not_mem (fun h => h2 h.2.2)
        rw [e1, e2]
  · have e1 : rowUp a₀ ℓ ξf (Ico (y + d₁) 1) F s t o = 0 :=
      rowUp_of_not_mem (fun h => hC h.1)
    have e2 : rowUp a₀ ℓ ξf (Ico (y + b) 1) F s t o = 0 :=
      rowUp_of_not_mem (fun h => hC h.1)
    have hsum : (∑ j : Fin N, rowUp a₀ ℓ ξf
        (Ico (y + dyad b j) (y + dyad b j + dyad b j) ∩ Iio (y + d₁)) F s t o) = 0 :=
      Finset.sum_eq_zero (fun j _ => rowUp_of_not_mem (fun h => hC h.1))
    rw [hsum, e1, e2, add_zero]

/-- The lower dyadic bands and the lower remote band partition `(0, y-b]`. -/
theorem lower_rows_partition {y b d₁ a₀ ℓ : ℝ} (hb : 0 < b) (hbd : b ≤ d₁)
    (hy₀ : d₁ < y) {N : ℕ} (hN : d₁ ≤ dyad b N) (ξf F : ℝ → ℝ) (s t : ℝ)
    (o : Observation) :
    (∑ k : Fin N, rowDown a₀ ℓ ξf
        (Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁)) F s t o) +
      rowDown a₀ ℓ ξf (Ioc 0 (y - d₁)) F s t o =
        rowDown a₀ ℓ ξf (Ioc 0 (y - b)) F s t o := by
  by_cases hC : o.2 = 1 ∧ (pair o).2 ∈ Ioc a₀ (a₀ + ℓ) ∧ (pair o).2 ∈ Ioc s t
  · by_cases h1 : y - d₁ < (pair o).1
    · have hr : rowDown a₀ ℓ ξf (Ioc 0 (y - d₁)) F s t o = 0 :=
        rowDown_of_not_mem (fun h => absurd h.2.2 (not_le.mpr h1))
      rw [hr, add_zero]
      by_cases h0 : (pair o).1 ≤ y - b
      · obtain ⟨k, hk, hk1, hk2⟩ := dyad_band_exists (b := b) N (v := y - (pair o).1)
          (by linarith) (by linarith)
        have e1 : rowDown a₀ ℓ ξf
            (Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁)) F s t o =
            (ξf (pair o).2 - F (pair o).1)⁻¹ - (ξf (pair o).2 - (pair o).1)⁻¹ :=
          rowDown_of_mem hC ⟨⟨by linarith, by linarith⟩, h1⟩
        have e2 : rowDown a₀ ℓ ξf (Ioc 0 (y - b)) F s t o =
            (ξf (pair o).2 - F (pair o).1)⁻¹ - (ξf (pair o).2 - (pair o).1)⁻¹ :=
          rowDown_of_mem hC ⟨by linarith, h0⟩
        have hsum : (∑ j : Fin N, rowDown a₀ ℓ ξf
            (Ioc (y - dyad b j - dyad b j) (y - dyad b j) ∩ Ioi (y - d₁)) F s t o) =
            rowDown a₀ ℓ ξf
              (Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁)) F s t o := by
          refine Finset.sum_eq_single (⟨k, hk⟩ : Fin N) ?_ ?_
          · intro j _ hj
            refine rowDown_of_not_mem (fun h => hj ?_)
            have hmem := h.2
            have hu : (j : ℕ) = k := dyad_band_unique hb.le (v := y - (pair o).1)
              ⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩ ⟨hk1, hk2⟩
            exact Fin.ext hu
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [hsum, e1, e2]
      · have e2 : rowDown a₀ ℓ ξf (Ioc 0 (y - b)) F s t o = 0 :=
          rowDown_of_not_mem (fun h => h0 h.2.2)
        have hsum : (∑ j : Fin N, rowDown a₀ ℓ ξf
            (Ioc (y - dyad b j - dyad b j) (y - dyad b j) ∩ Ioi (y - d₁)) F s t o) = 0 := by
          refine Finset.sum_eq_zero (fun j _ => rowDown_of_not_mem (fun h => h0 ?_))
          have hj := le_dyad hb.le j
          have hmem := h.2
          linarith [hmem.1.2]
        rw [hsum, e2]
    · have h1' : (pair o).1 ≤ y - d₁ := not_lt.mp h1
      have hsum : (∑ j : Fin N, rowDown a₀ ℓ ξf
          (Ioc (y - dyad b j - dyad b j) (y - dyad b j) ∩ Ioi (y - d₁)) F s t o) = 0 :=
        Finset.sum_eq_zero (fun j _ => rowDown_of_not_mem (fun h => h1 h.2.2))
      rw [hsum, zero_add]
      by_cases h2 : 0 < (pair o).1
      · have e1 : rowDown a₀ ℓ ξf (Ioc 0 (y - d₁)) F s t o =
            (ξf (pair o).2 - F (pair o).1)⁻¹ - (ξf (pair o).2 - (pair o).1)⁻¹ :=
          rowDown_of_mem hC ⟨h2, h1'⟩
        have e2 : rowDown a₀ ℓ ξf (Ioc 0 (y - b)) F s t o =
            (ξf (pair o).2 - F (pair o).1)⁻¹ - (ξf (pair o).2 - (pair o).1)⁻¹ :=
          rowDown_of_mem hC ⟨h2, by linarith⟩
        rw [e1, e2]
      · have e1 : rowDown a₀ ℓ ξf (Ioc 0 (y - d₁)) F s t o = 0 :=
          rowDown_of_not_mem (fun h => h2 h.2.1)
        have e2 : rowDown a₀ ℓ ξf (Ioc 0 (y - b)) F s t o = 0 :=
          rowDown_of_not_mem (fun h => h2 h.2.1)
        rw [e1, e2]
  · have e1 : rowDown a₀ ℓ ξf (Ioc 0 (y - d₁)) F s t o = 0 :=
      rowDown_of_not_mem (fun h => hC h.1)
    have e2 : rowDown a₀ ℓ ξf (Ioc 0 (y - b)) F s t o = 0 :=
      rowDown_of_not_mem (fun h => hC h.1)
    have hsum : (∑ j : Fin N, rowDown a₀ ℓ ξf
        (Ioc (y - dyad b j - dyad b j) (y - dyad b j) ∩ Ioi (y - d₁)) F s t o) = 0 :=
      Finset.sum_eq_zero (fun j _ => rowDown_of_not_mem (fun h => hC h.1))
    rw [hsum, e1, e2, add_zero]

/-- The exterior row function is the single-region row function: partners in
`[y+b, 1)` above and in `(0, y-b]` below. -/
theorem exteriorRow_eq {y b d₁ a₀ ℓ : ℝ} (hb : 0 < b) (hbd : b ≤ d₁) (hy₀ : d₁ < y)
    (hy₁ : y + d₁ < 1) {N : ℕ} (hN : d₁ ≤ dyad b N) (ξf F : ℝ → ℝ) (s t : ℝ)
    (o : Observation) :
    exteriorRow y b d₁ a₀ ℓ ξf N F s t o =
      rowUp a₀ ℓ ξf (Ico (y + b) 1) F s t o + rowDown a₀ ℓ ξf (Ioc 0 (y - b)) F s t o := by
  unfold exteriorRow
  rw [upper_rows_partition hb hbd hy₁ hN, lower_rows_partition hb hbd hy₀ hN]

theorem informative_middle (o : Observation) (h : o.2 = 1) :
    informative o = LEANSW.Observation.middle (pair o).1 (pair o).2 := by
  have h0 : ¬ o.2 = 0 := by rw [h]; decide
  exact (if_neg h0).trans (if_pos h)

theorem middle_mem_observations {n : ℕ} (w : Sample n) (i : Fin n) (hi : (w i).2 = 1) :
    LEANSW.Observation.middle (pair (w i)).1 (pair (w i)).2 ∈ LEANG2.observations w := by
  rw [observations_eq]
  exact List.mem_map.mpr ⟨w i, List.mem_ofFn.mpr ⟨i, rfl⟩, informative_middle (w i) hi⟩

theorem cutPartner_upper {W : Set ℝ} {c u v : ℝ} (hu : u ∈ W) (hc : u ≤ c) :
    LEANJ4C.cutPartner W c (LEANSW.Observation.middle u v) = some v := by
  simp [LEANJ4C.cutPartner, hu, hc]

theorem cutPartner_upper_none {W : Set ℝ} {c u v : ℝ} (hu : u ∈ W) (hc : ¬ u ≤ c) :
    LEANJ4C.cutPartner W c (LEANSW.Observation.middle u v) = none := by
  simp [LEANJ4C.cutPartner, hu, hc]

theorem cutPartner_lower {W : Set ℝ} {c u v : ℝ} (hu : u ∉ W) (hv : v ∈ W) (hc : v ≤ c) :
    LEANJ4C.cutPartner W c (LEANSW.Observation.middle u v) = some u := by
  simp [LEANJ4C.cutPartner, hu, hv, hc]

theorem cutPartner_lower_none {W : Set ℝ} {c u v : ℝ} (hu : u ∉ W)
    (h : ¬ (v ∈ W ∧ v ≤ c)) :
    LEANJ4C.cutPartner W c (LEANSW.Observation.middle u v) = none := by
  simp only [LEANJ4C.cutPartner, if_neg hu, if_neg h]

/-- **One recorded cell.**  With no partner closer than `b` and no visit at the
right end of the window, the summand of `raw_score_partner_sum` is the
single-region row function at the constant level `x`. -/
theorem link_pointwise {x y ρ b c : ℝ} (hρb : ρ ≤ b) (F : ℝ → ℝ) (o : Observation)
    (hsep : o.2 = 1 →
      ((pair o).1 ∈ Ioo (y - ρ) (y + ρ) → (pair o).2 ∉ Ioo (y - b) (y + b)) ∧
      ((pair o).2 ∈ Ioo (y - ρ) (y + ρ) → (pair o).1 ∉ Ioo (y - b) (y + b)))
    (hend : o.2 = 1 → (pair o).1 ≠ y + ρ ∧ (pair o).2 ≠ y + ρ) :
    ((LEANJ4C.cutPartner (Ioo (y - ρ) (y + ρ)) c (informative o)).map
        (fun v => (x - F v)⁻¹ - (x - v)⁻¹)).getD 0 =
      rowUp (y - ρ) (2 * ρ) (fun _ => x) (Ico (y + b) 1) F (y - ρ) c o +
        rowDown (y - ρ) (2 * ρ) (fun _ => x) (Ioc 0 (y - b)) F (y - ρ) c o := by
  have hlt : (pair o).1 < (pair o).2 := o.1.property.1 (by decide : (0 : Fin 2) < 1)
  have hpos : 0 < (pair o).1 := (o.1.property.2 0).1
  have hone : (pair o).2 < 1 := (o.1.property.2 1).2
  by_cases hmark : o.2 = 1
  · obtain ⟨hs1, hs2⟩ := hsep hmark
    obtain ⟨he1, he2⟩ := hend hmark
    rw [informative_middle o hmark]
    by_cases ht : (pair o).1 ∈ Ioo (y - ρ) (y + ρ)
    · have hu : y + b ≤ (pair o).2 := by
        by_contra hcon
        exact hs1 ht ⟨by linarith [ht.1], not_le.mp hcon⟩
      have hdown : rowDown (y - ρ) (2 * ρ) (fun _ => x) (Ioc 0 (y - b)) F (y - ρ) c o = 0 :=
        rowDown_of_not_mem (fun h => by
          have h2 := h.2.2
          linarith [ht.1])
      by_cases htc : (pair o).1 ≤ c
      · have hup : rowUp (y - ρ) (2 * ρ) (fun _ => x) (Ico (y + b) 1) F (y - ρ) c o =
            (x - F (pair o).2)⁻¹ - (x - (pair o).2)⁻¹ :=
          rowUp_of_mem ⟨hmark, ⟨ht.1, by linarith [ht.2]⟩, ⟨ht.1, htc⟩⟩ ⟨hu, hone⟩
        rw [hup, hdown, add_zero]
        simp [cutPartner_upper ht htc]
      · have hup : rowUp (y - ρ) (2 * ρ) (fun _ => x) (Ico (y + b) 1) F (y - ρ) c o = 0 :=
          rowUp_of_not_mem (fun h => htc h.1.2.2.2)
        rw [hup, hdown, add_zero]
        simp [cutPartner_upper_none ht htc]
    · have hup : rowUp (y - ρ) (2 * ρ) (fun _ => x) (Ico (y + b) 1) F (y - ρ) c o = 0 := by
        refine rowUp_of_not_mem (fun h => ht ⟨h.1.2.1.1, ?_⟩)
        have h2 := h.1.2.1.2
        exact lt_of_le_of_ne (by linarith) he1
      by_cases hv : (pair o).2 ∈ Ioo (y - ρ) (y + ρ)
      · have htb : (pair o).1 ≤ y - b := by
          by_contra hcon
          exact hs2 hv ⟨not_le.mp hcon, by linarith [hv.2]⟩
        by_cases hvc : (pair o).2 ≤ c
        · have hdown : rowDown (y - ρ) (2 * ρ) (fun _ => x) (Ioc 0 (y - b)) F (y - ρ) c o =
              (x - F (pair o).1)⁻¹ - (x - (pair o).1)⁻¹ :=
            rowDown_of_mem ⟨hmark, ⟨hv.1, by linarith [hv.2]⟩, ⟨hv.1, hvc⟩⟩ ⟨hpos, htb⟩
          rw [hup, hdown, zero_add]
          simp [cutPartner_lower ht hv hvc]
        · have hdown : rowDown (y - ρ) (2 * ρ) (fun _ => x) (Ioc 0 (y - b)) F (y - ρ) c o =
              0 := rowDown_of_not_mem (fun h => hvc h.1.2.2.2)
          rw [hup, hdown, add_zero]
          simp [cutPartner_lower_none ht (fun h => hvc h.2)]
      · have hdown : rowDown (y - ρ) (2 * ρ) (fun _ => x) (Ioc 0 (y - b)) F (y - ρ) c o =
            0 := by
          refine rowDown_of_not_mem (fun h => hv ⟨h.1.2.1.1, ?_⟩)
          have h2 := h.1.2.1.2
          exact lt_of_le_of_ne (by linarith) he2
        rw [hup, hdown, add_zero]
        simp [cutPartner_lower_none ht (fun h => hv h.1)]
  · have hup : rowUp (y - ρ) (2 * ρ) (fun _ => x) (Ico (y + b) 1) F (y - ρ) c o = 0 :=
      rowUp_of_not_mem (fun h => hmark h.1.1)
    have hdown : rowDown (y - ρ) (2 * ρ) (fun _ => x) (Ioc 0 (y - b)) F (y - ρ) c o = 0 :=
      rowDown_of_not_mem (fun h => hmark h.1.1)
    rw [hup, hdown, add_zero]
    by_cases hm0 : o.2 = 0
    · have hinf : informative o = LEANSW.Observation.left (o.1.val 0) := if_pos hm0
      rw [hinf]
      simp [LEANJ4C.cutPartner]
    · have hinf : informative o = LEANSW.Observation.right (o.1.val 1) :=
        (if_neg hm0).trans (if_neg hmark)
      rw [hinf]
      simp [LEANJ4C.cutPartner]

/-- **The raw score difference is `r` times the exterior row sum.** -/
theorem raw_eq_exterior_sum {n : ℕ} (w : Sample n) (F : ℝ → ℝ) {x y r R s b d₁ : ℝ}
    (hb : 0 < b) (hbd : b ≤ d₁) (hy₀ : d₁ < y) (hy₁ : y + d₁ < 1) (hρb : r * R ≤ b)
    {N : ℕ} (hN : d₁ ≤ dyad b N)
    (hsep : ∀ i, (w i).2 = 1 →
      ((pair (w i)).1 ∈ Ioo (y - r * R) (y + r * R) →
        (pair (w i)).2 ∉ Ioo (y - b) (y + b)) ∧
      ((pair (w i)).2 ∈ Ioo (y - r * R) (y + r * R) →
        (pair (w i)).1 ∉ Ioo (y - b) (y + b)))
    (hend : ∀ i, (w i).2 = 1 → (pair (w i)).1 ≠ y + r * R ∧ (pair (w i)).2 ≠ y + r * R) :
    LEANG2.sampleScore (LEANG2.observations w) F x y r R s -
        LEANG2.sampleScore (LEANG2.observations w) id x y r R s =
      r * ∑ i, exteriorRow y b d₁ (y - r * R) (2 * (r * R)) (fun _ => x) N F
        (y - r * R) (y + r * s) (w i) := by
  rw [LEANJ4C.raw_score_partner_sum, observations_eq, List.map_map, List.map_ofFn,
    List.sum_ofFn]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show ((LEANJ4C.cutPartner (Ioo (y - r * R) (y + r * R)) (y + r * s)
      (informative (w i))).map (fun v => (x - F v)⁻¹ - (x - v)⁻¹)).getD 0 = _
  rw [link_pointwise hρb F (w i) (hsep i) (hend i),
    exteriorRow_eq hb hbd hy₀ hy₁ hN]

/-- The two coordinate lines through a point are Lebesgue null in the plane. -/
theorem volume_cross_zero (c₀ : ℝ) :
    volume (({c₀} : Set ℝ) ×ˢ (univ : Set ℝ) ∪ (univ : Set ℝ) ×ˢ ({c₀} : Set ℝ)) = 0 := by
  have h1 : volume (({c₀} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h2 : volume ((univ : Set ℝ) ×ˢ ({c₀} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  exact le_antisymm ((measure_union_le _ _).trans (le_of_eq (by rw [h1, h2, add_zero])))
    (zero_le _)

/-- **Centered prefix transfer for the raw score (fixed window).**  Outside one
exceptional event, whose probability is at most the failure probability of
`exterior_dyadic` plus the close-partner bound `16 n J̄ (rR) b²`, the raw
fitted-minus-oracle score at every cut `σ i ∈ [-R, R]` differs from `r` times
the population term `n ∫ exteriorRow` by at most `r` times the band bounds,
simultaneously for every member of an arbitrary family of fits in the
deterministic tube class. -/
theorem raw_transfer (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {Jbar : ℝ} (hJbar : 0 < Jbar) (hJle : ∀ p ∈ orderedTriangle 0 1, J p ≤ Jbar)
    {x y r R a b d₁ m : ℝ} (hr : 0 < r) (hR : 0 < R) (hm : 0 < m)
    (hRa : r * R ≤ a) (hxa : |x - y| ≤ a) (ham : a + m ≤ b / 4) (hbd : b ≤ d₁)
    (hy₀ : d₁ < y) (hy₁ : y + d₁ < 1)
    (hsq : ∀ p ∈ Ioo (y - b) (y + b) ×ˢ Ioo (y - b) (y + b), J p ≤ Jbar)
    {N : ℕ} (hN : d₁ ≤ dyad b N) (z : Fin N → ℝ) (hz : ∀ k, 0 < z k) {zr : ℝ}
    (hzr : 0 < zr) {n : ℕ} (hn : 0 < n) {ι : Type*}
    (F : ι → ℝ → ℝ) (hF : ∀ i, Monotone (F i))
    (hF01 : ∀ i, ∀ v ∈ Ioo (0:ℝ) 1, F i v ∈ Icc (0:ℝ) 1)
    (htube : ∀ i v, b ≤ |v - y| → |v - y| ≤ d₁ → |F i v - v| ≤ m)
    (σ : ι → ℝ) (hσ : ∀ i, σ i ∈ Icc (-R) R) :
    ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤
        (((∑ k, ENNReal.ofReal (6 * Real.exp (-(z k)))) +
              ENNReal.ofReal (6 * Real.exp (-zr))) +
            ((∑ k, ENNReal.ofReal (6 * Real.exp (-(z k)))) +
              ENNReal.ofReal (6 * Real.exp (-zr)))) +
          ENNReal.ofReal (16 * (n : ℝ) * Jbar * (r * R) * b^2) ∧
      ∀ w ∉ bad, ∀ i,
        |LEANG2.sampleScore (LEANG2.observations w) (F i) x y r R (σ i) -
            LEANG2.sampleScore (LEANG2.observations w) id x y r R (σ i) -
            r * (n * ∫ o, exteriorRow y b d₁ (y - r * R) (2 * (r * R)) (fun _ => x) N (F i)
              (y - r * R) (y + r * σ i) o ∂observationLaw μ id)| ≤
          r * (((∑ k : Fin N, nearBound Jbar n (2 * (r * R)) b m (z k) k) +
              remBound Jbar n (2 * (r * R)) (1 - y - d₁) d₁ m zr) +
            ((∑ k : Fin N, nearBound Jbar n (2 * (r * R)) b m (z k) k) +
              remBound Jbar n (2 * (r * R)) (y - d₁) d₁ m zr)) := by
  have hρ : 0 < r * R := mul_pos hr hR
  have hb : 0 < b := by linarith
  have hρb : r * R ≤ b := by linarith
  have hxa' := abs_le.mp hxa
  have hcut : ∀ i, y - r * R ≤ y - r * R ∧ y - r * R ≤ y + r * σ i ∧
      y + r * σ i ≤ y - r * R + 2 * (r * R) := fun i => by
    have h1 : -(r * R) ≤ r * σ i := by
      have h := mul_le_mul_of_nonneg_left (hσ i).1 hr.le
      rw [mul_neg] at h
      exact h
    have h2 : r * σ i ≤ r * R := mul_le_mul_of_nonneg_left (hσ i).2 hr.le
    exact ⟨le_rfl, by linarith, by linarith⟩
  -- the centered exterior estimate at the constant level
  obtain ⟨bad₁, hm₁, hq₁, hg₁⟩ := exterior_dyadic μ hJ hμ hJbar hJle (a := a)
    (a₀ := y - r * R) (ℓ := 2 * (r * R)) (ξf := fun _ => x) hm ham hbd hy₀ hy₁
    (by linarith) (by linarith) (by linarith) measurable_const
    (fun _ _ => ⟨by linarith [hxa'.1], by linarith [hxa'.2]⟩)
    z hz hzr hn F hF hF01 htube (fun _ => y - r * R) (fun i => y + r * σ i) hcut
  -- close partners
  obtain ⟨bad₂, hm₂, hg₂, hq₂⟩ := LEANI2.cutoff_exception μ hJ hμ n (y := y) (a := r * R)
    (b := b) (M := Jbar) hρ.le hρb hJbar.le hsq
  -- no visit at the right end of the window
  have hS : MeasurableSet (({y + r * R} : Set ℝ) ×ˢ (univ : Set ℝ) ∪
      (univ : Set ℝ) ×ˢ ({y + r * R} : Set ℝ)) :=
    ((measurableSet_singleton _).prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod (measurableSet_singleton _))
  have hA₀ : observationLaw μ id (pair ⁻¹' (({y + r * R} : Set ℝ) ×ˢ (univ : Set ℝ) ∪
      (univ : Set ℝ) ×ˢ ({y + r * R} : Set ℝ)) ∩ rows univ univ) = 0 := by
    refine le_antisymm ?_ (zero_le _)
    refine (rectangle_domination μ hJ hμ MeasurableSet.univ MeasurableSet.univ
      (C := ENNReal.ofReal Jbar) (fun p _ htri => cap_of_bound (D := 1) hJbar.le
        (hJle p htri) (by linarith [htri.1.1, htri.2.1.2]) (by rw [mul_one])) hS).trans ?_
    refine (mul_le_mul_left' (measure_mono inter_subset_left) _).trans ?_
    rw [volume_cross_zero, mul_zero]
  obtain ⟨bad₃, hm₃, hg₃, hq₃⟩ := LEANH1.marked_avoidance μ n
    ((measurable_pair hS).inter (measurableSet_rows MeasurableSet.univ MeasurableSet.univ))
  rw [hA₀, mul_zero] at hq₃
  refine ⟨bad₁ ∪ bad₂ ∪ bad₃, (hm₁.union hm₂).union hm₃, ?_, ?_⟩
  · calc sampleLaw μ id n (bad₁ ∪ bad₂ ∪ bad₃)
        ≤ sampleLaw μ id n (bad₁ ∪ bad₂) + sampleLaw μ id n bad₃ := measure_union_le _ _
      _ ≤ (sampleLaw μ id n bad₁ + sampleLaw μ id n bad₂) + sampleLaw μ id n bad₃ :=
          add_le_add_right (measure_union_le _ _) _
      _ ≤ _ := by
          rw [← add_zero (_ + ENNReal.ofReal (16 * (n : ℝ) * Jbar * (r * R) * b^2))]
          exact add_le_add (add_le_add hq₁ hq₂) hq₃
  · intro w hw i
    have hw₁ : w ∉ bad₁ := fun h => hw (Or.inl (Or.inl h))
    have hw₂ : w ∉ bad₂ := fun h => hw (Or.inl (Or.inr h))
    have hw₃ : w ∉ bad₃ := fun h => hw (Or.inr h)
    have hsep : ∀ j, (w j).2 = 1 →
        ((pair (w j)).1 ∈ Ioo (y - r * R) (y + r * R) →
          (pair (w j)).2 ∉ Ioo (y - b) (y + b)) ∧
        ((pair (w j)).2 ∈ Ioo (y - r * R) (y + r * R) →
          (pair (w j)).1 ∉ Ioo (y - b) (y + b)) :=
      fun j hj => hg₂ w hw₂ _ _ (middle_mem_observations w j hj)
    have hend : ∀ j, (w j).2 = 1 →
        (pair (w j)).1 ≠ y + r * R ∧ (pair (w j)).2 ≠ y + r * R := by
      intro j hj
      have hnot := hg₃ w hw₃ j
      constructor
      · intro he
        exact hnot ⟨Or.inl ⟨he, mem_univ _⟩, ⟨hj, ⟨mem_univ _, mem_univ _⟩⟩⟩
      · intro he
        exact hnot ⟨Or.inr ⟨mem_univ _, he⟩, ⟨hj, ⟨mem_univ _, mem_univ _⟩⟩⟩
    have hraw := raw_eq_exterior_sum w (F i) (x := x) (s := σ i) hb hbd hy₀ hy₁ hρb hN
      hsep hend
    have hcc := hg₁ w hw₁ i
    have hE : LEANG2.sampleScore (LEANG2.observations w) (F i) x y r R (σ i) -
        LEANG2.sampleScore (LEANG2.observations w) id x y r R (σ i) -
        r * (n * ∫ o, exteriorRow y b d₁ (y - r * R) (2 * (r * R)) (fun _ => x) N (F i)
          (y - r * R) (y + r * σ i) o ∂observationLaw μ id) =
        r * centeredCount (observationLaw μ id) (fun k => w k)
          (exteriorRow y b d₁ (y - r * R) (2 * (r * R)) (fun _ => x) N (F i)
            (y - r * R) (y + r * σ i)) := by
      rw [hraw]
      simp only [centeredCount]
      ring
    rw [hE, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hcc hr.le

#print axioms exteriorRow_eq
#print axioms raw_eq_exterior_sum
#print axioms raw_transfer

end
end GW.FG_GWC2
