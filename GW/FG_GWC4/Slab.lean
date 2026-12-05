import GW.FG_GWC4.Rows
import GW.LEANM1.Slab

/-!
# The signed slab bound from the centered estimate

This file assembles Theorem A of RESULT.md on the actual sample law and in the
coordinates of the Lean interface, and reduces `GW.LEANINT8.SlabBudget` to the
inputs that are *not* part of the centered estimate:

* `side_bound` — one orientation, three partner zones, deterministic on the
  count event: inner dyadic bands uncentered (`Inner.lean`), dyadic bands up
  to a fixed distance centered (`Bands.centered_dyadic`), remote band centered
  through the mean `L¹` error (`Bands.centered_remote`);
* `zone_transfer` — Theorem A in Lean, deterministic: both orientations, any
  order-connected sub-slab of a parent, any monotone level (fixed window and
  growing prefixes);
* `zone_transfer_exception` — the same under the compact sampling law, as one
  data-only event with an explicit probability budget;
* `slab_transfer` — deterministic: on the count event, the separation event
  and the two inner-count events, for every valid fit in the sup-ball, every
  level near the center and every cut, the raw fitted-minus-oracle score of
  the slab interface differs from `r n` times the exact fitted population
  value of the centered zones (`sidePop`) by an explicit bound;
* `slabBudget_of_centered` — `SlabBudget` follows once, for each scale, the
  parameters satisfy two explicit numerical inequalities (probability budget
  and error budget) and one event of probability `ε / 2` carries, for every
  maximizing fit: the sup-ball (input I1), the mean `L¹` error on the remote
  rows (a consequence of the Hellinger ball), and the smallness of the exact
  fitted population value (input I2, the signed population tilt).

No expectation of a supremum over fits and no net over fits is used: the fit
is quantified after the events.
-/

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace GW.FG_GWC4

open GW.LEANG1 GW.LEANMIX GW.LEANBRK GW.LEANH1
open GW.LEANEMP (centeredCount)

noncomputable section

/-! ### Bands -/

theorem bandAbove_subset (y b : ℝ) (k : ℕ) :
    bandAbove y b k ⊆ Icc (y + b * 2 ^ k) (y + 2 * (b * 2 ^ k)) := by
  intro v hv
  have h2 := hv.2
  rw [pow_succ] at h2
  exact ⟨hv.1, by linarith⟩

theorem bandBelow_subset (y b : ℝ) (k : ℕ) :
    bandBelow y b k ⊆ Icc (y - 2 * (b * 2 ^ k)) (y - b * 2 ^ k) := by
  intro v hv
  have h1 := hv.1
  rw [pow_succ] at h1
  exact ⟨by linarith, hv.2⟩

theorem bandAbove_dist {y b : ℝ} (hb : 0 ≤ b) {k K : ℕ} (hk : k < K) {v : ℝ}
    (hv : v ∈ bandAbove y b k) : |v - y| ≤ b * 2 ^ K := by
  have h1 : b * 2 ^ (k + 1) ≤ b * 2 ^ K :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk)) hb
  have h0 : 0 ≤ b * 2 ^ k := by positivity
  have hK0 : 0 ≤ b * 2 ^ K := by positivity
  exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩

theorem bandBelow_dist {y b : ℝ} (hb : 0 ≤ b) {k K : ℕ} (hk : k < K) {v : ℝ}
    (hv : v ∈ bandBelow y b k) : |v - y| ≤ b * 2 ^ K := by
  have h1 : b * 2 ^ (k + 1) ≤ b * 2 ^ K :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk)) hb
  have h0 : 0 ≤ b * 2 ^ k := by positivity
  have hK0 : 0 ≤ b * 2 ^ K := by positivity
  exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩

theorem bandAbove_shift (y b : ℝ) (K k : ℕ) :
    bandAbove y b (K + k) = bandAbove y (b * 2 ^ K) k := by
  unfold bandAbove
  rw [show b * 2 ^ (K + k) = b * 2 ^ K * 2 ^ k by ring,
    show b * 2 ^ (K + k + 1) = b * 2 ^ K * 2 ^ (k + 1) by ring]

theorem bandBelow_shift (y b : ℝ) (K k : ℕ) :
    bandBelow y b (K + k) = bandBelow y (b * 2 ^ K) k := by
  unfold bandBelow
  rw [show b * 2 ^ (K + k) = b * 2 ^ K * 2 ^ k by ring,
    show b * 2 ^ (K + k + 1) = b * 2 ^ K * 2 ^ (k + 1) by ring]

/-- Partners above the center: `K₁` inner bands, `K₂` bands from the radius
`b 2^K₁` on, and the remote band. -/
theorem cellScore_zones_above (upper : Bool) (S : Set ℝ) (F w : ℝ → ℝ) {y b : ℝ}
    (hb : 0 ≤ b) (K₁ K₂ : ℕ) (hK : y + b * 2 ^ (K₁ + K₂) ≤ 1) (o : Observation) :
    cellScore upper S (Ico (y + b) 1) F w o =
      (∑ k ∈ Finset.range K₁, cellScore upper S (bandAbove y b k) F w o +
          ∑ k ∈ Finset.range K₂, cellScore upper S (bandAbove y (b * 2 ^ K₁) k) F w o) +
        cellScore upper S (Ico (y + b * 2 ^ (K₁ + K₂)) 1) F w o := by
  rw [cellScore_dyadic_above upper S F w hb (K₁ + K₂) hK o, Finset.sum_range_add]
  simp only [bandAbove_shift]

/-- Partners below the center. -/
theorem cellScore_zones_below (upper : Bool) (S : Set ℝ) (F w : ℝ → ℝ) {y b : ℝ}
    (hb : 0 ≤ b) (K₁ K₂ : ℕ) (hK : 0 ≤ y - b * 2 ^ (K₁ + K₂)) (o : Observation) :
    cellScore upper S (Ioc 0 (y - b)) F w o =
      (∑ k ∈ Finset.range K₁, cellScore upper S (bandBelow y b k) F w o +
          ∑ k ∈ Finset.range K₂, cellScore upper S (bandBelow y (b * 2 ^ K₁) k) F w o) +
        cellScore upper S (Ioc 0 (y - b * 2 ^ (K₁ + K₂))) F w o := by
  rw [cellScore_dyadic_below upper S F w hb (K₁ + K₂) hK o, Finset.sum_range_add]
  simp only [bandBelow_shift]

/-- Mass of a dyadic cell: local visits within `ρ` of the center, partners in
`[X, 2X]` on one side, `8 ρ ≤ X`. -/
theorem dyadic_cell_mass (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M) (upper : Bool)
    {S V : Set ℝ} {y ρ X : ℝ} (hρ : 0 ≤ ρ) (hX : 8 * ρ ≤ X)
    (hS : S ⊆ Icc (y - ρ) (y + ρ))
    (hV : V ⊆ Icc (y + X) (y + 2 * X) ∨ V ⊆ Icc (y - 2 * X) (y - X)) :
    (observationLaw μ id).real (eligible upper S V) ≤ 17 / 4 * M * ρ * X ^ 2 := by
  have hX0 : 0 ≤ X := by linarith
  rcases hV with hV | hV
  · have h := eligible_mass_le μ hj hμ hM₀ hM upper (s₀ := y - ρ) (s₁ := y + ρ)
      (v₀ := y + X) (v₁ := y + 2 * X) (D := 17 / 8 * X) (by linarith) (by linarith)
      (by linarith) hS hV
      (fun t ht v hv => abs_le.mpr ⟨by linarith [ht.2, hv.1], by linarith [ht.1, hv.2]⟩)
    calc _ ≤ M * (17 / 8 * X) * ((y + ρ - (y - ρ)) * (y + 2 * X - (y + X))) := h
      _ = 17 / 4 * M * ρ * X ^ 2 := by ring
  · have h := eligible_mass_le μ hj hμ hM₀ hM upper (s₀ := y - ρ) (s₁ := y + ρ)
      (v₀ := y - 2 * X) (v₁ := y - X) (D := 17 / 8 * X) (by linarith) (by linarith)
      (by linarith) hS hV
      (fun t ht v hv => abs_le.mpr ⟨by linarith [ht.2, hv.1], by linarith [ht.1, hv.2]⟩)
    calc _ ≤ M * (17 / 8 * X) * ((y + ρ - (y - ρ)) * (y - X - (y - 2 * X))) := h
      _ = 17 / 4 * M * ρ * X ^ 2 := by ring

/-- The mean `L¹` error on the rows of a cell is monotone in the slab. -/
theorem setIntegral_err_mono (P : Measure Observation) [IsFiniteMeasure P] (upper : Bool)
    {S W V : Set ℝ} (hSW : S ⊆ W) {F : ℝ → ℝ} (hF : ValidCDF F) :
    ∫ o in eligible upper S V, |F (visits upper o).2 - (visits upper o).2| ∂P ≤
      ∫ o in eligible upper W V, |F (visits upper o).2 - (visits upper o).2| ∂P := by
  have hunit : ∀ o : Observation, (visits upper o).2 ∈ Ioo (0 : ℝ) 1 := by
    intro o
    cases upper
    · rw [visits_false]
      exact (visitPair_mem_Ioo o.1).2
    · rw [visits_true]
      exact (visitPair_mem_Ioo o.1).1
  have hbound : ∀ o : Observation, |F (visits upper o).2 - (visits upper o).2| ≤ 1 := by
    intro o
    have h1 := hF.2 _ (hunit o)
    have h2 := hunit o
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hv : Measurable fun o : Observation => (visits upper o).2 :=
    measurable_snd.comp (measurable_visits upper)
  have hmeas : Measurable fun o : Observation =>
      |F (visits upper o).2 - (visits upper o).2| :=
    continuous_abs.measurable.comp ((hF.1.measurable.comp hv).sub hv)
  have hint : Integrable (fun o : Observation =>
      |F (visits upper o).2 - (visits upper o).2|) P := by
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun o => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact hbound o
  exact setIntegral_mono_set hint.integrableOn
    (Filter.Eventually.of_forall fun o => abs_nonneg _)
    (HasSubset.Subset.eventuallyLE fun o ho => ⟨ho.1, hSW ho.2.1, ho.2.2⟩)

/-! ### One orientation -/

/-- **One orientation, three zones.**  For every monotone level `w` within `a`
of the center (constant for the fixed window, `w t = (x + t) / 2` for the
growing prefixes) and every order-connected sub-slab `S` of the parent `I`.
On the count event: the inner bands
`V₁` (radius `b`), uncentered, cost `(64/49) m t` when the fit-free count of
the parent is at most `t`; the bands `V₂` (radius `d ≥ b`), centered, cost
`11 √(U m n c / d) + 18 U / d`; the remote band `V₃`, centered, costs
`g⁻² (2 √(U n ℓ) + 5 U)` when the mean `L¹` error on its rows is at most
`ℓ`. -/
theorem side_bound (P : Measure Observation) [IsFiniteMeasure P] {n : ℕ} (row : Sample n)
    {U : ℝ} (hU : 0 ≤ U) (hcount : EligibleCounts P row U) (upper : Bool)
    {S I : Set ℝ} (hS : S.OrdConnected) (hSI : S ⊆ I)
    (V₁ V₂ : ℕ → Set ℝ) (V₃ : Set ℝ) (hV₂ : ∀ k, (V₂ k).OrdConnected)
    (hV₃ : V₃.OrdConnected) {F : ℝ → ℝ} (hF : Monotone F) {w : ℝ → ℝ} (hw : Monotone w)
    {y a m b d c g lo hi t ℓ : ℝ} (K₁ K₂ : ℕ)
    (hm : 0 ≤ m) (hb : 0 < b) (hbd : b ≤ d) (hbuf : 8 * (a + m) ≤ b) (hc : 0 ≤ c)
    (hlevel : ∀ t', |w t' - y| ≤ a)
    (hside₁ : (∀ k, V₁ k ⊆ Icc (y + b * 2 ^ k) (y + 2 * (b * 2 ^ k))) ∨
      (∀ k, V₁ k ⊆ Icc (y - 2 * (b * 2 ^ k)) (y - b * 2 ^ k)))
    (hside₂ : (∀ k, V₂ k ⊆ Icc (y + d * 2 ^ k) (y + 2 * (d * 2 ^ k))) ∨
      (∀ k, V₂ k ⊆ Icc (y - 2 * (d * 2 ^ k)) (y - d * 2 ^ k)))
    (herr₁ : ∀ k < K₁, ∀ v ∈ V₁ k, |F v - v| ≤ m)
    (herr₂ : ∀ k < K₂, ∀ v ∈ V₂ k, |F v - v| ≤ m)
    (hmass : ∀ k < K₂, P.real (eligible upper S (V₂ k)) ≤ c * (d * 2 ^ k) ^ 2)
    (hg : 0 < g) (hlohi : lo ≤ hi) (hlen : hi - lo ≤ 1)
    (hgap : ∀ t', ∀ u ∈ Icc lo hi, g ≤ |w t' - u|)
    (hband : ∀ v ∈ V₃, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi)
    (ht : innerCount upper I V₁ b K₁ row ≤ t)
    (hℓ : ∫ o in eligible upper S V₃, |F (visits upper o).2 - (visits upper o).2| ∂P ≤ ℓ) :
    |∑ k ∈ Finset.range K₁, ∑ i, cellScore upper S (V₁ k) F w (row i) +
        ∑ k ∈ Finset.range K₂, centeredCount P row (cellScore upper S (V₂ k) F w) +
        centeredCount P row (cellScore upper S V₃ F w)| ≤
      64 / 49 * m * t + (11 * Real.sqrt (U * m * n * c / d) + 18 * U / d) +
        (g ^ 2)⁻¹ * (2 * Real.sqrt (U * (n * ℓ)) + 5 * U) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : 0 < d := hb.trans_le hbd
  have h1 : |∑ k ∈ Finset.range K₁, ∑ i, cellScore upper S (V₁ k) F w (row i)| ≤
      64 / 49 * m * t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (inner_abs_le row upper hSI V₁ K₁ hm hb hbuf hlevel hside₁ herr₁).trans ?_
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have h2 : |∑ k ∈ Finset.range K₂,
      centeredCount P row (cellScore upper S (V₂ k) F w)| ≤
      11 * Real.sqrt (U * m * n * c / d) + 18 * U / d :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (centered_dyadic P row hU hcount upper hS V₂ hV₂ hF hw K₂ hm hd (hbuf.trans hbd) hc
        hlevel hside₂ herr₂ hmass)
  have h3 : |centeredCount P row (cellScore upper S V₃ F w)| ≤
      (g ^ 2)⁻¹ * (2 * Real.sqrt (U * (n * ℓ)) + 5 * U) := by
    have h := centered_remote P row hU hcount upper hS hV₃ hF hw hg hlohi hlen hgap hband
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hs := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓ hn0) hU)
    linarith
  exact (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add h1 h2)) h3)

/-- Two orientations: bookkeeping and the triangle inequality. -/
theorem two_sides (P : Measure Observation) {n : ℕ} (row : Sample n) (K₁ K₂ : ℕ)
    (f₁ f₂ g₁ g₂ : ℕ → Observation → ℝ) (f₃ g₃ T : Observation → ℝ)
    (hT : ∀ i, T (row i) =
      ((∑ k ∈ Finset.range K₁, f₁ k (row i) + ∑ k ∈ Finset.range K₂, f₂ k (row i)) +
          f₃ (row i)) +
        ((∑ k ∈ Finset.range K₁, g₁ k (row i) + ∑ k ∈ Finset.range K₂, g₂ k (row i)) +
          g₃ (row i)))
    {Bf Bg : ℝ}
    (hf : |∑ k ∈ Finset.range K₁, ∑ i, f₁ k (row i) +
        ∑ k ∈ Finset.range K₂, centeredCount P row (f₂ k) + centeredCount P row f₃| ≤ Bf)
    (hg : |∑ k ∈ Finset.range K₁, ∑ i, g₁ k (row i) +
        ∑ k ∈ Finset.range K₂, centeredCount P row (g₂ k) + centeredCount P row g₃| ≤ Bg) :
    |∑ i, T (row i) - n * ((∑ k ∈ Finset.range K₂, ∫ o, f₂ k o ∂P + ∫ o, f₃ o ∂P) +
        (∑ k ∈ Finset.range K₂, ∫ o, g₂ k o ∂P + ∫ o, g₃ o ∂P))| ≤ Bf + Bg := by
  have e : ∑ i, T (row i) - n * ((∑ k ∈ Finset.range K₂, ∫ o, f₂ k o ∂P + ∫ o, f₃ o ∂P) +
        (∑ k ∈ Finset.range K₂, ∫ o, g₂ k o ∂P + ∫ o, g₃ o ∂P)) =
      (∑ k ∈ Finset.range K₁, ∑ i, f₁ k (row i) +
        ∑ k ∈ Finset.range K₂, centeredCount P row (f₂ k) + centeredCount P row f₃) +
      (∑ k ∈ Finset.range K₁, ∑ i, g₁ k (row i) +
        ∑ k ∈ Finset.range K₂, centeredCount P row (g₂ k) + centeredCount P row g₃) := by
    rw [Finset.sum_congr rfl fun i _ => hT i, Finset.sum_add_distrib,
      ← sum_rows_split P row K₁ K₂ f₁ f₂ f₃, ← sum_rows_split P row K₁ K₂ g₁ g₂ g₃]
    ring
  rw [e]
  exact (abs_add _ _).trans (add_le_add hf hg)

/-! ### The retained score of a slab -/

/-- The exact fitted population value of the centered zones of one
orientation: the mean score of the `K` dyadic bands `V k` and of the remote
band, at the level `w`. -/
def sidePop (P : Measure Observation) (upper : Bool) (S : Set ℝ) (V : ℕ → Set ℝ)
    (Vrem : Set ℝ) (K : ℕ) (F w : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, ∫ o, cellScore upper S (V k) F w o ∂P +
    ∫ o, cellScore upper S Vrem F w o ∂P

/-- **Theorem A on the sample law, deterministic.**  Scales: local visits
within `ρ` of the center `y`, separation radius `b`, `K₁` inner bands up to
`d_in = b 2^K₁`, `K₂` centered bands up to `d₁ = b 2^(K₁+K₂)`, sup-ball radius
`m` on `|v - y| ≤ d₁`, levels within `a` of the center, buffers `8 ρ ≤ b` and
`8 (a + m) ≤ b`.  On the count event and the two inner-count events of the
parent `I`: for every valid fit in the sup-ball, every monotone level `w` and
every order-connected sub-slab `S ⊆ I`, the signed sum of the exact score
difference over the retained pairs (local visit in `S`, partner at distance at
least `b` on the side of its orientation) differs from `n` times the exact
fitted population value of the centered zones by the displayed bound.  This
covers the fixed window (constant level) and the growing prefixes (level
`w t = (x + t) / 2`, `S` a prefix of `I`). -/
theorem zone_transfer (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {n : ℕ} (row : Sample n) {U : ℝ} (hU : 0 ≤ U)
    (hcount : EligibleCounts (observationLaw μ id) row U)
    {y ρ b a m t ℓ : ℝ} (K₁ K₂ : ℕ) (hρ : 0 ≤ ρ) (hb : 0 < b) (hm : 0 ≤ m)
    (hwin : 8 * ρ ≤ b) (hbuf : 8 * (a + m) ≤ b)
    (hhi : y + b * 2 ^ (K₁ + K₂) ≤ 1) (hlo : 0 ≤ y - b * 2 ^ (K₁ + K₂))
    {S I : Set ℝ} (hS : S.OrdConnected) (hSI : S ⊆ I) (hI : I ⊆ Icc (y - ρ) (y + ρ))
    (hin_f : innerCount false I (bandAbove y b) b K₁ row ≤ t)
    (hin_t : innerCount true I (bandBelow y b) b K₁ row ≤ t)
    {F : ℝ → ℝ} (hF : ValidCDF F)
    (hball : ∀ v, |v - y| ≤ b * 2 ^ (K₁ + K₂) → |F v - v| ≤ m)
    {w : ℝ → ℝ} (hw : Monotone w) (hlevel : ∀ t', |w t' - y| ≤ a)
    (hℓf : ∫ o in eligible false I (Ico (y + b * 2 ^ (K₁ + K₂)) 1),
      |F (visits false o).2 - (visits false o).2| ∂observationLaw μ id ≤ ℓ)
    (hℓt : ∫ o in eligible true I (Ioc 0 (y - b * 2 ^ (K₁ + K₂))),
      |F (visits true o).2 - (visits true o).2| ∂observationLaw μ id ≤ ℓ) :
    |∑ i, (cellScore false S (Ico (y + b) 1) F w (row i) +
          cellScore true S (Ioc 0 (y - b)) F w (row i)) -
        n * (sidePop (observationLaw μ id) false S (bandAbove y (b * 2 ^ K₁))
              (Ico (y + b * 2 ^ (K₁ + K₂)) 1) K₂ F w +
            sidePop (observationLaw μ id) true S (bandBelow y (b * 2 ^ K₁))
              (Ioc 0 (y - b * 2 ^ (K₁ + K₂))) K₂ F w)| ≤
      2 * (64 / 49 * m * t) +
        2 * (11 * Real.sqrt (U * m * n * (17 / 4 * M * ρ) / (b * 2 ^ K₁)) +
          18 * U / (b * 2 ^ K₁)) +
        2 * (((7 * (b * 2 ^ (K₁ + K₂)) / 8) ^ 2)⁻¹ *
          (2 * Real.sqrt (U * (n * ℓ)) + 5 * U)) := by
  letI := observationLaw_probability μ validCDF_id
  have ha : 0 ≤ a := (abs_nonneg _).trans (hlevel 0)
  have hd0 : 0 < b * 2 ^ K₁ := by positivity
  have hbd : b ≤ b * 2 ^ K₁ := le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num))
  have hD0 : 0 < b * 2 ^ (K₁ + K₂) := by positivity
  have hbD : b ≤ b * 2 ^ (K₁ + K₂) :=
    le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num))
  have hDeq : b * 2 ^ K₁ * 2 ^ K₂ = b * 2 ^ (K₁ + K₂) := by ring
  have hKle : b * 2 ^ K₁ ≤ b * 2 ^ (K₁ + K₂) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right K₁ K₂)) hb.le
  have hc : 0 ≤ 17 / 4 * M * ρ := by positivity
  have hSρ : S ⊆ Icc (y - ρ) (y + ρ) := hSI.trans hI
  have hg : 0 < 7 * (b * 2 ^ (K₁ + K₂)) / 8 := by positivity
  have hXk : ∀ k : ℕ, 8 * ρ ≤ b * 2 ^ K₁ * 2 ^ k := fun k =>
    (hwin.trans hbd).trans (le_mul_of_one_le_right hd0.le (one_le_pow₀ (by norm_num)))
  -- partners above the center: the local visit is the first one
  have hf := side_bound (observationLaw μ id) row hU hcount false hS hSI (bandAbove y b)
    (bandAbove y (b * 2 ^ K₁)) (Ico (y + b * 2 ^ (K₁ + K₂)) 1) (fun _ => ordConnected_Ico)
    ordConnected_Ico hF.1 hw (t := t) (ℓ := ℓ) (c := 17 / 4 * M * ρ)
    (lo := y + b * 2 ^ (K₁ + K₂) - m) (hi := 1) K₁ K₂ hm hb hbd hbuf hc hlevel
    (Or.inl (bandAbove_subset y b)) (Or.inl (bandAbove_subset y (b * 2 ^ K₁)))
    (fun k hk v hv => hball v ((bandAbove_dist hb.le hk hv).trans hKle))
    (fun k hk v hv => hball v (by
      have h := bandAbove_dist hd0.le hk hv
      rwa [hDeq] at h))
    (fun k _ => dyadic_cell_mass μ hj hμ hM₀ hM false hρ (hXk k) hSρ
      (Or.inl (bandAbove_subset y (b * 2 ^ K₁) k)))
    hg (by linarith) (by linarith)
    (fun t' u hu => by
      rw [abs_sub_comm]
      exact le_trans (by linarith [hu.1, (abs_le.mp (hlevel t')).2]) (le_abs_self _))
    (fun v hv => remote_hull_above hF
      (hball _ (by rw [add_sub_cancel_left, abs_of_nonneg hD0.le])) hv (by linarith [hv.1]))
    hin_f ((setIntegral_err_mono (observationLaw μ id) false hSI hF).trans hℓf)
  -- partners below the center: the local visit is the second one
  have ht' := side_bound (observationLaw μ id) row hU hcount true hS hSI (bandBelow y b)
    (bandBelow y (b * 2 ^ K₁)) (Ioc 0 (y - b * 2 ^ (K₁ + K₂))) (fun _ => ordConnected_Ioc)
    ordConnected_Ioc hF.1 hw (t := t) (ℓ := ℓ) (c := 17 / 4 * M * ρ)
    (lo := 0) (hi := y - b * 2 ^ (K₁ + K₂) + m) K₁ K₂ hm hb hbd hbuf hc hlevel
    (Or.inr (bandBelow_subset y b)) (Or.inr (bandBelow_subset y (b * 2 ^ K₁)))
    (fun k hk v hv => hball v ((bandBelow_dist hb.le hk hv).trans hKle))
    (fun k hk v hv => hball v (by
      have h := bandBelow_dist hd0.le hk hv
      rwa [hDeq] at h))
    (fun k _ => dyadic_cell_mass μ hj hμ hM₀ hM true hρ (hXk k) hSρ
      (Or.inr (bandBelow_subset y (b * 2 ^ K₁) k)))
    hg (by linarith) (by linarith)
    (fun t' u hu =>
      le_trans (by linarith [hu.2, (abs_le.mp (hlevel t')).1]) (le_abs_self _))
    (fun v hv => remote_hull_below hF
      (hball _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hD0.le])) hv
      (by linarith [hv.2]))
    hin_t ((setIntegral_err_mono (observationLaw μ id) true hSI hF).trans hℓt)
  -- the retained score, cut into zones
  have hT : ∀ i, cellScore false S (Ico (y + b) 1) F w (row i) +
        cellScore true S (Ioc 0 (y - b)) F w (row i) =
      ((∑ k ∈ Finset.range K₁, cellScore false S (bandAbove y b k) F w (row i) +
          ∑ k ∈ Finset.range K₂, cellScore false S (bandAbove y (b * 2 ^ K₁) k) F w (row i)) +
        cellScore false S (Ico (y + b * 2 ^ (K₁ + K₂)) 1) F w (row i)) +
      ((∑ k ∈ Finset.range K₁, cellScore true S (bandBelow y b k) F w (row i) +
          ∑ k ∈ Finset.range K₂, cellScore true S (bandBelow y (b * 2 ^ K₁) k) F w (row i)) +
        cellScore true S (Ioc 0 (y - b * 2 ^ (K₁ + K₂))) F w (row i)) := by
    intro i
    rw [cellScore_zones_above false S F w hb.le K₁ K₂ hhi (row i),
      cellScore_zones_below true S F w hb.le K₁ K₂ hlo (row i)]
  exact le_trans (two_sides (observationLaw μ id) row K₁ K₂
    (fun k => cellScore false S (bandAbove y b k) F w)
    (fun k => cellScore false S (bandAbove y (b * 2 ^ K₁) k) F w)
    (fun k => cellScore true S (bandBelow y b k) F w)
    (fun k => cellScore true S (bandBelow y (b * 2 ^ K₁) k) F w)
    (cellScore false S (Ico (y + b * 2 ^ (K₁ + K₂)) 1) F w)
    (cellScore true S (Ioc 0 (y - b * 2 ^ (K₁ + K₂))) F w)
    (fun o => cellScore false S (Ico (y + b) 1) F w o + cellScore true S (Ioc 0 (y - b)) F w o)
    hT hf ht') (le_of_eq (by ring))

/-- **Theorem A under the compact sampling law.**  Outside an event of
probability at most `12 / (n+1)^4 + 2 n c K₁ / t`, `c = (17/4) M ρ`,
simultaneously for every valid fit in the sup-ball whose mean `L¹` error on the
remote rows of the parent is at most `ℓ`, every monotone level within `a` of
the center and every order-connected sub-slab `S` of the parent `I`, the signed
retained score difference is within the displayed bound of `n` times its exact
fitted population value on the centered zones.  The event depends on the data
only: the fit, the level and the sub-slab are quantified after it. -/
theorem zone_transfer_exception (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {n : ℕ} (hn : 0 < n) (hlarge : 8 * M ≤ (n : ℝ) ^ 3)
    {y ρ b a m t ℓ : ℝ} (K₁ K₂ : ℕ) (hρ : 0 ≤ ρ) (hb : 0 < b) (hm : 0 ≤ m) (ht : 0 < t)
    (hwin : 8 * ρ ≤ b) (hbuf : 8 * (a + m) ≤ b)
    (hhi : y + b * 2 ^ (K₁ + K₂) ≤ 1) (hlo : 0 ≤ y - b * 2 ^ (K₁ + K₂))
    {I : Set ℝ} (hIm : MeasurableSet I) (hI : I ⊆ Icc (y - ρ) (y + ρ)) :
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal (12 / ((n : ℝ) + 1) ^ 4 + 2 * (n * (17 / 4 * M * ρ) * K₁ / t)))
      (fun row => ∀ F : ℝ → ℝ, ValidCDF F →
        (∀ v, |v - y| ≤ b * 2 ^ (K₁ + K₂) → |F v - v| ≤ m) →
        (∫ o in eligible false I (Ico (y + b * 2 ^ (K₁ + K₂)) 1),
          |F (visits false o).2 - (visits false o).2| ∂observationLaw μ id ≤ ℓ) →
        (∫ o in eligible true I (Ioc 0 (y - b * 2 ^ (K₁ + K₂))),
          |F (visits true o).2 - (visits true o).2| ∂observationLaw μ id ≤ ℓ) →
        ∀ w : ℝ → ℝ, Monotone w → (∀ t', |w t' - y| ≤ a) →
        ∀ S : Set ℝ, S.OrdConnected → S ⊆ I →
          |∑ i, (cellScore false S (Ico (y + b) 1) F w (row i) +
                cellScore true S (Ioc 0 (y - b)) F w (row i)) -
              n * (sidePop (observationLaw μ id) false S (bandAbove y (b * 2 ^ K₁))
                    (Ico (y + b * 2 ^ (K₁ + K₂)) 1) K₂ F w +
                  sidePop (observationLaw μ id) true S (bandBelow y (b * 2 ^ K₁))
                    (Ioc 0 (y - b * 2 ^ (K₁ + K₂))) K₂ F w)| ≤
            2 * (64 / 49 * m * t) +
              2 * (11 * Real.sqrt (20 * Real.log ((n : ℝ) + 1) * m * n * (17 / 4 * M * ρ) /
                  (b * 2 ^ K₁)) + 18 * (20 * Real.log ((n : ℝ) + 1)) / (b * 2 ^ K₁)) +
              2 * (((7 * (b * 2 ^ (K₁ + K₂)) / 8) ^ 2)⁻¹ *
                (2 * Real.sqrt (20 * Real.log ((n : ℝ) + 1) * (n * ℓ)) +
                  5 * (20 * Real.log ((n : ℝ) + 1))))) := by
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hU : 0 ≤ 20 * Real.log ((n : ℝ) + 1) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hXk : ∀ k : ℕ, 8 * ρ ≤ b * 2 ^ k := fun k =>
    hwin.trans (le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num)))
  have E1 := eligibleCounts_exception μ hj hμ hM₀ hM hn hlarge
  have E3f := innerCount_exception μ n false (I := I) hIm
    (bandAbove y b) (fun _ => measurableSet_Ico) (c := 17 / 4 * M * ρ)
    hb ht K₁ (fun k _ => dyadic_cell_mass μ hj hμ hM₀ hM false hρ (hXk k) hI
      (Or.inl (bandAbove_subset y b k)))
  have E3t := innerCount_exception μ n true (I := I) hIm
    (bandBelow y b) (fun _ => measurableSet_Ioc) (c := 17 / 4 * M * ρ)
    hb ht K₁ (fun k _ => dyadic_cell_mass μ hj hμ hM₀ hM true hρ (hXk k) hI
      (Or.inr (bandBelow_subset y b k)))
  have hA : (0 : ℝ) ≤ 12 / ((n : ℝ) + 1) ^ 4 := by positivity
  have hC : 0 ≤ n * (17 / 4 * M * ρ) * K₁ / t := by positivity
  refine (E1.union (E3f.union E3t)).mono ?_ ?_
  · rw [← ENNReal.ofReal_add hC hC, ← ENNReal.ofReal_add hA (add_nonneg hC hC)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro row hrow F hF hball hℓf hℓt w hw hlevel S hS hSI
    obtain ⟨hcount, hinf, hint⟩ := hrow
    exact zone_transfer μ hj hμ hM₀ hM row hU hcount K₁ K₂ hρ hb hm hwin hbuf hhi hlo
      hS hSI hI hinf.le hint.le hF hball hw hlevel hℓf hℓt

/-! ### The slab interface -/

/-- The slab of the cut `s` inside the window of half-width `r R`. -/
def slabCut (y r R s : ℝ) : Set ℝ := Ioo (y - r * R) (y + r * R) ∩ Iic (y + r * s)

/-- **The slab transfer, deterministic.**  On the count event, the separation
event and the two inner-count events of the window: for every valid fit in the
sup-ball, every level within `a` of the center and every cut, the raw
fitted-minus-oracle score of the slab interface differs from `r n` times the
exact fitted population value of the centered zones by the displayed bound. -/
theorem slab_transfer (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {n : ℕ} (row : Sample n) {U : ℝ} (hU : 0 ≤ U)
    (hcount : EligibleCounts (observationLaw μ id) row U)
    {y r R b a m t ℓ : ℝ} (K₁ K₂ : ℕ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hb : 0 < b) (hm : 0 ≤ m)
    (hwin : 8 * (r * R) ≤ b) (hbuf : 8 * (a + m) ≤ b)
    (hhi : y + b * 2 ^ (K₁ + K₂) ≤ 1) (hlo : 0 ≤ y - b * 2 ^ (K₁ + K₂))
    (hsep : Separated (Ioo (y - r * R) (y + r * R)) (Ioo (y - b) (y + b)) row)
    (hin_f : innerCount false (Ioo (y - r * R) (y + r * R)) (bandAbove y b) b K₁ row ≤ t)
    (hin_t : innerCount true (Ioo (y - r * R) (y + r * R)) (bandBelow y b) b K₁ row ≤ t)
    {F : ℝ → ℝ} (hF : ValidCDF F)
    (hball : ∀ v, |v - y| ≤ b * 2 ^ (K₁ + K₂) → |F v - v| ≤ m)
    {x : ℝ} (hx : |x - y| ≤ a) (s : ℝ)
    (hℓf : ∫ o in eligible false (Ioo (y - r * R) (y + r * R))
        (Ico (y + b * 2 ^ (K₁ + K₂)) 1),
      |F (visits false o).2 - (visits false o).2| ∂observationLaw μ id ≤ ℓ)
    (hℓt : ∫ o in eligible true (Ioo (y - r * R) (y + r * R))
        (Ioc 0 (y - b * 2 ^ (K₁ + K₂))),
      |F (visits true o).2 - (visits true o).2| ∂observationLaw μ id ≤ ℓ) :
    |LEANG2.sampleScore (LEANG2.observations row) F x y r R s -
        LEANG2.sampleScore (LEANG2.observations row) id x y r R s -
        r * (n * (sidePop (observationLaw μ id) false (slabCut y r R s)
              (bandAbove y (b * 2 ^ K₁)) (Ico (y + b * 2 ^ (K₁ + K₂)) 1) K₂ F (fun _ => x) +
            sidePop (observationLaw μ id) true (slabCut y r R s)
              (bandBelow y (b * 2 ^ K₁)) (Ioc 0 (y - b * 2 ^ (K₁ + K₂))) K₂ F
              (fun _ => x)))| ≤
      r * (2 * (64 / 49 * m * t) +
        2 * (11 * Real.sqrt (U * m * n * (17 / 4 * M * (r * R)) / (b * 2 ^ K₁)) +
          18 * U / (b * 2 ^ K₁)) +
        2 * (((7 * (b * 2 ^ (K₁ + K₂)) / 8) ^ 2)⁻¹ *
          (2 * Real.sqrt (U * (n * ℓ)) + 5 * U))) := by
  have hρ0 : 0 ≤ r * R := mul_nonneg hr hR
  have hρb : r * R ≤ b := by linarith
  have hSW : slabCut y r R s ⊆ Ioo (y - r * R) (y + r * R) := inter_subset_left
  have hSc : (slabCut y r R s).OrdConnected := ordConnected_Ioo.inter ordConnected_Iic
  have hz := zone_transfer μ hj hμ hM₀ hM row hU hcount K₁ K₂ hρ0 hb hm hwin hbuf hhi hlo
    hSc hSW Ioo_subset_Icc_self hin_f hin_t hF hball (w := fun _ => x) monotone_const
    (fun _ => hx) hℓf hℓt
  -- the row identity, and the separation event
  have hraw : LEANG2.sampleScore (LEANG2.observations row) F x y r R s -
        LEANG2.sampleScore (LEANG2.observations row) id x y r R s =
      r * ∑ i, (cellScore false (slabCut y r R s) univ F (fun _ => x) (row i) +
        cellScore true (slabCut y r R s) (Ioo (y - r * R) (y + r * R))ᶜ F (fun _ => x)
          (row i)) := raw_score_cells row F x y r R s
  have hT : ∀ i, cellScore false (slabCut y r R s) univ F (fun _ => x) (row i) +
        cellScore true (slabCut y r R s) (Ioo (y - r * R) (y + r * R))ᶜ F (fun _ => x)
          (row i) =
      cellScore false (slabCut y r R s) (Ico (y + b) 1) F (fun _ => x) (row i) +
        cellScore true (slabCut y r R s) (Ioc 0 (y - b)) F (fun _ => x) (row i) := by
    intro i
    rw [cellScore_above_of_separated hρb hsep hSW F (fun _ => x) i,
      cellScore_below_of_separated hρb hsep hSW F (fun _ => x) i]
  rw [hraw, Finset.sum_congr rfl fun i _ => hT i, ← mul_sub, abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left hz hr

/-! ### `SlabBudget` -/

theorem abs_le_of_abs_sub_le {A B c τ δ : ℝ} (h1 : |A - B| ≤ c) (h2 : |B| ≤ τ)
    (h3 : c + τ ≤ δ) : |A| ≤ δ := by
  have h := abs_sub_abs_le_abs_sub A B
  linarith

/-- **`SlabBudget` from the centered estimate.**  For each scale one has to
supply the radii (`b`, `K₁`, `K₂`), the ball radius `m`, the level bound `a`,
the inner-count threshold `t`, the remote `L¹` bound `ℓ` and the population
bound `τ`, with the two displayed numerical inequalities, and one event of
probability `ε / 2` on which every maximizing fit lies in the sup-ball, has
remote mean `L¹` error at most `ℓ`, and has exact fitted population value at
most `τ` after scaling.  The rectangle event, the separation event and the two
inner-count events are produced here. -/
theorem slabBudget_of_centered (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M) {y : ℝ}
    (h : ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ (b a m t ℓ τ : ℝ) (K₁ K₂ : ℕ),
        0 < b ∧ 0 ≤ m ∧ 0 < t ∧ 0 < n ∧ 8 * M ≤ (n : ℝ) ^ 3 ∧
        8 * (LEANI2.radius n * R) ≤ b ∧ 8 * (a + m) ≤ b ∧
        |LEANINT.testLevel y z n - y| ≤ a ∧
        y + b * 2 ^ (K₁ + K₂) ≤ 1 ∧ 0 ≤ y - b * 2 ^ (K₁ + K₂) ∧
        12 / ((n : ℝ) + 1) ^ 4 + 16 * n * M * (LEANI2.radius n * R) * b ^ 2 +
            2 * (n * (17 / 4 * M * (LEANI2.radius n * R)) * K₁ / t) ≤ ε / 2 ∧
        LEANI2.radius n * (2 * (64 / 49 * m * t) +
            2 * (11 * Real.sqrt (20 * Real.log ((n : ℝ) + 1) * m * n *
                (17 / 4 * M * (LEANI2.radius n * R)) / (b * 2 ^ K₁)) +
              18 * (20 * Real.log ((n : ℝ) + 1)) / (b * 2 ^ K₁)) +
            2 * (((7 * (b * 2 ^ (K₁ + K₂)) / 8) ^ 2)⁻¹ *
              (2 * Real.sqrt (20 * Real.log ((n : ℝ) + 1) * (n * ℓ)) +
                5 * (20 * Real.log ((n : ℝ) + 1))))) + τ ≤ δ ∧
        LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (ε / 2)) (fun w => ∀ F ∈ fits w,
          (∀ v, |v - y| ≤ b * 2 ^ (K₁ + K₂) → |F v - v| ≤ m) ∧
          (∫ o in eligible false (Ioo (y - LEANI2.radius n * R) (y + LEANI2.radius n * R))
              (Ico (y + b * 2 ^ (K₁ + K₂)) 1),
            |F (visits false o).2 - (visits false o).2| ∂observationLaw μ id ≤ ℓ) ∧
          (∫ o in eligible true (Ioo (y - LEANI2.radius n * R) (y + LEANI2.radius n * R))
              (Ioc 0 (y - b * 2 ^ (K₁ + K₂))),
            |F (visits true o).2 - (visits true o).2| ∂observationLaw μ id ≤ ℓ) ∧
          ∀ s ∈ Icc (-(R : ℝ)) R,
            |LEANI2.radius n * (n * (sidePop (observationLaw μ id) false
                  (slabCut y (LEANI2.radius n) R s) (bandAbove y (b * 2 ^ K₁))
                  (Ico (y + b * 2 ^ (K₁ + K₂)) 1) K₂ F (fun _ => LEANINT.testLevel y z n) +
                sidePop (observationLaw μ id) true
                  (slabCut y (LEANI2.radius n) R s) (bandBelow y (b * 2 ^ K₁))
                  (Ioc 0 (y - b * 2 ^ (K₁ + K₂))) K₂ F
                  (fun _ => LEANINT.testLevel y z n)))| ≤ τ)) :
    LEANINT8.SlabBudget μ y := by
  apply LEANM1.slabBudget_of_prefix_transfer
  intro z ε hε
  filter_upwards [h z ε hε] with R hR
  intro δ hδ
  filter_upwards [hR δ hδ] with n hn
  obtain ⟨b, a, m, t, ℓ, τ, K₁, K₂, hb, hm, ht, hn0, hlarge, hwin, hbuf, hlev, hhi, hlo,
    hprob, hbound, hexc⟩ := hn
  have hr : 0 ≤ LEANI2.radius n := by
    unfold LEANI2.radius
    positivity
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hρ0 : 0 ≤ LEANI2.radius n * R := mul_nonneg hr hR0
  have hρb : LEANI2.radius n * R ≤ b := by linarith
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hU : 0 ≤ 20 * Real.log ((n : ℝ) + 1) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hXk : ∀ k : ℕ, 8 * (LEANI2.radius n * R) ≤ b * 2 ^ k := fun k =>
    hwin.trans (le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num)))
  have hWI : Ioo (y - LEANI2.radius n * R) (y + LEANI2.radius n * R) ⊆
      Icc (y - LEANI2.radius n * R) (y + LEANI2.radius n * R) := Ioo_subset_Icc_self
  have E1 := eligibleCounts_exception μ hj hμ hM₀ hM hn0 hlarge
  have E2 := separated_exception μ hj hμ hM₀ hM n (y := y) hρ0 hρb
  have E3f := innerCount_exception μ n false
    (I := Ioo (y - LEANI2.radius n * R) (y + LEANI2.radius n * R)) measurableSet_Ioo
    (bandAbove y b) (fun _ => measurableSet_Ico) (c := 17 / 4 * M * (LEANI2.radius n * R))
    hb ht K₁ (fun k _ => dyadic_cell_mass μ hj hμ hM₀ hM false hρ0 (hXk k) hWI
      (Or.inl (bandAbove_subset y b k)))
  have E3t := innerCount_exception μ n true
    (I := Ioo (y - LEANI2.radius n * R) (y + LEANI2.radius n * R)) measurableSet_Ioo
    (bandBelow y b) (fun _ => measurableSet_Ioc) (c := 17 / 4 * M * (LEANI2.radius n * R))
    hb ht K₁ (fun k _ => dyadic_cell_mass μ hj hμ hM₀ hM true hρ0 (hXk k) hWI
      (Or.inr (bandBelow_subset y b k)))
  have hA : (0 : ℝ) ≤ 12 / ((n : ℝ) + 1) ^ 4 := by positivity
  have hB : 0 ≤ 16 * n * M * (LEANI2.radius n * R) * b ^ 2 := by positivity
  have hC : 0 ≤ n * (17 / 4 * M * (LEANI2.radius n * R)) * K₁ / t := by positivity
  refine (((E1.union E2).union (E3f.union E3t)).union hexc).mono ?_ ?_
  · rw [← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_add hC hC,
      ← ENNReal.ofReal_add (add_nonneg hA hB) (add_nonneg hC hC),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hA hB) (add_nonneg hC hC)) (half_pos hε).le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro w hw
    obtain ⟨⟨⟨hcount, hsep⟩, hinf, hint⟩, hfit⟩ := hw
    dsimp only
    intro F hF s _
    obtain ⟨hball, hℓf, hℓt, hpop⟩ := hfit F hF
    have key := slab_transfer μ hj hμ hM₀ hM w hU hcount K₁ K₂ hr hR0 hb hm hwin hbuf hhi hlo
      hsep hinf.le hint.le hF.1 hball hlev s hℓf hℓt
    exact abs_le_of_abs_sub_le key (hpop s ‹_›) hbound

end

#print axioms side_bound
#print axioms zone_transfer
#print axioms zone_transfer_exception
#print axioms slab_transfer
#print axioms slabBudget_of_centered

end GW.FG_GWC4
