import GW.FG_GWC4.Sample

/-!
# Bands: the centered estimate at the scales of the theorem

`Sample.lean` gives the centered level-set estimate for one cell
`slab × partner band`.  This file turns it into the statements used by the
paper-level argument (RESULT.md, Theorem A (b), (c)):

* `EligibleCounts`, `eligibleCounts_exception` — the count event, by name;
* `eligible_mass_le` — the mass of a cell under the compact design
  (`density ≤ M`, middle-mark likelihood `≤` the distance of the two visits);
* `centered_band` — one band with a sup-ball `|F - id| ≤ m` on it and levels
  at distance `g` from its `m`-neighbourhood (Lemma 0 and Lemma 3 together);
* `centered_dyadic_band`, `centered_dyadic` — dyadic bands `[d 2^k, 2 d 2^k]`
  on either side of the center, summed: `11 √(U m n c / d) + 18 U / d`;
* `remote_hull_above`, `remote_hull_below`, `centered_remote` — the fixed
  remote region, where the fit is not close to the truth: the bound uses only
  the mean `L¹` error on the cell.

All statements are deterministic consequences of the count event and hold for
every monotone fit, every monotone level and every order-connected slab.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.FG_GWC4

open GW.LEANG1 GW.LEANMIX GW.LEANBRK GW.LEANH1
open GW.LEANEMP (centeredCount)

noncomputable section

/-! ### The count event -/

/-- The rectangle count property of a sample, in row coordinates: every cell
`local visit ∈ X`, `partner ∈ Y` with order-connected sides has a count within
`2 √(n p U) + 5 U` of its mean `n p`. -/
def EligibleCounts (P : Measure Observation) {n : ℕ} (row : Sample n) (U : ℝ) : Prop :=
  ∀ (upper : Bool) (X Y : Set ℝ), X.OrdConnected → Y.OrdConnected →
    |(∑ i, (eligible upper X Y).indicator (fun _ => (1 : ℝ)) (row i)) -
        n * P.real (eligible upper X Y)| ≤
      2 * Real.sqrt (n * P.real (eligible upper X Y) * U) + 5 * U

/-- The count property fails with probability at most `12 / (n+1)^4` under the
compact sampling law, with unit `20 log (n+1)`. -/
theorem eligibleCounts_exception (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {n : ℕ} (hn : 0 < n) (hlarge : 8 * M ≤ (n : ℝ) ^ 3) :
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (12 / ((n : ℝ) + 1) ^ 4))
      (fun row => EligibleCounts (observationLaw μ id) row (20 * Real.log ((n : ℝ) + 1))) := by
  have hrect : LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (12 / ((n : ℝ) + 1) ^ 4))
      (fun row => ∀ R : LEANEMP2.TaggedRectangle 3,
        |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (LEANJ4A.tagged (row i))) -
            n * ((observationLaw μ id).map LEANJ4A.tagged).real R.event| ≤
          2 * Real.sqrt (n * ((observationLaw μ id).map LEANJ4A.tagged).real R.event *
            (20 * Real.log ((n : ℝ) + 1))) + 5 * (20 * Real.log ((n : ℝ) + 1))) :=
    LEANJ4A.compact_rectangle_exception μ hj hμ hM₀ hM hn hlarge
  exact hrect.mono le_rfl fun row hrow up X Y hX hY =>
    eligible_count_of_rectangles (observationLaw μ id) row hrow up hX hY

/-- The exact signed fitted-minus-oracle score of the rows of a cell: local
visit in `S`, partner in `V`, level `w` evaluated at the local visit. -/
def cellScore (upper : Bool) (S V : Set ℝ) (F w : ℝ → ℝ) : Observation → ℝ :=
  (eligible upper S V).indicator fun o =>
    (w (visits upper o).1 - F (visits upper o).2)⁻¹ -
      (w (visits upper o).1 - (visits upper o).2)⁻¹

/-! ### Cell masses under the compact design -/

/-- The mass of a cell: density cap times the largest distance between the
two visits times the area of the bounding rectangle. -/
theorem eligible_mass_le (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    (upper : Bool) {S V : Set ℝ} {s₀ s₁ v₀ v₁ D : ℝ} (hs : s₀ ≤ s₁) (hv : v₀ ≤ v₁)
    (hD : 0 ≤ D) (hS : S ⊆ Icc s₀ s₁) (hV : V ⊆ Icc v₀ v₁)
    (hdist : ∀ t ∈ Icc s₀ s₁, ∀ v ∈ Icc v₀ v₁, |v - t| ≤ D) :
    (observationLaw μ id).real (eligible upper S V) ≤ M * D * ((s₁ - s₀) * (v₁ - v₀)) := by
  let A : Set (ℝ × ℝ) := if upper then Icc v₀ v₁ ×ˢ Icc s₀ s₁ else Icc s₀ s₁ ×ˢ Icc v₀ v₁
  have hA : MeasurableSet A := by
    dsimp only [A]
    split_ifs
    · exact measurableSet_Icc.prod measurableSet_Icc
    · exact measurableSet_Icc.prod measurableSet_Icc
  have hvol : volume A = ENNReal.ofReal ((s₁ - s₀) * (v₁ - v₀)) := by
    dsimp only [A]
    split_ifs
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hv), mul_comm]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hs)]
  have hgap : ∀ p ∈ A, p.2 - p.1 ≤ D := by
    intro p hp
    dsimp only [A] at hp
    split_ifs at hp
    · have h := hdist p.2 hp.2 p.1 hp.1
      rw [abs_sub_comm] at h
      exact (le_abs_self _).trans h
    · exact (le_abs_self _).trans (hdist p.1 hp.1 p.2 hp.2)
  have hsub : eligible upper S V ⊆ marked 1 A := by
    intro o ho
    refine ⟨ho.1, ?_⟩
    have hvis := ho.2
    dsimp only [A]
    cases upper
    · simp only [visits, orient, Bool.false_eq_true, if_false] at hvis ⊢
      exact ⟨hS hvis.1, hV hvis.2⟩
    · simp only [visits, orient, if_true] at hvis ⊢
      exact ⟨hV hvis.2, hS hvis.1⟩
  have hmass : observationLaw μ id (marked 1 A) ≤
      ENNReal.ofReal (M * D * ((s₁ - s₀) * (v₁ - v₀))) := by
    rw [compact_marked_probability μ hj hμ 1 hA]
    simp only [one_ne_zero, if_false, if_true]
    calc
      _ ≤ ∫⁻ _ in A ∩ orderedTriangle 0 1, ENNReal.ofReal M * ENNReal.ofReal D := by
        apply setLIntegral_mono measurable_const
        rintro p ⟨hp, hpT⟩
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hM p hpT))
          (ENNReal.ofReal_le_ofReal (hgap p hp))
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal D * volume A := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_mul_left' (measure_mono inter_subset_left) _
      _ = _ := by
        rw [hvol, ← ENNReal.ofReal_mul hM₀, ← ENNReal.ofReal_mul (mul_nonneg hM₀ hD)]
  have hle : observationLaw μ id (eligible upper S V) ≤
      ENNReal.ofReal (M * D * ((s₁ - s₀) * (v₁ - v₀))) := (measure_mono hsub).trans hmass
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hM₀ hD)
      (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hv))))

/-- The mean `L¹` error on a cell is at most the sup-ball radius times the
mass of the cell. -/
theorem setIntegral_err_le (P : Measure Observation) [IsFiniteMeasure P] (upper : Bool)
    {S V : Set ℝ} (hS : MeasurableSet S) (hV : MeasurableSet V) {F : ℝ → ℝ} {m : ℝ}
    (herr : ∀ v ∈ V, |F v - v| ≤ m) :
    ∫ o in eligible upper S V, |F (visits upper o).2 - (visits upper o).2| ∂P ≤
      m * P.real (eligible upper S V) := by
  have hE : MeasurableSet (eligible upper S V) := measurable_eligible upper hS hV
  have h := integral_mono_of_nonneg (μ := P.restrict (eligible upper S V))
    (f := fun o => |F (visits upper o).2 - (visits upper o).2|) (g := fun _ => m)
    (Filter.Eventually.of_forall fun o => abs_nonneg _) (integrable_const m)
    ((ae_restrict_mem hE).mono fun o ho => herr _ ho.2.2)
  have e : ∫ _ in eligible upper S V, m ∂P = m * P.real (eligible upper S V) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [e] at h
  exact h

/-! ### One band -/

/-- **One band.**  If the band `V` lies in `[v₀, v₁]`, the fit is within `m`
of the identity on `V`, and every level is at distance at least `g` from
`[v₀ - m, v₁ + m]`, then on the count event the centered signed sum over the
cell `S × V` is at most
`g⁻² (2 √(U (v₁ - v₀ + 2m) · m · n p) + 5 U (v₁ - v₀ + 2m))`, `p` the mass of
the cell. -/
theorem centered_band (P : Measure Observation) [IsFiniteMeasure P] {n : ℕ} (row : Sample n)
    {U : ℝ} (hU : 0 ≤ U) (hcount : EligibleCounts P row U)
    (upper : Bool) {S V : Set ℝ} (hS : S.OrdConnected) (hV : V.OrdConnected)
    {F w : ℝ → ℝ} (hF : Monotone F) (hw : Monotone w) {v₀ v₁ m g : ℝ} (hm : 0 ≤ m)
    (hg : 0 < g) (hv : v₀ ≤ v₁) (hVsub : V ⊆ Icc v₀ v₁) (herr : ∀ v ∈ V, |F v - v| ≤ m)
    (hlevel : ∀ t, w t ≤ v₀ - m - g ∨ v₁ + m + g ≤ w t) :
    |centeredCount P row (cellScore upper S V F w)| ≤
      (g ^ 2)⁻¹ * (2 * Real.sqrt (U * (v₁ - v₀ + 2 * m) *
          (m * (n * P.real (eligible upper S V)))) +
        5 * U * (v₁ - v₀ + 2 * m)) := by
  have hgap : ∀ t, ∀ u ∈ Icc (v₀ - m) (v₁ + m), g ≤ |w t - u| := by
    intro t u hu
    rcases hlevel t with h | h
    · rw [abs_sub_comm]
      exact (le_abs_self _).trans' (by linarith [hu.1])
    · exact (le_abs_self _).trans' (by linarith [hu.2])
  have hband : ∀ v ∈ V, v ∈ Icc (v₀ - m) (v₁ + m) ∧ F v ∈ Icc (v₀ - m) (v₁ + m) := by
    intro v hvV
    have h1 := hVsub hvV
    have h2 := abs_le.mp (herr v hvV)
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
      ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩⟩
  have key := centered_levelset_of_counts P row hU hcount upper hS hV hF hw hg
    (show v₀ - m ≤ v₁ + m by linarith) hgap hband
  have hL1 := setIntegral_err_le P upper hS.measurableSet hV.measurableSet herr
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlen : v₁ + m - (v₀ - m) = v₁ - v₀ + 2 * m := by ring
  rw [hlen] at key
  have hlen0 : 0 ≤ v₁ - v₀ + 2 * m := by linarith
  have hginv : 0 ≤ (g ^ 2)⁻¹ := by positivity
  have hinner : n * ∫ o in eligible upper S V,
      |F (visits upper o).2 - (visits upper o).2| ∂P ≤
      m * (n * P.real (eligible upper S V)) := by
    calc
      _ ≤ (n : ℝ) * (m * P.real (eligible upper S V)) := mul_le_mul_of_nonneg_left hL1 hn0
      _ = _ := by ring
  have hsq := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hinner (mul_nonneg hU hlen0))
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hginv)
  linarith

/-! ### Dyadic bands -/

/-- One dyadic band `[d, 2d]` on either side of the center `y`, with levels
within `a` of `y`, a sup-ball of radius `m` and the buffer `8 (a + m) ≤ d`.
The mass of the cell enters through `p ≤ c d²`. -/
theorem centered_dyadic_band (P : Measure Observation) [IsFiniteMeasure P] {n : ℕ}
    (row : Sample n) {U : ℝ} (hU : 0 ≤ U) (hcount : EligibleCounts P row U)
    (upper : Bool) {S V : Set ℝ} (hS : S.OrdConnected) (hV : V.OrdConnected)
    {F w : ℝ → ℝ} (hF : Monotone F) (hw : Monotone w) {y a m d c : ℝ}
    (hm : 0 ≤ m) (hd : 0 < d) (hbuf : 8 * (a + m) ≤ d) (hc : 0 ≤ c)
    (hlevel : ∀ t, |w t - y| ≤ a)
    (hside : V ⊆ Icc (y + d) (y + 2 * d) ∨ V ⊆ Icc (y - 2 * d) (y - d))
    (herr : ∀ v ∈ V, |F v - v| ≤ m)
    (hmass : P.real (eligible upper S V) ≤ c * d ^ 2) :
    |centeredCount P row (cellScore upper S V F w)| ≤
      3 * Real.sqrt (U * m * n * c / d) + 9 * U / d := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp0 : 0 ≤ P.real (eligible upper S V) := measureReal_nonneg
  have ha : 0 ≤ a := (abs_nonneg _).trans (hlevel 0)
  have hd' : d ≠ 0 := hd.ne'
  have hg : 0 < 7 * d / 8 := by positivity
  have hX0 : 0 ≤ U * m * n * c / d := by positivity
  have hs0 := Real.sqrt_nonneg (U * m * n * c / d)
  have key : |centeredCount P row (cellScore upper S V F w)| ≤
      ((7 * d / 8) ^ 2)⁻¹ * (2 * Real.sqrt (U * (d + 2 * m) *
          (m * (n * P.real (eligible upper S V)))) + 5 * U * (d + 2 * m)) := by
    rcases hside with h | h
    · have h' := centered_band P row hU hcount upper hS hV hF hw (v₀ := y + d)
        (v₁ := y + 2 * d) (g := 7 * d / 8) hm hg (by linarith) h herr
        (fun t => Or.inl (by linarith [(abs_le.mp (hlevel t)).2]))
      rwa [show y + 2 * d - (y + d) + 2 * m = d + 2 * m by ring] at h'
    · have h' := centered_band P row hU hcount upper hS hV hF hw (v₀ := y - 2 * d)
        (v₁ := y - d) (g := 7 * d / 8) hm hg (by linarith) h herr
        (fun t => Or.inr (by linarith [(abs_le.mp (hlevel t)).1]))
      rwa [show y - d - (y - 2 * d) + 2 * m = d + 2 * m by ring] at h'
  have hm8 : d + 2 * m ≤ 5 / 4 * d := by linarith
  have hsqrt : Real.sqrt (U * (d + 2 * m) * (m * (n * P.real (eligible upper S V)))) ≤
      9 / 8 * d ^ 2 * Real.sqrt (U * m * n * c / d) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (9 / 8 * d ^ 2 * Real.sqrt (U * m * n * c / d)) ^ 2 =
        81 / 64 * d ^ 3 * (U * m * n * c) := by
      rw [mul_pow, Real.sq_sqrt hX0]
      field_simp
      ring
    rw [e]
    have h1 : U * (d + 2 * m) ≤ U * (5 / 4 * d) := mul_le_mul_of_nonneg_left hm8 hU
    have h2 : m * (n * P.real (eligible upper S V)) ≤ m * (n * (c * d ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hn0) hm
    have h3 : 0 ≤ m * (n * P.real (eligible upper S V)) := mul_nonneg hm (mul_nonneg hn0 hp0)
    have h4 : 0 ≤ U * (5 / 4 * d) := by positivity
    have h5 : 0 ≤ d ^ 3 * (U * m * n * c) := by positivity
    calc U * (d + 2 * m) * (m * (n * P.real (eligible upper S V)))
        ≤ U * (5 / 4 * d) * (m * (n * (c * d ^ 2))) := mul_le_mul h1 h2 h3 h4
      _ = 5 / 4 * (d ^ 3 * (U * m * n * c)) := by ring
      _ ≤ 81 / 64 * d ^ 3 * (U * m * n * c) := by linarith
  have hinv : ((7 * d / 8) ^ 2)⁻¹ = 64 / (49 * d ^ 2) := by
    field_simp
    ring
  rw [hinv] at key
  have hpre : 0 ≤ 64 / (49 * d ^ 2) := by positivity
  have h5U : 5 * U * (d + 2 * m) ≤ 5 * U * (5 / 4 * d) :=
    mul_le_mul_of_nonneg_left hm8 (by positivity)
  have h1 : 64 / (49 * d ^ 2) * (2 * Real.sqrt (U * (d + 2 * m) *
        (m * (n * P.real (eligible upper S V)))) + 5 * U * (d + 2 * m)) ≤
      64 / (49 * d ^ 2) * (2 * (9 / 8 * d ^ 2 * Real.sqrt (U * m * n * c / d)) +
        5 * U * (5 / 4 * d)) :=
    mul_le_mul_of_nonneg_left (by linarith) hpre
  have e2 : 64 / (49 * d ^ 2) * (2 * (9 / 8 * d ^ 2 * Real.sqrt (U * m * n * c / d)) +
        5 * U * (5 / 4 * d)) =
      144 / 49 * Real.sqrt (U * m * n * c / d) + 400 / 49 * (U / d) := by
    field_simp
    ring
  rw [e2] at h1
  have hUd : 0 ≤ U / d := by positivity
  have e3 : 9 * U / d = 9 * (U / d) := by ring
  rw [e3]
  linarith [key.trans h1]

/-- Geometric decay of the square roots along the dyadic scale. -/
theorem sqrt_div_two_pow_le {Y : ℝ} (hY : 0 ≤ Y) (k : ℕ) :
    Real.sqrt (Y / 2 ^ k) ≤ (5 / 7 : ℝ) ^ k * Real.sqrt Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Y / 2 ^ (k + 1) = Y / 2 ^ k * (1 / 2) := by
      rw [pow_succ]
      field_simp
    have h2 : Real.sqrt (1 / 2 : ℝ) ≤ 5 / 7 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [h1, Real.sqrt_mul (by positivity), pow_succ]
    calc Real.sqrt (Y / 2 ^ k) * Real.sqrt (1 / 2)
        ≤ ((5 / 7 : ℝ) ^ k * Real.sqrt Y) * (5 / 7) :=
          mul_le_mul ih h2 (Real.sqrt_nonneg _) (by positivity)
      _ = (5 / 7 : ℝ) ^ k * (5 / 7) * Real.sqrt Y := by ring

theorem geom_sum_five_sevenths (K : ℕ) : ∑ k ∈ Finset.range K, (5 / 7 : ℝ) ^ k ≤ 7 / 2 := by
  have h : ∀ K : ℕ, ∑ k ∈ Finset.range K, (5 / 7 : ℝ) ^ k = 7 / 2 * (1 - (5 / 7) ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℝ) ≤ (5 / 7) ^ K := by positivity
  linarith

theorem geom_sum_half (K : ℕ) : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k = 2 * (1 - (1 / 2) ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
  linarith

/-- **Dyadic bands, summed.**  On the count event, for the bands
`V k ⊆ [d 2^k, 2 d 2^k]` on one side of the center, `k < K`, any number of
them: the centered signed sums add up to at most
`11 √(U m n c / d) + 18 U / d`, where `c (d 2^k)²` bounds the mass of the
`k`-th cell.  With `U = 20 log (n+1)`, `m = B h`, `c = (17/8) M |S|` and
`d = r L^γ`, `γ > 1`, the scaled bound tends to zero. -/
theorem centered_dyadic (P : Measure Observation) [IsFiniteMeasure P] {n : ℕ}
    (row : Sample n) {U : ℝ} (hU : 0 ≤ U) (hcount : EligibleCounts P row U)
    (upper : Bool) {S : Set ℝ} (hS : S.OrdConnected) (V : ℕ → Set ℝ)
    (hV : ∀ k, (V k).OrdConnected)
    {F w : ℝ → ℝ} (hF : Monotone F) (hw : Monotone w) {y a m d c : ℝ} (K : ℕ)
    (hm : 0 ≤ m) (hd : 0 < d) (hbuf : 8 * (a + m) ≤ d) (hc : 0 ≤ c)
    (hlevel : ∀ t, |w t - y| ≤ a)
    (hside : (∀ k, V k ⊆ Icc (y + d * 2 ^ k) (y + 2 * (d * 2 ^ k))) ∨
      (∀ k, V k ⊆ Icc (y - 2 * (d * 2 ^ k)) (y - d * 2 ^ k)))
    (herr : ∀ k < K, ∀ v ∈ V k, |F v - v| ≤ m)
    (hmass : ∀ k < K, P.real (eligible upper S (V k)) ≤ c * (d * 2 ^ k) ^ 2) :
    ∑ k ∈ Finset.range K, |centeredCount P row (cellScore upper S (V k) F w)| ≤
      11 * Real.sqrt (U * m * n * c / d) + 18 * U / d := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd' : d ≠ 0 := hd.ne'
  have hX0 : 0 ≤ U * m * n * c / d := by positivity
  have hs0 := Real.sqrt_nonneg (U * m * n * c / d)
  have hUd : 0 ≤ 9 * U / d := by positivity
  have hterm : ∀ k ∈ Finset.range K,
      |centeredCount P row (cellScore upper S (V k) F w)| ≤
        3 * Real.sqrt (U * m * n * c / d) * (5 / 7 : ℝ) ^ k + 9 * U / d * (1 / 2 : ℝ) ^ k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hdk : 0 < d * 2 ^ k := by positivity
    have hdk1 : d ≤ d * 2 ^ k := le_mul_of_one_le_right hd.le h2k
    have hb := centered_dyadic_band P row hU hcount upper hS (hV k) hF hw hm hdk
      (hbuf.trans hdk1) hc hlevel (hside.imp (fun h => h k) (fun h => h k))
      (herr k hk') (hmass k hk')
    have e1 : U * m * n * c / (d * 2 ^ k) = U * m * n * c / d / 2 ^ k := by
      field_simp
    have e2 : 9 * U / (d * 2 ^ k) = 9 * U / d * (1 / 2 : ℝ) ^ k := by
      rw [one_div, inv_pow]
      field_simp
    rw [e1, e2] at hb
    have hs := sqrt_div_two_pow_le hX0 k
    linarith
  calc ∑ k ∈ Finset.range K, |centeredCount P row (cellScore upper S (V k) F w)|
      ≤ ∑ k ∈ Finset.range K, (3 * Real.sqrt (U * m * n * c / d) * (5 / 7 : ℝ) ^ k +
          9 * U / d * (1 / 2 : ℝ) ^ k) := Finset.sum_le_sum hterm
    _ = 3 * Real.sqrt (U * m * n * c / d) * ∑ k ∈ Finset.range K, (5 / 7 : ℝ) ^ k +
          9 * U / d * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 3 * Real.sqrt (U * m * n * c / d) * (7 / 2) + 9 * U / d * 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (geom_sum_five_sevenths K) (by positivity))
          (mul_le_mul_of_nonneg_left (geom_sum_half K) hUd)
    _ ≤ 11 * Real.sqrt (U * m * n * c / d) + 18 * U / d := by
        have e : 9 * U / d * 2 = 18 * U / d := by ring
        rw [e]
        linarith

/-! ### The remote region -/

/-- Value hull of the remote band above the center, from monotonicity and the
sup-ball at the single point `y + d`. -/
theorem remote_hull_above {F : ℝ → ℝ} (hF : ValidCDF F) {y d m : ℝ}
    (hball : |F (y + d) - (y + d)| ≤ m) {v : ℝ} (hv : v ∈ Ico (y + d) 1) (hv0 : 0 < v) :
    v ∈ Icc (y + d - m) 1 ∧ F v ∈ Icc (y + d - m) 1 := by
  have h1 := hF.1 hv.1
  have h2 := (abs_le.mp hball).1
  have hm : 0 ≤ m := (abs_nonneg _).trans hball
  exact ⟨⟨by linarith [hv.1], hv.2.le⟩, ⟨by linarith, (hF.2 v ⟨hv0, hv.2⟩).2⟩⟩

/-- Value hull of the remote band below the center. -/
theorem remote_hull_below {F : ℝ → ℝ} (hF : ValidCDF F) {y d m : ℝ}
    (hball : |F (y - d) - (y - d)| ≤ m) {v : ℝ} (hv : v ∈ Ioc 0 (y - d)) (hv1 : v < 1) :
    v ∈ Icc 0 (y - d + m) ∧ F v ∈ Icc 0 (y - d + m) := by
  have h1 := hF.1 hv.2
  have h2 := (abs_le.mp hball).2
  have hm : 0 ≤ m := (abs_nonneg _).trans hball
  exact ⟨⟨hv.1.le, by linarith [hv.2]⟩, ⟨(hF.2 v ⟨hv.1, hv1⟩).1, by linarith⟩⟩

/-- **The remote region.**  For a band whose value hull `[lo, hi]` has length
at most one and is at distance at least `g` from the levels, the centered
signed sum is at most `g⁻² (2 √(U · n ∫ |F - id|) + 5 U)`: only the mean `L¹`
error of the fit on the cell enters, no sup-norm control. -/
theorem centered_remote (P : Measure Observation) [IsFiniteMeasure P] {n : ℕ} (row : Sample n)
    {U : ℝ} (hU : 0 ≤ U) (hcount : EligibleCounts P row U)
    (upper : Bool) {S V : Set ℝ} (hS : S.OrdConnected) (hV : V.OrdConnected)
    {F w : ℝ → ℝ} (hF : Monotone F) (hw : Monotone w) {g lo hi : ℝ} (hg : 0 < g)
    (hlohi : lo ≤ hi) (hlen : hi - lo ≤ 1)
    (hgap : ∀ t, ∀ u ∈ Icc lo hi, g ≤ |w t - u|)
    (hband : ∀ v ∈ V, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi) :
    |centeredCount P row (cellScore upper S V F w)| ≤
      (g ^ 2)⁻¹ * (2 * Real.sqrt (U * (n * ∫ o in eligible upper S V,
          |F (visits upper o).2 - (visits upper o).2| ∂P)) + 5 * U) := by
  have key := centered_levelset_of_counts P row hU hcount upper hS hV hF hw hg hlohi hgap hband
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hI : 0 ≤ n * ∫ o in eligible upper S V,
      |F (visits upper o).2 - (visits upper o).2| ∂P :=
    mul_nonneg hn0 (integral_nonneg fun o => abs_nonneg _)
  have hginv : 0 ≤ (g ^ 2)⁻¹ := by positivity
  have h0 : 0 ≤ hi - lo := sub_nonneg.mpr hlohi
  have hsq := Real.sqrt_le_sqrt (show U * (hi - lo) * (n * ∫ o in eligible upper S V,
      |F (visits upper o).2 - (visits upper o).2| ∂P) ≤
      U * (n * ∫ o in eligible upper S V,
        |F (visits upper o).2 - (visits upper o).2| ∂P) by
    have h1 : U * (hi - lo) ≤ U := by nlinarith
    calc _ ≤ U * (n * ∫ o in eligible upper S V,
          |F (visits upper o).2 - (visits upper o).2| ∂P) := mul_le_mul_of_nonneg_right h1 hI)
  have h5 : 5 * U * (hi - lo) ≤ 5 * U := by nlinarith
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hginv)
  linarith

end

#print axioms eligibleCounts_exception
#print axioms eligible_mass_le
#print axioms centered_band
#print axioms centered_dyadic_band
#print axioms centered_dyadic
#print axioms centered_remote

end GW.FG_GWC4
