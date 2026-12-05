import GW.FG_GWC2.Range

/-! The centered exterior estimate on the dyadic geometry.

Target `y`, local radius `a`, inner cut-off `b`, fixed remote distance `d₁`,
tube radius `m`, with `a + m ≤ b/4`, `b ≤ d₁`, `d₁ < y`, `y + d₁ < 1`.  The
parent `(a₀, a₀+ℓ]` lies in `[y-a, y+a]` and the level is any measurable
function of the local visit with values in `[y-a, y+a]`.

The class of fits is deterministic: monotone, `[0,1]`-valued on `(0,1)`, and
`|F v - v| ≤ m` for `b ≤ |v - y| ≤ d₁`.  No optimality is used.

Partner bands: `N` dyadic near bands `[y + 2^k b, y + 2^(k+1) b) ∩ (-∞, y+d₁)`
and the remote band `[y+d₁, 1)` above the target, and their mirror images
below.  For `2^N b ≥ d₁` the upper bands partition `[y+b, 1)` and the lower
bands partition `(0, y-b]`. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace GW.FG_GWC2

open GW.LEANEMP (centeredCount)
open LEANG1 LEANMIX

noncomputable section

/-- Dyadic distances `2^k b`. -/
def dyad (b : ℝ) (k : ℕ) : ℝ := 2^k * b

theorem le_dyad {b : ℝ} (hb : 0 ≤ b) (k : ℕ) : b ≤ dyad b k := by
  unfold dyad
  have h : (1:ℝ)^k ≤ 2^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  rw [one_pow] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hb]

/-- A density bound and a gap bound give the rectangle cap. -/
theorem cap_of_bound {J : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {Jbar D c : ℝ} (hJbar : 0 ≤ Jbar)
    (hJ : J p ≤ Jbar) (hD : p.2 - p.1 ≤ D) (hc : Jbar * D ≤ c) :
    ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal c :=
  calc ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1)
      ≤ ENNReal.ofReal Jbar * ENNReal.ofReal D :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hJ) (ENNReal.ofReal_le_ofReal hD)
    _ = ENNReal.ofReal (Jbar * D) := (ENNReal.ofReal_mul hJbar).symm
    _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hc

/-- Row function of a band of upper partners: the lower visit is local. -/
def rowUp (a₀ ℓ : ℝ) (ξf : ℝ → ℝ) (B : Set ℝ) (F : ℝ → ℝ) (s t : ℝ) : Observation → ℝ :=
  (rows (Ioc a₀ (a₀ + ℓ)) B ∩ (fun o => (pair o).1) ⁻¹' Ioc s t).indicator
    (fun o => (ξf (pair o).1 - F (pair o).2)⁻¹ - (ξf (pair o).1 - (pair o).2)⁻¹)

/-- Row function of a band of lower partners: the upper visit is local. -/
def rowDown (a₀ ℓ : ℝ) (ξf : ℝ → ℝ) (B : Set ℝ) (F : ℝ → ℝ) (s t : ℝ) : Observation → ℝ :=
  (rows B (Ioc a₀ (a₀ + ℓ)) ∩ (fun o => (pair o).2) ⁻¹' Ioc s t).indicator
    (fun o => (ξf (pair o).2 - F (pair o).1)⁻¹ - (ξf (pair o).2 - (pair o).1)⁻¹)

/-- The exterior row function: fitted-minus-oracle reciprocal score of a middle
row whose local visit lies in the slab `(s,t]` of the parent and whose partner
lies in one of the dyadic near bands or in the remote band, both orientations. -/
def exteriorRow (y b d₁ a₀ ℓ : ℝ) (ξf : ℝ → ℝ) (N : ℕ) (F : ℝ → ℝ) (s t : ℝ)
    (o : Observation) : ℝ :=
  ((∑ k : Fin N, rowUp a₀ ℓ ξf
        (Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁)) F s t o) +
      rowUp a₀ ℓ ξf (Ico (y + d₁) 1) F s t o) +
    ((∑ k : Fin N, rowDown a₀ ℓ ξf
        (Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁)) F s t o) +
      rowDown a₀ ℓ ξf (Ioc 0 (y - d₁)) F s t o)

/-- The deviation bound of the `k`-th dyadic near band at confidence `z`:
`λ (45 √(n (M/2) (z + 9E₀ + 1)) + 4 (z + E₀))` with `λ = 2m/γ²`, `γ = (3/4) 2^k b`,
`M = (9/4) J̄ ℓ (2^k b)²`, `E₀ = 360 w₀ + 18`, `w₀ = (2^k b + 2m)/(2m)`. -/
def nearBound (Jbar : ℝ) (n : ℕ) (ℓ b m z : ℝ) (k : ℕ) : ℝ :=
  2 * m / (3/4 * dyad b k)^2 *
    (45 * Real.sqrt (n * (Jbar * (9/4 * dyad b k) * ℓ * dyad b k / 2) *
        (z + 9 * (360 * ((dyad b k + 2 * m) / (2 * m)) + 18) + 1)) +
      4 * (z + (360 * ((dyad b k + 2 * m) / (2 * m)) + 18)))

/-- The deviation bound of a remote band of partner length `Λ` at confidence `z`:
`λ = 2(Λ+m)/γ²`, `γ = (3/4) d₁`, `M = J̄ ℓ Λ`, `w₀ = 1/2`, `E₀ = 198`. -/
def remBound (Jbar : ℝ) (n : ℕ) (ℓ Λ d₁ m z : ℝ) : ℝ :=
  2 * (Λ + m) / (3/4 * d₁)^2 *
    (45 * Real.sqrt (n * (Jbar * ℓ * Λ / 2) * (z + 9 * (360 * (1/2) + 18) + 1)) +
      4 * (z + (360 * (1/2) + 18)))

/-- **The centered exterior estimate on the dyadic geometry.**  One exceptional
event, of probability at most twice `Σ_k 6 exp(-z_k) + 6 exp(-z_rem)`, outside
which the centered sum of the exterior row function is at most the sum of the
band bounds, simultaneously for every member of an arbitrary family of fits in
the deterministic tube class and every slab of the parent. -/
theorem exterior_dyadic (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {Jbar : ℝ} (hJbar : 0 < Jbar) (hJle : ∀ p ∈ orderedTriangle 0 1, J p ≤ Jbar)
    {y a b d₁ m a₀ ℓ : ℝ} (hm : 0 < m) (ham : a + m ≤ b / 4) (hbd : b ≤ d₁)
    (hy₀ : d₁ < y) (hy₁ : y + d₁ < 1)
    (hℓ : 0 < ℓ) (hI₀ : y - a ≤ a₀) (hI₁ : a₀ + ℓ ≤ y + a)
    {ξf : ℝ → ℝ} (hξ : Measurable ξf)
    (hlevel : ∀ τ ∈ Ioc a₀ (a₀ + ℓ), ξf τ ∈ Icc (y - a) (y + a))
    {N : ℕ} (z : Fin N → ℝ) (hz : ∀ k, 0 < z k) {zr : ℝ} (hzr : 0 < zr)
    {n : ℕ} (hn : 0 < n) {ι : Type*}
    (F : ι → ℝ → ℝ) (hF : ∀ i, Monotone (F i))
    (hF01 : ∀ i, ∀ v ∈ Ioo (0:ℝ) 1, F i v ∈ Icc (0:ℝ) 1)
    (htube : ∀ i v, b ≤ |v - y| → |v - y| ≤ d₁ → |F i v - v| ≤ m)
    (s t : ι → ℝ) (hcuts : ∀ i, a₀ ≤ s i ∧ s i ≤ t i ∧ t i ≤ a₀ + ℓ) :
    ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤
        ((∑ k, ENNReal.ofReal (6 * Real.exp (-(z k)))) + ENNReal.ofReal (6 * Real.exp (-zr))) +
        ((∑ k, ENNReal.ofReal (6 * Real.exp (-(z k)))) + ENNReal.ofReal (6 * Real.exp (-zr))) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun k => w k)
            (exteriorRow y b d₁ a₀ ℓ ξf N (F i) (s i) (t i))| ≤
          ((∑ k : Fin N, nearBound Jbar n ℓ b m (z k) k) +
              remBound Jbar n ℓ (1 - y - d₁) d₁ m zr) +
            ((∑ k : Fin N, nearBound Jbar n ℓ b m (z k) k) +
              remBound Jbar n ℓ (y - d₁) d₁ m zr) := by
  have hb : 0 < b := by linarith
  have hd₁ : 0 < d₁ := by linarith
  have hab : a ≤ b / 4 := by linarith
  have hD : ∀ k : ℕ, b ≤ dyad b k := le_dyad hb.le
  have hDpos : ∀ k : ℕ, 0 < dyad b k := fun k => hb.trans_le (hD k)
  have hcpos : ∀ k : Fin N, 0 < Jbar * (9/4 * dyad b k) := fun k => by
    have := hDpos k; positivity
  have hγpos : ∀ k : Fin N, 0 < 3/4 * dyad b k := fun k => by
    have := hDpos k; positivity
  have hγr : 0 < 3/4 * d₁ := by positivity
  have hcap_one : ∀ p ∈ orderedTriangle 0 1,
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal Jbar := by
    intro p htri
    refine cap_of_bound (D := 1) hJbar.le (hJle p htri) ?_ (by rw [mul_one])
    have h1 : 0 < p.1 := htri.1.1
    have h2 : p.2 < 1 := htri.2.1.2
    linarith
  -- upper near bands
  have hκu_up : ∀ k : Fin N, m ≤ (y + dyad b k + dyad b k + m) - (y + dyad b k - m) :=
    fun k => by have := hDpos k; linarith
  have hgap_up : ∀ k : Fin N, ∀ τ ∈ Ioc a₀ (a₀ + ℓ),
      ξf τ + 3/4 * dyad b k ≤ y + dyad b k - m := fun k τ hτ => by
    have h1 := hD k
    have h2 := (hlevel τ hτ).2
    linarith
  have hw₀_up : ∀ k : Fin N, (dyad b k + 2 * m) / (2 * m) =
      ((y + dyad b k + dyad b k + m) - (y + dyad b k - m)) / (2 * m) := fun k => by ring
  have hBsub_up : ∀ k : Fin N,
      Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁) ⊆
        Icc (y + dyad b k) (y + dyad b k + dyad b k) := fun k v hv => ⟨hv.1.1, hv.1.2.le⟩
  have hBu_up : ∀ k : Fin N,
      Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁) ⊆
        Icc (y + dyad b k - m) (y + dyad b k + dyad b k + m) := fun k v hv =>
    ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩
  have hcap_up : ∀ k : Fin N,
      ∀ p ∈ Ioc a₀ (a₀ + ℓ) ×ˢ (Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁)),
      p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤
        ENNReal.ofReal (Jbar * (9/4 * dyad b k)) := by
    intro k p hp htri
    have hDk := hD k
    refine cap_of_bound (D := 9/4 * dyad b k) hJbar.le (hJle p htri) ?_ le_rfl
    have h1 : a₀ < p.1 := hp.1.1
    have h2 : p.2 < y + dyad b k + dyad b k := hp.2.1.2
    linarith
  have htube_up : ∀ (k : Fin N) (i : ι),
      ∀ v ∈ Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁),
      F i v ∈ Icc (y + dyad b k - m) (y + dyad b k + dyad b k + m) ∧ |F i v - v| ≤ m := by
    intro k i v hv
    have hDk := hD k
    have hv1 : y + dyad b k ≤ v := hv.1.1
    have hv2 : v < y + d₁ := hv.2
    have hpos : 0 ≤ v - y := by linarith
    have h1 : b ≤ |v - y| := by rw [abs_of_nonneg hpos]; linarith
    have h2 : |v - y| ≤ d₁ := by rw [abs_of_nonneg hpos]; linarith
    have ht := htube i v h1 h2
    have ht' := abs_le.mp ht
    exact ⟨⟨by linarith [ht'.1], by linarith [hv.1.2, ht'.2]⟩, ht⟩
  -- lower near bands
  have hκu_dn : ∀ k : Fin N, m ≤ (y - dyad b k + m) - (y - dyad b k - dyad b k - m) :=
    fun k => by have := hDpos k; linarith
  have hgap_dn : ∀ k : Fin N, ∀ τ ∈ Ioc a₀ (a₀ + ℓ),
      y - dyad b k + m ≤ ξf τ - 3/4 * dyad b k := fun k τ hτ => by
    have h1 := hD k
    have h2 := (hlevel τ hτ).1
    linarith
  have hw₀_dn : ∀ k : Fin N, (dyad b k + 2 * m) / (2 * m) =
      ((y - dyad b k + m) - (y - dyad b k - dyad b k - m)) / (2 * m) := fun k => by ring
  have hBsub_dn : ∀ k : Fin N,
      Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁) ⊆
        Icc (y - dyad b k - dyad b k) (y - dyad b k - dyad b k + dyad b k) := fun k v hv =>
    ⟨hv.1.1.le, by linarith [hv.1.2]⟩
  have hBu_dn : ∀ k : Fin N,
      Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁) ⊆
        Icc (y - dyad b k - dyad b k - m) (y - dyad b k + m) := fun k v hv =>
    ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩
  have hcap_dn : ∀ k : Fin N,
      ∀ p ∈ (Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁)) ×ˢ Ioc a₀ (a₀ + ℓ),
      p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤
        ENNReal.ofReal (Jbar * (9/4 * dyad b k)) := by
    intro k p hp htri
    have hDk := hD k
    refine cap_of_bound (D := 9/4 * dyad b k) hJbar.le (hJle p htri) ?_ le_rfl
    have h1 : y - dyad b k - dyad b k < p.1 := hp.1.1.1
    have h2 : p.2 ≤ a₀ + ℓ := hp.2.2
    linarith
  have htube_dn : ∀ (k : Fin N) (i : ι),
      ∀ v ∈ Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁),
      F i v ∈ Icc (y - dyad b k - dyad b k - m) (y - dyad b k + m) ∧ |F i v - v| ≤ m := by
    intro k i v hv
    have hDk := hD k
    have hv1 : v ≤ y - dyad b k := hv.1.2
    have hv2 : y - d₁ < v := hv.2
    have hneg : v - y ≤ 0 := by linarith
    have h1 : b ≤ |v - y| := by rw [abs_of_nonpos hneg]; linarith
    have h2 : |v - y| ≤ d₁ := by rw [abs_of_nonpos hneg]; linarith
    have ht := htube i v h1 h2
    have ht' := abs_le.mp ht
    exact ⟨⟨by linarith [hv.1.1, ht'.1], by linarith [ht'.2]⟩, ht⟩
  -- remote bands
  have hΛru : 0 < 1 - y - d₁ := by linarith
  have hΛrd : 0 < y - d₁ := by linarith
  have hκru : 0 < 1 - y - d₁ + m := by linarith
  have hκrd : 0 < y - d₁ + m := by linarith
  have hκuru : 1 - y - d₁ + m ≤ 1 - (y + d₁ - m) := by linarith
  have hκurd : y - d₁ + m ≤ (y - d₁ + m) - 0 := by linarith
  have hw₀ru : (1/2 : ℝ) = (1 - (y + d₁ - m)) / (2 * (1 - y - d₁ + m)) := by
    rw [eq_div_iff (mul_pos two_pos hκru).ne']; ring
  have hw₀rd : (1/2 : ℝ) = ((y - d₁ + m) - 0) / (2 * (y - d₁ + m)) := by
    rw [eq_div_iff (mul_pos two_pos hκrd).ne']; ring
  have hgap_ru : ∀ τ ∈ Ioc a₀ (a₀ + ℓ), ξf τ + 3/4 * d₁ ≤ y + d₁ - m := fun τ hτ => by
    have h2 := (hlevel τ hτ).2
    linarith
  have hgap_rd : ∀ τ ∈ Ioc a₀ (a₀ + ℓ), y - d₁ + m ≤ ξf τ - 3/4 * d₁ := fun τ hτ => by
    have h2 := (hlevel τ hτ).1
    linarith
  have hBsub_ru : Ico (y + d₁) 1 ⊆ Icc (y + d₁) (y + d₁ + (1 - y - d₁)) := fun v hv =>
    ⟨hv.1, by linarith [hv.2]⟩
  have hBu_ru : Ico (y + d₁) 1 ⊆ Icc (y + d₁ - m) 1 := fun v hv =>
    ⟨by linarith [hv.1], hv.2.le⟩
  have hBsub_rd : Ioc (0:ℝ) (y - d₁) ⊆ Icc 0 (0 + (y - d₁)) := fun v hv =>
    ⟨hv.1.le, by linarith [hv.2]⟩
  have hBu_rd : Ioc (0:ℝ) (y - d₁) ⊆ Icc 0 (y - d₁ + m) := fun v hv =>
    ⟨hv.1.le, by linarith [hv.2]⟩
  have htube_ru : ∀ (i : ι), ∀ v ∈ Ico (y + d₁) 1,
      F i v ∈ Icc (y + d₁ - m) 1 ∧ |F i v - v| ≤ 1 - y - d₁ + m := by
    intro i v hv
    have e : |y + d₁ - y| = d₁ := by
      rw [show y + d₁ - y = d₁ by ring, abs_of_pos hd₁]
    have h0 : |F i (y + d₁) - (y + d₁)| ≤ m :=
      htube i (y + d₁) (hbd.trans_eq e.symm) (le_of_eq e)
    have h0' := abs_le.mp h0
    have hv1 : y + d₁ ≤ v := hv.1
    have hv2 : v < 1 := hv.2
    have hmono := hF i hv1
    have h01 := hF01 i v ⟨by linarith, hv2⟩
    have hup1 : F i v ≤ 1 := h01.2
    exact ⟨⟨by linarith [h0'.1], hup1⟩, abs_le.mpr ⟨by linarith [h0'.1], by linarith⟩⟩
  have htube_rd : ∀ (i : ι), ∀ v ∈ Ioc (0:ℝ) (y - d₁),
      F i v ∈ Icc (0:ℝ) (y - d₁ + m) ∧ |F i v - v| ≤ y - d₁ + m := by
    intro i v hv
    have e : |y - d₁ - y| = d₁ := by
      rw [show y - d₁ - y = -d₁ by ring, abs_neg, abs_of_pos hd₁]
    have h0 : |F i (y - d₁) - (y - d₁)| ≤ m :=
      htube i (y - d₁) (hbd.trans_eq e.symm) (le_of_eq e)
    have h0' := abs_le.mp h0
    have hv1 : 0 < v := hv.1
    have hv2 : v ≤ y - d₁ := hv.2
    have hmono := hF i hv2
    have h01 := hF01 i v ⟨hv1, by linarith⟩
    have hlo : 0 ≤ F i v := h01.1
    exact ⟨⟨hlo, by linarith [h0'.2]⟩, abs_le.mpr ⟨by linarith, by linarith [h0'.2]⟩⟩
  -- the four pieces
  have hup : ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ∑ k : Fin N, ENNReal.ofReal (6 * Real.exp (-(z k))) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun k => w k)
            (fun o => ∑ k : Fin N, rowUp a₀ ℓ ξf
              (Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁))
              (F i) (s i) (t i) o)| ≤
          ∑ k : Fin N, nearBound Jbar n ℓ b m (z k) k :=
    range_bands_plus μ hJ hμ hℓ hξ
      (fun k : Fin N => y + dyad b k) (fun k => dyad b k) (fun k => Jbar * (9/4 * dyad b k))
      (fun k => 3/4 * dyad b k) (fun k => y + dyad b k - m)
      (fun k => y + dyad b k + dyad b k + m) (fun _ => m)
      (fun k => 2 * m / (3/4 * dyad b k)^2) (fun k => (dyad b k + 2 * m) / (2 * m)) z
      (fun k => hDpos k) hcpos hγpos (fun _ => hm) hκu_up hz hgap_up (fun _ => rfl) hw₀_up
      (fun k => Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁))
      (fun _ => measurableSet_Ico.inter measurableSet_Iio) hBsub_up hBu_up hcap_up hn F hF
      htube_up s t hcuts
  have hdn : ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ∑ k : Fin N, ENNReal.ofReal (6 * Real.exp (-(z k))) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun k => w k)
            (fun o => ∑ k : Fin N, rowDown a₀ ℓ ξf
              (Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁))
              (F i) (s i) (t i) o)| ≤
          ∑ k : Fin N, nearBound Jbar n ℓ b m (z k) k :=
    range_bands_minus μ hJ hμ hℓ hξ
      (fun k : Fin N => y - dyad b k - dyad b k) (fun k => dyad b k)
      (fun k => Jbar * (9/4 * dyad b k))
      (fun k => 3/4 * dyad b k) (fun k => y - dyad b k - dyad b k - m)
      (fun k => y - dyad b k + m) (fun _ => m)
      (fun k => 2 * m / (3/4 * dyad b k)^2) (fun k => (dyad b k + 2 * m) / (2 * m)) z
      (fun k => hDpos k) hcpos hγpos (fun _ => hm) hκu_dn hz hgap_dn (fun _ => rfl) hw₀_dn
      (fun k => Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁))
      (fun _ => measurableSet_Ioc.inter measurableSet_Ioi) hBsub_dn hBu_dn hcap_dn hn F hF
      htube_dn s t hcuts
  have hupr : ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ENNReal.ofReal (6 * Real.exp (-zr)) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun k => w k)
            (rowUp a₀ ℓ ξf (Ico (y + d₁) 1) (F i) (s i) (t i))| ≤
          remBound Jbar n ℓ (1 - y - d₁) d₁ m zr :=
    range_band_plus μ hJ hμ (β := y + d₁) (Λ := 1 - y - d₁) (c := Jbar) (γ := 3/4 * d₁)
      (u₀ := y + d₁ - m) (u₁ := 1) (κ := 1 - y - d₁ + m)
      (lam := 2 * (1 - y - d₁ + m) / (3/4 * d₁)^2) (w₀ := 1/2)
      hℓ hΛru hJbar hγr hκru hκuru rfl hw₀ru hξ hgap_ru measurableSet_Ico hBsub_ru hBu_ru
      (fun p _ htri => hcap_one p htri) hn F hF htube_ru s t hcuts hzr
  have hdnr : ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ENNReal.ofReal (6 * Real.exp (-zr)) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun k => w k)
            (rowDown a₀ ℓ ξf (Ioc 0 (y - d₁)) (F i) (s i) (t i))| ≤
          remBound Jbar n ℓ (y - d₁) d₁ m zr :=
    range_band_minus μ hJ hμ (β := 0) (Λ := y - d₁) (c := Jbar) (γ := 3/4 * d₁)
      (u₀ := 0) (u₁ := y - d₁ + m) (κ := y - d₁ + m)
      (lam := 2 * (y - d₁ + m) / (3/4 * d₁)^2) (w₀ := 1/2)
      hℓ hΛrd hJbar hγr hκrd hκurd rfl hw₀rd hξ hgap_rd measurableSet_Ioc hBsub_rd hBu_rd
      (fun p _ htri => hcap_one p htri) hn F hF htube_rd s t hcuts hzr
  -- integrability
  have hint_up : ∀ (k : Fin N) (i : ι), Integrable (rowUp a₀ ℓ ξf
      (Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁)) (F i) (s i) (t i))
      (observationLaw μ id) := fun k i =>
    range_row_integrable_plus μ (hγpos k) hm hξ (hgap_up k)
      (measurableSet_Ico.inter measurableSet_Iio) (hBu_up k) (hF i) (htube_up k i) (s i) (t i)
  have hint_dn : ∀ (k : Fin N) (i : ι), Integrable (rowDown a₀ ℓ ξf
      (Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁)) (F i) (s i) (t i))
      (observationLaw μ id) := fun k i =>
    range_row_integrable_minus μ (hγpos k) hm hξ (hgap_dn k)
      (measurableSet_Ioc.inter measurableSet_Ioi) (hBu_dn k) (hF i) (htube_dn k i) (s i) (t i)
  have hint_ru : ∀ i : ι, Integrable (rowUp a₀ ℓ ξf (Ico (y + d₁) 1) (F i) (s i) (t i))
      (observationLaw μ id) := fun i =>
    range_row_integrable_plus μ hγr hκru hξ hgap_ru measurableSet_Ico hBu_ru (hF i)
      (htube_ru i) (s i) (t i)
  have hint_rd : ∀ i : ι, Integrable (rowDown a₀ ℓ ξf (Ioc 0 (y - d₁)) (F i) (s i) (t i))
      (observationLaw μ id) := fun i =>
    range_row_integrable_minus μ hγr hκrd hξ hgap_rd measurableSet_Ioc hBu_rd (hF i)
      (htube_rd i) (s i) (t i)
  have hint_ups : ∀ i : ι, Integrable (fun o => ∑ k : Fin N, rowUp a₀ ℓ ξf
      (Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁)) (F i) (s i) (t i) o)
      (observationLaw μ id) := fun i => integrable_finset_sum _ (fun k _ => hint_up k i)
  have hint_dns : ∀ i : ι, Integrable (fun o => ∑ k : Fin N, rowDown a₀ ℓ ξf
      (Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁)) (F i) (s i) (t i) o)
      (observationLaw μ id) := fun i => integrable_finset_sum _ (fun k _ => hint_dn k i)
  -- assembly
  have hA := centered_add_events (sampleLaw μ id n) (observationLaw μ id) (fun i w => w i)
    (fun (i : ι) (o : Observation) => ∑ k : Fin N, rowUp a₀ ℓ ξf
      (Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁)) (F i) (s i) (t i) o)
    (fun (i : ι) => rowUp a₀ ℓ ξf (Ico (y + d₁) 1) (F i) (s i) (t i))
    hint_ups hint_ru hup hupr
  have hB := centered_add_events (sampleLaw μ id n) (observationLaw μ id) (fun i w => w i)
    (fun (i : ι) (o : Observation) => ∑ k : Fin N, rowDown a₀ ℓ ξf
      (Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁)) (F i) (s i) (t i) o)
    (fun (i : ι) => rowDown a₀ ℓ ξf (Ioc 0 (y - d₁)) (F i) (s i) (t i))
    hint_dns hint_rd hdn hdnr
  have hC := centered_add_events (sampleLaw μ id n) (observationLaw μ id) (fun i w => w i)
    (fun (i : ι) (o : Observation) => (∑ k : Fin N, rowUp a₀ ℓ ξf
        (Ico (y + dyad b k) (y + dyad b k + dyad b k) ∩ Iio (y + d₁)) (F i) (s i) (t i) o) +
      rowUp a₀ ℓ ξf (Ico (y + d₁) 1) (F i) (s i) (t i) o)
    (fun (i : ι) (o : Observation) => (∑ k : Fin N, rowDown a₀ ℓ ξf
        (Ioc (y - dyad b k - dyad b k) (y - dyad b k) ∩ Ioi (y - d₁)) (F i) (s i) (t i) o) +
      rowDown a₀ ℓ ξf (Ioc 0 (y - d₁)) (F i) (s i) (t i) o)
    (fun i => (hint_ups i).add (hint_ru i)) (fun i => (hint_dns i).add (hint_rd i)) hA hB
  obtain ⟨bad, hbad, hQ, hgood⟩ := hC
  exact ⟨bad, hbad, hQ, fun w hw i => hgood w hw i⟩

#print axioms exterior_dyadic

end
end GW.FG_GWC2
