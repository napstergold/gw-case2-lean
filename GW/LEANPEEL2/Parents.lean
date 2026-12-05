import GW.LEANPEEL.Assembly

/-! A single compact-design count event for both orientations of the fixed
and growing parents. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace GW.LEANPEEL2

open LEANG1 LEANMIX LEANPEEL FG_GWC4

noncomputable section

/-- The finite family stops at the terminal prefix length. -/
def parentLength (P : ℝ) (j : ℕ) : ℝ := min ((2 : ℝ) ^ j) P

/-- A prefix of scaled length `p` admits a parent of length at most
`max 1 (2*p)`, including a clipped terminal parent. -/
theorem growing_parent_cover {l r P p : ℝ} (hr : 0 ≤ r) (hp : p ≤ P) :
    ∃ j : Fin (Nat.clog 2 ⌈max P 1⌉₊ + 1),
      Ioc l (l + r*p) ⊆ Ioc l (l + r*parentLength P j) ∧
      parentLength P j ≤ max 1 (2*p) := by
  obtain ⟨j, h₁, h₂⟩ := dyadic_parents_cover hp
  exact ⟨j, Ioc_subset_Ioc_right (add_le_add_left (mul_le_mul_of_nonneg_left h₁ hr) l), h₂⟩

/-- Apply the same marked rectangle event once and the inner Bernstein
bound once per oriented parent. This also gives a fixed-window event
by taking `Q = Unit` and the parent `(y - r*R, y + r*R]`. -/
theorem two_orientation_parents {Q : Type*} [Fintype Q]
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} (hn : 0 < n) (hlarge : 8 * M ≤ (n : ℝ) ^ 3) (K : ℕ)
    (l u : Q → ℝ) {y a b d x : ℝ} (hab : a ≤ b) (hb : 0 < b) (hx : 0 < x)
    (hlo : ∀ q, y - a ≤ l q) (hhi : ∀ q, u q ≤ y + a) (hle : ∀ q, l q ≤ u q) :
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal (12 / ((n : ℝ) + 1) ^ 4) +
        (2 * Fintype.card Q : ℕ) * ENNReal.ofReal (Real.exp (-x)))
      (fun row => EligibleCounts (observationLaw μ id) row (20 * Real.log ((n : ℝ) + 1)) ∧
        ∀ (upper : Bool) q,
          innerCount upper (Ioc (l q) (u q)) (partnerBand upper y b d) b K row ≤
            2 * (n * (3 * M * (u q - l q)) * K) + 3 * (b ^ 2)⁻¹ * x) := by
  have h := compact_peeling_events μ hJ hμ hM₀ hM hn hlarge K
    (fun q : Bool × Q => q.1) (fun q => l q.2) (fun q => u q.2) (D := d) hab hb hx
    (fun q => hlo q.2) (fun q => hhi q.2) (fun q => hle q.2)
  rw [Fintype.card_prod, Fintype.card_bool] at h
  exact h.mono le_rfl (fun _ hrow => ⟨hrow.1, fun upper q => hrow.2 (upper,q)⟩)

/-- On the common count event the concrete growing cutoff can be used at
any real prefix, with an inner count proportional to `max 1 (2*p)`. -/
theorem growing_inner_budget {n K : ℕ} (row : Sample n)
    {y b d x M l r P p : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) (hp : p ≤ P)
    (upper : Bool)
    (hcount : ∀ j : Fin (Nat.clog 2 ⌈max P 1⌉₊ + 1),
      innerCount upper (Ioc l (l + r*parentLength P j)) (partnerBand upper y b d) b K row ≤
        2 * (n * (3*M*(l + r*parentLength P j - l)) * K) + 3 * (b^2)⁻¹ * x) :
    ∃ j : Fin (Nat.clog 2 ⌈max P 1⌉₊ + 1),
      Ioc l (l+r*p) ⊆ Ioc l (l+r*parentLength P j) ∧
      innerCount upper (Ioc l (l+r*parentLength P j)) (partnerBand upper y b d) b K row ≤
        2 * (n * (3*M*(r*max 1 (2*p))) * K) + 3 * (b^2)⁻¹ * x := by
  obtain ⟨j, hj, hlen⟩ := growing_parent_cover (l := l) hr hp
  refine ⟨j, hj, (hcount j).trans ?_⟩
  rw [add_sub_cancel_left]
  gcongr

/-- The single fixed window uses its actual length `2*r*R` in both
weighted Bernstein bounds. -/
theorem fixed_parent_event (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} (hn : 0 < n) (hlarge : 8*M ≤ (n : ℝ)^3) (K : ℕ)
    {y r R a b d x : ℝ} (hrR₀ : 0 ≤ r*R) (hrR : r*R ≤ a)
    (hab : a ≤ b) (hb : 0 < b) (hx : 0 < x) :
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal (12 / ((n : ℝ)+1)^4) + 2 * ENNReal.ofReal (Real.exp (-x)))
      (fun row => EligibleCounts (observationLaw μ id) row (20*Real.log ((n : ℝ)+1)) ∧
        ∀ upper, innerCount upper (Ioc (y-r*R) (y+r*R)) (partnerBand upper y b d) b K row ≤
          2 * (n * (3*M*(2*r*R)) * K) + 3 * (b^2)⁻¹ * x) := by
  have h := two_orientation_parents (Q := Unit) μ hJ hμ hM₀ hM hn hlarge K
    (fun _ => y-r*R) (fun _ => y+r*R) (y := y) (d := d) hab hb hx
    (fun _ => by dsimp; linarith) (fun _ => by dsimp; linarith) (fun _ => by dsimp; linarith)
  simp only [Fintype.card_unit, mul_one, Nat.cast_ofNat] at h
  refine h.mono le_rfl (fun _ hrow => ⟨hrow.1, fun upper => ?_⟩)
  simpa only [show y+r*R-(y-r*R) = 2*r*R by ring] using hrow.2 upper ()

/-- All growing-prefix parents are sampled on a common measurable event.
The final parent clips at the deterministic terminal point. -/
theorem growing_parent_event (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} (hn : 0 < n) (hlarge : 8*M ≤ (n : ℝ)^3) (K : ℕ)
    {l y r P a b d x : ℝ} (hr : 0 ≤ r) (hP : 0 ≤ P) (hlo : y-a ≤ l)
    (hhi : l+r*P ≤ y+a) (hab : a ≤ b) (hb : 0 < b) (hx : 0 < x) :
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal (12 / ((n : ℝ)+1)^4) +
        (2 * (Nat.clog 2 ⌈max P 1⌉₊ + 1) : ℕ) * ENNReal.ofReal (Real.exp (-x)))
      (fun row => EligibleCounts (observationLaw μ id) row (20*Real.log ((n : ℝ)+1)) ∧
        ∀ (upper : Bool) (j : Fin (Nat.clog 2 ⌈max P 1⌉₊ + 1)),
          innerCount upper (Ioc l (l+r*parentLength P j)) (partnerBand upper y b d) b K row ≤
            2 * (n * (3*M*(r*parentLength P j)) * K) + 3 * (b^2)⁻¹ * x) := by
  have h := two_orientation_parents (Q := Fin (Nat.clog 2 ⌈max P 1⌉₊ + 1))
    μ hJ hμ hM₀ hM hn hlarge K (fun _ => l) (fun j => l+r*parentLength P j)
    (d := d) hab hb hx (fun _ => hlo)
    (fun j => (add_le_add_left
      (mul_le_mul_of_nonneg_left (min_le_right ((2 : ℝ)^j.val) P) hr) l).trans hhi)
    (fun j => le_add_of_nonneg_right (mul_nonneg hr (le_min (by positivity) hP)))
  simp only [Fintype.card_fin, add_sub_cancel_left] at h
  exact h

#print axioms growing_parent_cover
#print axioms two_orientation_parents
#print axioms growing_inner_budget
#print axioms fixed_parent_event
#print axioms growing_parent_event

end
end GW.LEANPEEL2
