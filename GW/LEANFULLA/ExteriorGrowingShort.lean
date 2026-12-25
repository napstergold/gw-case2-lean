import GW.LEANFULLA.ExteriorGrowing
import GW.LEANFULLA.ExteriorBandGeometry
import GW.LEANFULLA.RetainedSeparation
import GW.LEANFULLA.Brackets
import GW.LEANUNIF.Oracle

/-! The correction for discarded short marks on the growing prefixes. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFULLB
open LEANUNIF (crossingParent crossing_parent_geometry)
open private integrable_of_abs_le from GW.LEANFULLA.InformationPairing

def mixedShortPrefix {n : ℕ} (s : CellSample n) (l c y b : ℝ) : ℝ :=
  ∑ i, (exteriorMiddleRegion false (Ioc l c) (Ioo (y-b) (y+b))).indicator (fun _ => 1) (s i)

/-- One parent count dominates all its short-prefix counts. Only the
first endpoint of a discarded middle mark contributes to a prefix. -/
theorem mixed_short_prefix_parent {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ p ∈ LEANG1.orderedTriangle 0 1, J p ≤ M)
    (n : ℕ) {l u y b : ℝ} (hlu : l ≤ u) (hb : 0 ≤ b) (hl : y-b ≤ l) :
    ∃ V : CellSample n → ℝ, Measurable V ∧
      (∫⁻ s, ENNReal.ofReal (V s) ∂cellSampleLaw μ n) ≤
        ENNReal.ofReal (8*(n:ℝ)*M*(u-l)*b^2) ∧
      ∀ s c, (∀ j, s j ∈ legalCells) → c ≤ u → mixedShortPrefix s l c y b ≤ V s := by
  classical
  let a := (l+u)/2
  let h := (u-l)/4
  let V (s : CellSample n) := ∑ j, shortGapWeight a h (2*b) (s j)
  have hV : Measurable V := Finset.measurable_sum _ fun i _ =>
    (measurable_shortGapWeight a h (2*b)).comp (measurable_pi_apply i)
  have hVI : Integrable V (cellSampleLaw μ n) := by
    apply integrable_finset_sum _ fun i _ => ?_
    exact integrable_of_abs_le (M := 1)
      ((measurable_shortGapWeight a h (2*b)).comp (measurable_pi_apply i))
      (ae_of_all _ fun s => by
        obtain ⟨h₀,h₁⟩ := shortGapWeight_bounds a h (2*b) (s i)
        simpa only [abs_of_nonneg h₀] using h₁)
  have hV₀ s : 0 ≤ V s := Finset.sum_nonneg fun i _ => (shortGapWeight_bounds a h (2*b) (s i)).1
  refine ⟨V,hV,?_,?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hVI (ae_of_all _ hV₀)]
    refine ENNReal.ofReal_le_ofReal ((mixed_short_gap_expected_count hμ
      (div_nonneg (sub_nonneg.mpr hlu) (by norm_num : (0:ℝ) ≤ 4)) (mul_nonneg (by norm_num) hb) hM hcap n).trans_eq ?_)
    dsimp [h]
    ring
  · intro s c hs hc
    unfold mixedShortPrefix
    apply Finset.sum_le_sum
    intro j _
    let R := exteriorMiddleRegion false (Ioc l c) (Ioo (y-b) (y+b))
    change R.indicator (fun _ => (1:ℝ)) (s j) ≤ _
    by_cases hj : s j ∈ R
    · rw [indicator_of_mem hj]
      have hlegal := hs j
      generalize s j = cell at hj hlegal ⊢
      rcases cell with t | p | t
      · have hh := hj.1.1
        simp [taggedCell] at hh
      · have hp : p ∈ LEANG1.orderedTriangle 0 1 := hlegal
        have h₁ : p.1 ∈ Ioc l c := hj.1.2
        have h₂ : p.2 ∈ Ioo (y-b) (y+b) := hj.2
        have he : a-2*h = l ∧ a+2*h = u := ⟨by dsimp [a,h]; ring, by dsimp [a,h]; ring⟩
        have hgap : p.2 - p.1 ∈ Icc 0 (2*b) :=
          ⟨sub_nonneg.mpr hp.2.2.le, by linarith only [hl,h₁.1,h₂.2]⟩
        have hm : p ∈ retainedWindow a h 0 (2*b) :=
          ⟨hgap, Or.inl (by rw [he.1,he.2]; exact ⟨h₁.1,h₁.2.trans hc⟩)⟩
        simp [shortGapWeight, hm]
      · have hh := hj.1.1
        simp [taggedCell] at hh
    · rw [indicator_of_not_mem hj]
      exact (shortGapWeight_bounds a h (2*b) (s j)).1

/-- The short count can use the same quadratic allocation as the
exterior errors. Its summed probability budget is of order
`n * r * b^2` for a fixed initial length and allocation. -/
theorem mixed_short_prefix_growing {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ p ∈ LEANG1.orderedTriangle 0 1, J p ≤ M)
    (n : ℕ) {a l P y b r τ : ℝ} (ha : 1 ≤ a) (hP : 0 ≤ P) (hr : 0 < r)
    (hb : 0 ≤ b) (hl : y-b ≤ l) (hτ : 0 < τ) :
    LEANG3.Except (cellSampleLaw μ n) (ENNReal.ofReal (32*(n:ℝ)*M*r*b^2/(τ*a)))
      (fun s => (∀ j, s j ∈ legalCells) →
        ∀ p ∈ Icc a P, mixedShortPrefix s l (l+r*p) y b < τ*p^2) := by
  let u := crossingParent l r a P
  have hgeo (j : ℕ) := crossing_parent_geometry (l := l) hr ha hP j
  have hex (j : ℕ) := mixed_short_prefix_parent hμ hM hcap n (hgeo j).1 hb hl
  choose V hV hmean hdom using hex
  let δ := 16*(n:ℝ)*M*r*b^2
  have hmean' (j : ℕ) : (∫⁻ s, ENNReal.ofReal (V j s) ∂cellSampleLaw μ n) ≤
      ENNReal.ofReal (δ*(a*(2:ℝ)^j)) := by
    have hlen := (div_le_iff₀ hr).mp (hgeo j).2.2.1
    refine (hmean j).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ 8*(n:ℝ)*M*(2*(a*(2:ℝ)^j)*r)*b^2 := by gcongr
      _ = _ := by dsimp [δ]; ring
  have hev := mixed_exterior_all_prefixes (a := a) (A := P) (τ := τ) (θ := 0)
    (cellSampleLaw μ n) ha (show 0 ≤ δ by dsimp [δ]; positivity) hτ V hV hmean'
    (fun s (_ : Unit) => ∀ j, s j ∈ legalCells)
    (fun s _ p => mixedShortPrefix s l (l+r*p) y b)
  refine (hev ?_).mono (ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp [δ]; ring))) ?_
  · intro j s _ hs p hp
    have hs₀ : 0 ≤ mixedShortPrefix s l (l+r*p) y b :=
      Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
    rw [abs_of_nonneg hs₀, zero_mul, add_zero]
    exact hdom j s (l+r*p) hs ((hgeo j).2.2.2 p hp.2)
  · intro s hs hlegal p hp
    have hh := hs () hlegal p hp
    simp only [zero_mul, add_zero] at hh
    exact (le_abs_self _).trans_lt hh

#print axioms mixed_short_prefix_parent
#print axioms mixed_short_prefix_growing

end GW.LEANFULLA
