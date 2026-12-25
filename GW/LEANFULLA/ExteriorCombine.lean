import GW.LEANFULLA.ExteriorBands
import GW.LEANHALV2.Exterior

/-! Combine the two centered bands before bounding their signed mean. -/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANFBALL LEANFBALL2 LEANPEEL LEANPEEL2 LEANTERM FG_GWC4 LEANBRK
open private cellScore_exterior_eq from GW.LEANHALV2.Exterior

private theorem exterior_partner_ball (upper : Bool) {z b D : ℝ} (hb : 0 ≤ b) {k : ℕ} {v : ℝ}
    (hv : v ∈ partnerBand upper z b D k) : |v-z| ≤ D := by
  have hl := hb.trans (FG_GWC2.le_dyad hb k)
  cases upper
  · change v-z ∈ Ico (FG_GWC2.dyad b k) _ ∩ Iio D at hv
    rw [abs_of_nonneg (hl.trans hv.1.1)]
    exact hv.2.le
  · change z-v ∈ Ico (FG_GWC2.dyad b k) _ ∩ Iio D at hv
    rw [abs_sub_comm, abs_of_nonneg (hl.trans hv.1.1)]
    exact hv.2.le

private theorem mixed_one_band_centered_lower {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} {cells : CellSample n} {row : LEANG1.Sample n} (hrow : reduce ∘ row = cells)
    {y Δ c a B m : ℝ} (hrect : RectangleCounts μ cells)
    (hΔ : 0 < Δ) (hm : 0 ≤ m) (hbuf : 8*(2*Δ+m) ≤ a)
    {F : ℝ → ℝ} (hF : Monotone F) (hball : ∀ v, |v-y| ≤ B → |F v-v| ≤ m)
    (upper : Bool) (N : ℕ) :
    let U := 20 * Real.log ((n:ℝ)+1)
    n * (∑ k : Fin N, ∫ o, cellScore upper (preliminaryPrefix y Δ c)
      (partnerBand upper y a B k) F (comparisonLevel y Δ) o ∂exteriorLaw μ) -
      (11*Real.sqrt (U*m*n*(10*M*Δ)/a)+18*U/a) ≤
    ∑ k : Fin N, ∑ i, cellScore upper (preliminaryPrefix y Δ c)
      (partnerBand upper y a B k) F (comparisonLevel y Δ) (row i) := by
  intro U
  let P := exteriorLaw μ
  let f (k : ℕ) := cellScore upper (preliminaryPrefix y Δ c)
    (partnerBand upper y a B k) F (comparisonLevel y Δ)
  have ha : 0 ≤ a := by linarith
  have hside :
      (∀ k, partnerBand upper y a B k ⊆ Icc (y+a*2^k) (y+2*(a*2^k))) ∨
      (∀ k, partnerBand upper y a B k ⊆ Icc (y-2*(a*2^k)) (y-a*2^k)) := by
    cases upper
    · exact Or.inl (partnerBand_side false y a B)
    · exact Or.inr (partnerBand_side true y a B)
  have hc := mixed_preliminary_centered_dyadic hJ hbase hM hJM hrow
    (c := c) hrect hΔ hm hbuf upper (partnerBand upper y a B)
    (partnerBand_ordConnected upper y a B) N hside hF
    (fun k _ v hv => hball v (exterior_partner_ball upper ha hv))
  change ∑ k ∈ Finset.range N, |LEANEMP.centeredCount P row (f k)| ≤ _ at hc
  rw [← Fin.sum_univ_eq_sum_range] at hc
  have hs := (Finset.abs_sum_le_sum_abs (s := Finset.univ)
    (f := fun k : Fin N => LEANEMP.centeredCount P row (f k))).trans hc
  unfold LEANEMP.centeredCount at hs
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  linarith only [neg_le_of_abs_le hs]

/-- Concrete partition and centered summation for the halving prefix.
The near and coarse annuli have separate fit envelopes. Their means
enter as one signed lower bound, with a separate cost for far partners. -/
theorem mixed_fittedExterior_lower_of_dyadic_budgets
    {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} {cells : CellSample n} {row : LEANG1.Sample n} (hrow : reduce ∘ row = cells)
    {F : ℝ → ℝ} (hF : Monotone F) {y Δ c b d D coarse Pop Far : ℝ}
    (hrect : RectangleCounts μ cells)
    (hΔ : 0 < Δ) (hcoarse₀ : 0 ≤ coarse) (hb : 24*Δ ≤ b)
    (hbd : b ≤ d) (hdD : d ≤ D) (hbuf : 8*(2*Δ+coarse) ≤ d)
    (hlocal : ∀ v, |v-y| ≤ d → |F v-v| ≤ Δ)
    (hcoarse : ∀ v, |v-y| ≤ D → |F v-v| ≤ coarse)
    (K H : ℕ) (hK : d ≤ FG_GWC2.dyad b K) (hH : D ≤ FG_GWC2.dyad d H) :
    let U := 20 * Real.log ((n:ℝ)+1)
    let P := exteriorLaw μ
    let S := preliminaryPrefix y Δ c
    let w := comparisonLevel y Δ
    let means (upper : Bool) :=
      (∑ j : Fin K, ∫ o, cellScore upper S (partnerBand upper y b d j) F w o ∂P) +
        (∑ j : Fin H, ∫ o, cellScore upper S (partnerBand upper y d D j) F w o ∂P)
    let remote (upper : Bool) := ∑ i, cellScore upper S (exterior upper y D) F w (row i)
    let nearCost := 11*Real.sqrt (U*Δ*n*(10*M*Δ)/b)+18*U/b
    let coarseCost := 11*Real.sqrt (U*coarse*n*(10*M*Δ)/d)+18*U/d
    (-Pop ≤ n*(means false + means true)) →
    (-Far ≤ remote false + remote true) →
    -(Pop + Far + 2*nearCost + 2*coarseCost) ≤ fittedExterior row F y Δ b c := by
  intro U P S w means remote nearCost coarseCost hPop hFar
  have hb₀ : 0 ≤ b := by linarith
  have hb₁ : 10*Δ ≤ b := by linarith
  have hband (upper : Bool) :
      n*means upper - (nearCost+coarseCost) + remote upper ≤
        ∑ i, cellScore upper S (exterior upper y b) F w (row i) := by
    have hnear := mixed_one_band_centered_lower hJ hbase hM hJM hrow hrect
      (c := c) hΔ hΔ.le (show 8*(2*Δ+Δ) ≤ b by linarith) hF hlocal upper K
    have hmid := mixed_one_band_centered_lower hJ hbase hM hJM hrow hrect
      (c := c) hΔ hcoarse₀ hbuf hF hcoarse upper H
    change n*(∑ j : Fin K, ∫ o, cellScore upper S (partnerBand upper y b d j) F w o ∂P) -
      nearCost ≤ _ at hnear
    change n*(∑ j : Fin H, ∫ o, cellScore upper S (partnerBand upper y d D j) F w o ∂P) -
      coarseCost ≤ _ at hmid
    simp_rw [exterior_cell_partition upper S F w hb₀ hbd hdD K H hK hH, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
    unfold means remote
    linarith only [hnear,hmid]
  rw [fittedExterior_eq_cells row F hΔ hb₁, Finset.sum_add_distrib]
  change _ ≤ (∑ i, cellScore false S (Ici (y+b)) F w (row i)) +
    (∑ i, cellScore true S (Iic (y-b)) F w (row i))
  simp_rw [show ∀ o, cellScore false S (Ici (y+b)) F w o =
      cellScore false S (exterior false y b) F w o from fun o => cellScore_exterior_eq false S F w y b o,
    show ∀ o, cellScore true S (Iic (y-b)) F w o =
      cellScore true S (exterior true y b) F w o from fun o => cellScore_exterior_eq true S F w y b o]
  linarith only [hPop,hFar,hband false,hband true]


#print axioms mixed_fittedExterior_lower_of_dyadic_budgets

end GW.LEANFULLA
