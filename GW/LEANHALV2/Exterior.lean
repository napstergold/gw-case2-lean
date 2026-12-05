import GW.LEANFBALL2.Centered
import GW.LEANPEEL2.Exterior
import GW.LEANTERM.PreliminaryScale

/-! The two different fit envelopes are used before adding the population
terms, preserving cancellation across the retained annuli. -/

open Filter MeasureTheory Set
open scoped BigOperators

namespace GW.LEANHALV2

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANFBALL2 LEANPEEL LEANPEEL2 LEANTERM FG_GWC4 LEANBRK

noncomputable section

private theorem cellScore_exterior_eq (upper : Bool) (S : Set ℝ) (F w : ℝ → ℝ)
    (y b : ℝ) (o : Observation) :
    cellScore upper S (if upper then Iic (y-b) else Ici (y+b)) F w o =
      cellScore upper S (exterior upper y b) F w o := by
  unfold cellScore
  congr 1
  ext u
  simp only [eligible, mem_setOf_eq, mem_prod]
  have hp := visitPair_mem_Ioo u.1
  cases upper <;> simp [LEANPEEL2.exterior, visits_false, visits_true, hp.1.1, hp.2.2]

private theorem partner_ball (upper : Bool) {z b D : ℝ} (hb : 0 ≤ b) {k : ℕ} {v : ℝ}
    (hv : v ∈ partnerBand upper z b D k) : |v-z| ≤ D := by
  have hl := hb.trans (FG_GWC2.le_dyad hb k)
  cases upper
  · change v-z ∈ Ico (FG_GWC2.dyad b k) _ ∩ Iio D at hv
    rw [abs_of_nonneg (hl.trans hv.1.1)]
    exact hv.2.le
  · change z-v ∈ Ico (FG_GWC2.dyad b k) _ ∩ Iio D at hv
    rw [abs_sub_comm, abs_of_nonneg (hl.trans hv.1.1)]
    exact hv.2.le

private theorem one_band_centered_lower (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} {row : Sample n} {y Δ c U a B m : ℝ} (hU : 0 ≤ U)
    (hrect : RectangleCounts (observationLaw μ id) row U)
    (hΔ : 0 < Δ) (hm : 0 ≤ m) (hbuf : 8*(2*Δ+m) ≤ a)
    {F : ℝ → ℝ} (hF : Monotone F) (hball : ∀ v, |v-y| ≤ B → |F v-v| ≤ m)
    (upper : Bool) (N : ℕ) :
    n * (∑ k : Fin N, ∫ o, cellScore upper (preliminaryPrefix y Δ c)
      (partnerBand upper y a B k) F (comparisonLevel y Δ) o ∂observationLaw μ id) -
      (11*Real.sqrt (U*m*n*(10*M*Δ)/a)+18*U/a) ≤
    ∑ k : Fin N, ∑ i, cellScore upper (preliminaryPrefix y Δ c)
      (partnerBand upper y a B k) F (comparisonLevel y Δ) (row i) := by
  let P := observationLaw μ id
  let f (k : ℕ) := cellScore upper (preliminaryPrefix y Δ c)
    (partnerBand upper y a B k) F (comparisonLevel y Δ)
  have ha : 0 ≤ a := by linarith
  have hside :
      (∀ k, partnerBand upper y a B k ⊆ Icc (y+a*2^k) (y+2*(a*2^k))) ∨
      (∀ k, partnerBand upper y a B k ⊆ Icc (y-2*(a*2^k)) (y-a*2^k)) := by
    cases upper
    · exact Or.inl (partnerBand_side false y a B)
    · exact Or.inr (partnerBand_side true y a B)
  have hrect' : EligibleCounts P row U := fun upper X Y hX hY =>
    eligible_count_of_rectangles P row hrect upper hX hY
  have hc := preliminary_centered_dyadic μ hJ hμ hM hJM (c := c) hU hrect' hΔ hm hbuf upper
    (partnerBand upper y a B) (partnerBand_ordConnected upper y a B) N hside hF
    (fun k _ v hv => hball v (partner_ball upper ha hv))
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
theorem fittedExterior_lower_of_dyadic_budgets
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} {row : Sample n} {F : ℝ → ℝ} (hF : Monotone F)
    {y Δ c U b d D coarse Pop Far : ℝ} (hU : 0 ≤ U)
    (hrect : RectangleCounts (observationLaw μ id) row U)
    (hΔ : 0 < Δ) (hcoarse₀ : 0 ≤ coarse) (hb : 24*Δ ≤ b)
    (hbd : b ≤ d) (hdD : d ≤ D) (hbuf : 8*(2*Δ+coarse) ≤ d)
    (hlocal : ∀ v, |v-y| ≤ d → |F v-v| ≤ Δ)
    (hcoarse : ∀ v, |v-y| ≤ D → |F v-v| ≤ coarse)
    (K H : ℕ) (hK : d ≤ FG_GWC2.dyad b K) (hH : D ≤ FG_GWC2.dyad d H) :
    let P := observationLaw μ id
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
  intro P S w means remote nearCost coarseCost hPop hFar
  have hb₀ : 0 ≤ b := by linarith
  have hb₁ : 10*Δ ≤ b := by linarith
  have hband (upper : Bool) :
      n*means upper - (nearCost+coarseCost) + remote upper ≤
        ∑ i, cellScore upper S (exterior upper y b) F w (row i) := by
    have hnear := one_band_centered_lower μ hJ hμ hM hJM hU hrect
      (c := c) hΔ hΔ.le (show 8*(2*Δ+Δ) ≤ b by linarith) hF hlocal upper K
    have hmid := one_band_centered_lower μ hJ hμ hM hJM hU hrect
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

/-- The same deterministic dyadic depths cover every eligible halving
annulus. The stronger buffers pay for freezing a test at any real cut. -/
theorem eventual_preliminary_band_geometry {r D : ℝ} (hr : 0 < r)
    (hD : 0 < D) (hD₁ : D ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ Δ ∈ Ioc 0 (coarseRadius n),
      let b := Δ*Real.log n^(2/5:ℝ)
      let d := halvingBuffer r n
      32*Δ ≤ b ∧ b ≤ d ∧ d ≤ D ∧ 8*(3*Δ+coarseRadius n) ≤ d ∧
        d ≤ FG_GWC2.dyad b (bandCount b) ∧ D ≤ FG_GWC2.dyad d (bandCount d) := by
  have hpow : 0 < (2/5:ℝ) := by norm_num
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlarge := ((tendsto_rpow_atTop hpow).comp hlog).eventually_ge_atTop 32
  filter_upwards [eventually_gt_atTop (0:ℕ), eventual_terminal_buffers hr hD hpow, hlarge] with
    n hn hbuf hlarge Δ hΔ
  let b := Δ*Real.log n^(2/5:ℝ)
  let d := halvingBuffer r n
  have hcoarse : 0 < coarseRadius n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  obtain ⟨_,hbd,hdD,_⟩ := hbuf Δ hΔ
  have hLarge (s : ℝ) (hs : 0 ≤ s) : 32*s ≤ s*Real.log n^(2/5:ℝ) := by
    simpa only [mul_comm s] using mul_le_mul_of_nonneg_left hlarge hs
  have hb : 0 < b := (mul_pos (by norm_num : 0 < (32:ℝ)) hΔ.1).trans_le (hLarge Δ hΔ.1.le)
  have hd : 0 < d := hb.trans_le hbd
  have hc := (hLarge _ hcoarse.le).trans (hbuf _ ⟨hcoarse,le_rfl⟩).2.1
  have hcover (s : ℝ) (hs : 0 < s) : 1 < FG_GWC2.dyad s (bandCount s) := by
    simpa only [FG_GWC2.dyad, mul_comm s] using bandCount_covers hs
  exact ⟨hLarge _ hΔ.1.le,hbd,hdD,by linarith [hΔ.2,hc],
    (hdD.trans hD₁).trans (hcover _ hb).le,hD₁.trans (hcover _ hd).le⟩

#print axioms fittedExterior_lower_of_dyadic_budgets
#print axioms eventual_preliminary_band_geometry

end
end GW.LEANHALV2
