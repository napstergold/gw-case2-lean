import GW.LEANFULLA.Rectangles
import GW.LEANFULLA.WeakScore
import GW.LEANANCH.ScoreRate

/-! The rectangle exception bounds the centered score of every fit on the
mixed sample, including at jumps of the interpolation. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Classical Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANK1B

open private law_le_cellBase from GW.LEANFULLA.Rectangles
open private fitted_threshold_interval from GW.LEANC3.Score
open private dividedDifference_bound dividedDifference_lipschitz dividedDifference_measurable
  from GW.LEANK1B.WeakScore

def lowerLevel (F : ℝ → ℝ) : Cell → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (F ∘ Prod.fst) F)

def upperLevel (F : ℝ → ℝ) : Cell → ℝ :=
  Sum.elim F (Sum.elim (F ∘ Prod.snd) (fun _ => 1))

private theorem measurable_lowerLevel {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable (lowerLevel F) := measurable_const.sumElim ((hF.comp measurable_fst).sumElim hF)

private theorem measurable_upperLevel {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable (upperLevel F) := hF.sumElim ((hF.comp measurable_snd).sumElim measurable_const)

private theorem score_eq_levels (D : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (c : Cell) :
    weakScore D F c = D (lowerLevel F c) (upperLevel F c) := by
  rcases c with x | (⟨x,y⟩ | y) <;> rfl

private theorem mixed_fitted_rectangle {F : ℝ → ℝ} (hF : Monotone F)
    (i : Fin 3) (t u : ℝ) :
    ∃ R : LEANEMP2.TaggedRectangle 3, ∀ c ∈ legalCells,
      taggedCell c ∈ R.event ↔
        (taggedCell c).1 = i ∧ t ≤ lowerLevel F c ∧ u ≤ upperLevel F c := by
  let L (x : ℝ) := if i = 0 then 0 else F x
  let U (x : ℝ) := if i = 2 then 1 else F x
  have hL : Monotone L := by
    intro x y hxy
    simp only [L]
    split <;> first | exact le_rfl | exact hF hxy
  have hU : Monotone U := by
    intro x y hxy
    simp only [U]
    split <;> first | exact le_rfl | exact hF hxy
  obtain ⟨a,ha,hain,haeq⟩ := fitted_threshold_interval hL t
  obtain ⟨b,hb,hbin,hbeq⟩ := fitted_threshold_interval hU u
  let A := {x ∈ Icc a 1 | t ≤ L x}
  let B := {x ∈ Icc b 1 | u ≤ U x}
  have hA : MeasurableSet A := measurableSet_Icc.inter (measurableSet_le measurable_const hL.measurable)
  have hB : MeasurableSet B := measurableSet_Icc.inter (measurableSet_le measurable_const hU.measurable)
  have hone : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨⟨i,a,1,b,1,ha,hone,hb,hone,A ×ˢ B,hA.prod hB,
    Set.prod_mono hain hbin, Set.prod_mono (fun _ h => h.1) (fun _ h => h.1)⟩, ?_⟩
  intro c hc
  change ((taggedCell c).1 = i ∧ (taggedCell c).2.1 ∈ A ∧ (taggedCell c).2.2 ∈ B) ↔ _
  rw [and_congr_right_iff]
  intro hmark
  have hcoords : (taggedCell c).2.1 ∈ Ioo (0 : ℝ) 1 ∧
      (taggedCell c).2.2 ∈ Ioo (0 : ℝ) 1 := by
    rcases c with x | (⟨x,y⟩ | y)
    · exact ⟨hc,hc⟩
    · have h : (x,y) ∈ LEANG1.orderedTriangle 0 1 := hc
      exact ⟨h.1,h.2.1⟩
    · exact ⟨hc,hc⟩
  have hlevels : L (taggedCell c).2.1 = lowerLevel F c ∧
      U (taggedCell c).2.2 = upperLevel F c := by
    subst i
    rcases c with x | (⟨x,y⟩ | y) <;>
      simp [L,U,taggedCell,lowerLevel,upperLevel, Function.comp_def]
  exact and_congr ((haeq _ hcoords.1).symm.trans (by rw [hlevels.1]))
    ((hbeq _ hcoords.2).symm.trans (by rw [hlevels.2]))

/-- For legal occupied cells, a joint fitted threshold splits into three
marked rectangles. The same argument covers tail thresholds 0 and 1. -/
theorem mixed_fitted_joint_discrepancy {F : ℝ → ℝ} (hF : Monotone F)
    (μ ν : Measure Cell) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ c ∂μ, c ∈ legalCells) (hν : ∀ᵐ c ∂ν, c ∈ legalCells)
    {B : ℝ} (hrect : ∀ R : LEANEMP2.TaggedRectangle 3,
      |μ.real (taggedCell ⁻¹' R.event) - ν.real (taggedCell ⁻¹' R.event)| ≤ B)
    (t u : ℝ) :
    |μ.real {c | t ≤ lowerLevel F c ∧ u ≤ upperLevel F c} -
      ν.real {c | t ≤ lowerLevel F c ∧ u ≤ upperLevel F c}| ≤ 3 * B := by
  let E (i : Fin 3) :=
    {c : Cell | (taggedCell c).1 = i ∧ t ≤ lowerLevel F c ∧ u ≤ upperLevel F c}
  have hE (i : Fin 3) : MeasurableSet (E i) :=
    ((measurable_fst.comp measurable_taggedCell) (measurableSet_singleton i)).inter
      ((measurableSet_le measurable_const (measurable_lowerLevel hF.measurable)).inter
        (measurableSet_le measurable_const (measurable_upperLevel hF.measurable)))
  have hdis : Pairwise (Disjoint on E) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun c hi hj => hij (hi.1.symm.trans hj.1)
  have hsum : (⋃ i, E i) = {c | t ≤ lowerLevel F c ∧ u ≤ upperLevel F c} := by
    ext c
    simp only [mem_iUnion, E, mem_setOf_eq]
    exact ⟨fun ⟨_,h⟩ => h.2, fun h => ⟨(taggedCell c).1,rfl,h⟩⟩
  rw [← hsum, measureReal_iUnion_fintype hdis hE, measureReal_iUnion_fintype hdis hE,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin 3, |μ.real (E i) - ν.real (E i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, B := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨R,hR⟩ := mixed_fitted_rectangle hF i t u
      have he (κ : Measure Cell) (hk : ∀ᵐ c ∂κ, c ∈ legalCells) :
          κ.real (taggedCell ⁻¹' R.event) = κ.real (E i) :=
        measureReal_congr (hk.mono fun c hc => propext (hR c hc))
      rw [← he μ hμ, ← he ν hν]
      exact hrect R
    _ = 3 * B := by simp

local instance {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] : MeasurableSingletonClass (α ⊕ β) where
  measurableSet_singleton := by
    intro c
    rcases c with a | b
    · simpa only [Set.image_singleton] using
        (show MeasurableSet ((Sum.inl : α → α ⊕ β) '' {a}) from (measurableSet_singleton a).inl_image)
    · simpa only [Set.image_singleton] using
        (show MeasurableSet ((Sum.inr : β → α ⊕ β) '' {b}) from (measurableSet_singleton b).inr_image)

private def empirical {n : ℕ} (row : CellSample n) : Measure Cell :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (row i)

private instance {n : ℕ} (row : CellSample n) : IsFiniteMeasure (empirical row) := by
  unfold empirical
  constructor
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply,
    Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  by_cases h : n = 0
  · simp [h]
  · rw [ENNReal.inv_mul_cancel (by exact_mod_cast h) (by simp)]
    exact ENNReal.one_lt_top

private theorem empirical_integral {n : ℕ} (row : CellSample n) (f : Cell → ℝ) :
    (∫ c, f c ∂empirical row) = (∑ i, f (row i)) / n := by
  rw [empirical, integral_smul_measure, integral_finset_sum_measure]
  · simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  · intro i _
    exact integrable_dirac

private theorem empirical_legal {n : ℕ} {row : CellSample n} (hl : ∀ i, row i ∈ legalCells) :
    ∀ᵐ c ∂empirical row, c ∈ legalCells := by
  unfold empirical
  apply Measure.ae_smul_measure
  rw [ae_iff]
  change (∑ i, Measure.dirac (row i)) legalCellsᶜ = 0
  rw [Measure.finset_sum_apply _ _ _]
  simp [hl]

private theorem empirical_rectangle (μ : Design) {n : ℕ} (hn : 0 < n)
    {row : CellSample n} {B : ℝ}
    (hcount : ∀ R : LEANEMP2.TaggedRectangle 3,
      |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (taggedCell (row i))) -
        n * ((cellLaw μ).map taggedCell).real R.event| ≤ n * B)
    (R : LEANEMP2.TaggedRectangle 3) :
    |(empirical row).real (taggedCell ⁻¹' R.event) -
        (cellLaw μ).real (taggedCell ⁻¹' R.event)| ≤ B := by
  let S := taggedCell ⁻¹' R.event
  have hR : MeasurableSet R.event := (measurableSet_singleton _).prod R.measurable_region
  have hS : MeasurableSet S := measurable_taggedCell hR
  have he : (empirical row).real S =
      (∑ i, R.event.indicator (fun _ => (1 : ℝ)) (taggedCell (row i))) / n := by
    have h := empirical_integral row (S.indicator (fun _ => (1 : ℝ)))
    rwa [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one] at h
  have hp : ((cellLaw μ).map taggedCell).real R.event = (cellLaw μ).real S := by
    simp only [Measure.real, Measure.map_apply measurable_taggedCell hR, S]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change |(empirical row).real S - (cellLaw μ).real S| ≤ B
  rw [he, ← hp, div_sub' hn'.ne', abs_div, abs_of_pos hn']
  exact (div_le_iff₀ hn').mpr (by simpa only [mul_comm B] using hcount R)

set_option maxHeartbeats 650000 in
/-- The three rectangle bounds and visit-weighted fitting error give the
mixed weak-score estimate for each endpoint-vanishing smooth test. -/
theorem mixed_weak_score_on_rectangles_of_stationary (μ : Design) [IsFiniteMeasure (cellBase μ)]
    [IsProbabilityMeasure (cellLaw μ)] {n : ℕ} (hn : 2 ≤ n)
    {row : CellSample n} (hl : ∀ i, row i ∈ legalCells) (hrect : RectangleCounts μ row)
    {F φ : ℝ → ℝ} (hF : IsCDF F)
    (hφ : ContDiff ℝ 3 φ) (h₀ : φ 0 = 0) (h₁ : φ 1 = 0) {A : ℝ} (hA : 0 ≤ A)
    (hder : ∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv j φ x| ≤ A)
    (hzero : ∑ i, weakScore (dividedDifference (deriv φ)) F (row i) = 0) :
    |∫ c, (density F c - density id c) *
      weakScore (dividedDifference (deriv φ)) id c ∂cellBase μ| ≤
      2568 * A * ((n : ℝ) ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) +
        2 * A * (LEANFBALL.weightedErrorSq μ F).toReal := by
  let P := (cellLaw μ).map taggedCell
  let L := 20 * Real.log ((n : ℝ) + 1)
  let B := (2 * Real.sqrt ((n : ℝ) * L) + 5 * L) / n
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_map measurable_taggedCell.aemeasurable
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcount (R : LEANEMP2.TaggedRectangle 3) :
      |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (taggedCell (row i))) -
        n * P.real R.event| ≤ n * B := by
    have hp : P.real R.event ≤ 1 := measureReal_le_one
    have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hp hn₀.le).trans_eq (mul_one _)) hL)
    have he : (n : ℝ) * B = 2 * Real.sqrt ((n : ℝ) * L) + 5 * L := by
      dsimp only [B]
      field_simp
    rw [he]
    exact (hrect R).trans (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num)) _)
  have hν : ∀ᵐ c ∂cellLaw μ, c ∈ legalCells := ae_mono (law_le_cellBase μ) (ae_legalCells μ)
  let X := lowerLevel F
  let Y := upperLevel F
  have hv (x : ℝ) : F x ∈ Icc 0 1 :=
    ⟨le_of_tendsto hF.2.2.1 ((eventually_le_atBot x).mono fun _ hy => hF.1 hy),
      ge_of_tendsto hF.2.2.2 ((eventually_ge_atTop x).mono fun _ hy => hF.1 hy)⟩
  have hx (c : Cell) : X c ∈ Icc 0 1 := by
    rcases c with x | (⟨x,y⟩ | y)
    · exact left_mem_Icc.mpr zero_le_one
    · exact hv x
    · exact hv y
  have hy (c : Cell) : Y c ∈ Icc 0 1 := by
    rcases c with x | (⟨x,y⟩ | y)
    · exact hv x
    · exact hv y
    · exact right_mem_Icc.mpr zero_le_one
  have hxy := mixed_fitted_joint_discrepancy hF.1 (empirical row) (cellLaw μ)
    (empirical_legal hl) hν (empirical_rectangle μ (by omega) hcount)
  have h₀b : |(empirical row).real univ - (cellLaw μ).real univ| ≤ 3 * B := by
    have he : {c | 0 ≤ X c ∧ 0 ≤ Y c} = univ := by
      ext c
      simp [(hx c).1, (hy c).1]
    simpa only [← he] using hxy 0 0
  have hxb (t : ℝ) : |(empirical row).real {c | t ≤ X c} -
      (cellLaw μ).real {c | t ≤ X c}| ≤ 3 * B := by
    have he : {c | t ≤ X c ∧ 0 ≤ Y c} = {c | t ≤ X c} := by
      ext c
      simp [(hy c).1]
    simpa only [← he] using hxy t 0
  have hyb (u : ℝ) : |(empirical row).real {c | u ≤ Y c} -
      (cellLaw μ).real {c | u ≤ Y c}| ≤ 3 * B := by
    have he : {c | 0 ≤ X c ∧ u ≤ Y c} = {c | u ≤ Y c} := by
      ext c
      simp [(hx c).1]
    simpa only [← he] using hxy 0 u
  let g := iteratedDeriv 1 φ
  let g' := iteratedDeriv 2 φ
  let g'' := iteratedDeriv 3 φ
  have hg : Continuous g := hφ.continuous_iteratedDeriv 1 (by norm_num)
  have hg' : Continuous g' := hφ.continuous_iteratedDeriv 2 (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))
  have hg'' : Continuous g'' := hφ.continuous_iteratedDeriv 3 le_rfl
  have hd₀ (x : ℝ) : HasDerivAt φ (g x) x := by
    simpa only [g, iteratedDeriv_succ (n := 0), iteratedDeriv_zero] using
      (hφ.differentiable (by norm_num) x).hasDerivAt
  have hd₁ (x : ℝ) : HasDerivAt g (g' x) x := by
    simpa only [g, g', iteratedDeriv_succ (n := 1)] using
      (hφ.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
  have hd₂ (x : ℝ) : HasDerivAt g' (g'' x) x := by
    simpa only [g', g'', iteratedDeriv_succ (n := 2)] using
      (hφ.differentiable_iteratedDeriv 2 (by exact_mod_cast (show (2 : ℕ) < 3 by decide)) x).hasDerivAt
  have hLip (u : ℝ) (hu : u ∈ Icc 0 1) (v : ℝ) (hv : v ∈ Icc 0 1) :
      |g u - g v| ≤ A * |u - v| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hd₁ x).hasDerivWithinAt)
      (fun x hx => by simpa only [Real.norm_eq_abs] using hder 2 (by decide) x hx)
      (convex_Icc (0 : ℝ) 1) hv hu
  have h := LEANC3.divided_difference_of_threshold_rectangles (empirical row) (cellLaw μ)
    (measurable_lowerLevel hF.1.measurable) (measurable_upperLevel hF.1.measurable)
    hx hy hg hg' hg'' (fun x _ => hd₁ x) (fun x _ => hd₂ x) hA (by positivity : 0 ≤ 3 * B)
    (hder 1 (by decide)) (hder 2 (by decide)) (hder 3 le_rfl) h₀b hxb hyb (fun p => hxy p.1 p.2)
  simp_rw [← score_eq_levels, empirical_integral] at h
  have hzero' : ∑ i, weakScore (dividedDifference g) F (row i) = 0 := by
    simpa only [g, iteratedDeriv_succ (n := 0), iteratedDeriv_zero] using hzero
  have hw := mixed_weak_score_of_stationary_discrepancy μ hF hzero' h₀ h₁
    (fun _ hu _ hv => dividedDifference_secant hg (fun x _ => hd₀ x) hu hv)
    (dividedDifference_measurable hg)
    (fun _ hu _ hv => dividedDifference_bound (hder 1 (by decide)) hu hv)
    hA (fun _ hu _ hv _ hu' _ hv' => dividedDifference_lipschitz hg hA hLip hu hv hu' hv') h
  have hb : B ≤ 214 * ((n : ℝ) ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) :=
    LEANANCH.compact_rectangle_anchor_rate hn'
  simp only [g, iteratedDeriv_succ (n := 0), iteratedDeriv_zero] at hw
  refine hw.trans (add_le_add_right ?_ _)
  nlinarith only [mul_le_mul_of_nonneg_left hb hA]

/-- A smooth test gives zero score at a free maximum. -/
theorem mixed_smooth_sample_score_zero {n : ℕ} {row : CellSample n}
    {F φ : ℝ → ℝ} (hF : F ∈ maximizingFits reducedLikelihood row)
    (hl : ∀ i, row i ∈ legalCells) (hφ : ContDiff ℝ 3 φ) (h₀ : φ 0 = 0) (h₁ : φ 1 = 0)
    {A : ℝ} (hder : ∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv j φ x| ≤ A) :
    ∑ i, weakScore (dividedDifference (deriv φ)) F (row i) = 0 := by
  have hg : Continuous (deriv φ) := by
    simpa only [iteratedDeriv_succ (n := 0), iteratedDeriv_zero] using
      hφ.continuous_iteratedDeriv 1 (by norm_num)
  have hb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |deriv φ x| ≤ A := by
    simpa only [iteratedDeriv_succ (n := 0), iteratedDeriv_zero] using hder 1 (by decide) x hx
  exact mixed_sample_weak_score_zero hF hl hφ.continuous h₀ h₁
    (fun _ hu _ hv => dividedDifference_secant hg
      (fun x _ => (hφ.differentiable (by norm_num) x).hasDerivAt) hu hv)
    (fun _ hu _ hv => dividedDifference_bound hb hu hv)

theorem mixed_weak_score_on_rectangles (μ : Design) [IsFiniteMeasure (cellBase μ)]
    [IsProbabilityMeasure (cellLaw μ)] {n : ℕ} (hn : 2 ≤ n)
    {row : CellSample n} (hl : ∀ i, row i ∈ legalCells) (hrect : RectangleCounts μ row)
    {F φ : ℝ → ℝ} (hF : F ∈ maximizingFits reducedLikelihood row)
    (hφ : ContDiff ℝ 3 φ) (h₀ : φ 0 = 0) (h₁ : φ 1 = 0) {A : ℝ} (hA : 0 ≤ A)
    (hder : ∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv j φ x| ≤ A) :
    |∫ c, (density F c - density id c) *
      weakScore (dividedDifference (deriv φ)) id c ∂cellBase μ| ≤
      2568 * A * ((n : ℝ) ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) +
        2 * A * (LEANFBALL.weightedErrorSq μ F).toReal := by
  exact mixed_weak_score_on_rectangles_of_stationary μ hn hl hrect hF.1 hφ h₀ h₁ hA hder
    (mixed_smooth_sample_score_zero hF hl hφ h₀ h₁ hder)

#print axioms mixed_fitted_joint_discrepancy
#print axioms mixed_weak_score_on_rectangles_of_stationary
#print axioms mixed_weak_score_on_rectangles

end GW.LEANFULLA
